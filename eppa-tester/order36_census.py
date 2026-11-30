#!/usr/bin/env python3
"""Bounded, compressed census of order 36, reusing the order-32 solver.

Two workers are assigned disjoint sets of complementary valencies by
estimated remaining counts. Each keeps its existing completed records.
Only a single verified merge can advance the authoritative checkpoint.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import tarfile
import time
import order32_pilot as P
import merge_order32_parallel as M
import build_eppa_catalogue as C

N=36
MD5="76f4f5b506982475fcd04152995f6490"
TOTAL=1963202
SCHEMA="eppa-order36-sharded-v1"
ARCHIVE_LIMIT=160_000_000
assert C.COUNTS[N]==TOTAL

# Reuse the unchanged complement-pair worker and verifier for order 38.
# Odd orders can have self-complements and must NOT use this path.
def select_order(n):
    global N, MD5, TOTAL, SCHEMA, ARCHIVE_LIMIT
    if n==36:
        N,MD5,TOTAL,ARCHIVE_LIMIT=36,"76f4f5b506982475fcd04152995f6490",1963202,160_000_000
    elif n==38:
        N,MD5,TOTAL,ARCHIVE_LIMIT=38,"d09a5f14617322d05db581b0c35f8931",814216,80_000_000
    else:
        raise ValueError("unsupported even census order")
    SCHEMA=f"eppa-order{N}-sharded-v1"
    assert C.COUNTS[N]==TOTAL

def require(ok,msg):
    if not ok:raise ValueError(msg)

def configure(archive):
    P.N=N;P.MD5=MD5
    P.SOURCE=f"https://zenodo.org/records/4010122/files/alltrans{N}.tar"
    P.fetch(archive,max_bytes=ARCHIVE_LIMIT)
    by={}
    length=1+(N*(N-1)//2+5)//6
    pad=(6-N*(N-1)//2%6)%6
    with tarfile.open(archive,"r:*") as tar:
        for m in tar.getmembers():
            match=re.fullmatch(rf"alltrans{N}_k=(\d+)(\.gz)?",Path(m.name).name)
            if not m.isfile() or not match:continue
            d=int(match[1])
            require(0<=d<N and d not in by,"duplicate or invalid valency")
            raw=tar.extractfile(m).read()
            if match[2]:raw=gzip.decompress(raw)
            codes=[s.strip().removeprefix(b">>graph6<<") for s in raw.splitlines() if s.strip() and s.strip()!=b">>graph6<<"]
            require(len(codes)==len(set(codes)) and all(len(s)==length and s[0]==N+63 and all(63<=c<=126 for c in s) and not ((s[-1]-63)&((1<<pad)-1)) for s in codes),
                    f"invalid source records at degree {d}")
            by[d]=[s.decode("ascii") for s in codes]
    require(set(by)==set(range(N)),"missing degree member")
    require(all(len(by[d])==len(by[N-1-d]) for d in range(N//2)) and sum(map(len,by.values()))==TOTAL,
            "complement counts or source total mismatch")
    require(len(set(code for codes in by.values() for code in codes))==TOTAL,"duplicate source graph6")
    P.COUNTS=[len(by[d]) for d in range(N//2)]
    return by

def request(path):
    s=json.loads(path.read_text())
    require(type(s["seconds"]) is int and 1<=s["seconds"]<=300,"invalid budget")
    require(type(s["host_timeout"]) is int and 1<=s["host_timeout"]<=90,"invalid timeout")
    s.setdefault("runners",2)
    require(type(s["runners"]) is int and 1<=s["runners"]<=2,"invalid runner count")
    require(type(s["pairs_per_runner"]) is int and 1<=s["pairs_per_runner"]<=32768,"invalid prefix budget")
    s.setdefault("minimum_checkpoint_graphs",0)
    require(type(s["minimum_checkpoint_graphs"]) is int and 0<=s["minimum_checkpoint_graphs"]<=TOTAL,"invalid minimum checkpoint")
    s.setdefault("require_complete",False)
    require(type(s["require_complete"]) is bool,"invalid final-pass flag")
    if N==38:
        require(type(s.get("pass")) is int and s["pass"]>=1,"invalid pass")
    return s

def old_summary(root):
    p=root/"summary.json"
    if not p.exists():
        require(not any(root.glob("degree*/summary.json")),"missing checkpoint summary")
        return {}
    s=json.loads(p.read_text())
    require(s["schema"]==SCHEMA and s["order"]==N and s["archive_md5"]==MD5 and s["source_graphs"]==TOTAL,"wrong checkpoint")
    rows={r["degree"]:r for r in s["strata"]}
    require(len(rows)==len(s["strata"]) and all(0<=d<N//2 and r["source_pairs"]==P.COUNTS[d] and r["complement_degree"]==N-1-d for d,r in rows.items()),"invalid strata")
    require(all(type(r["complete_pairs"]) is int and 0<=r["complete_pairs"]<=r["source_pairs"] and r["complete"]==(r["complete_pairs"]==r["source_pairs"]) for r in rows.values()),"invalid stratum completion")
    require(sum(r["complete_pairs"] for r in rows.values())*2==s["complete_graphs"],"invalid checkpoint count")
    return rows

def assignment(old,runners=2,pairs_per_runner=24576):
    """Disjoint degree assignments, bounded deterministic prefix advances.

    The target is relative to the number of already complete pairs.
    A deadline can leave holes; the next pass reuses the checkpoint.
    Never require indexing an entire giant sparse stratum in one pass.
    The full dense source degree is still scanned for exact complements.
    """
    missing=[(d,n-old.get(d,{}).get("complete_pairs",0)) for d,n in enumerate(P.COUNTS)]
    require(all(0<=n<=P.COUNTS[d] for d,n in missing),"invalid remaining count")
    groups=[[] for _ in range(runners)];loads=[0]*runners
    for d,n in sorted(missing,key=lambda x:(-x[1],x[0])):
        if not n:continue
        i=min(range(runners),key=lambda j:(loads[j],j))
        groups[i].append((d,n));loads[i]+=n
    tasks=[];targets=[]
    for group in groups:
        left=pairs_per_runner;plan=[]
        for d,remaining in sorted(group,key=lambda x:(x[1],x[0])):
            if not left:break
            advance=min(remaining,left)
            done=P.COUNTS[d]-remaining
            limit=done+advance
            plan.append({"degree":d,"limit":limit,"target_additional_pairs":advance})
            left-=advance
        tasks.append(plan);targets.append(pairs_per_runner-left)
    return tasks,targets

def worker(a):
    spec=request(a.request);by=configure(a.archive);old=old_summary(a.root)
    actual=2*sum(s["complete_pairs"] for s in old.values())
    require(actual>=spec["minimum_checkpoint_graphs"],"predecessor checkpoint has not reached required coverage")
    if N==38:require(actual==spec["minimum_checkpoint_graphs"],"stale order-38 request; use actual checkpoint coverage")
    groups,loads=assignment(old,spec['runners'],spec["pairs_per_runner"]);tasks=groups[a.part]
    a.results.mkdir(parents=True,exist_ok=True)
    print("ASSIGNMENT",json.dumps({"counts":P.COUNTS,"tasks":groups,"target_pairs":loads}),flush=True)
    start=time.monotonic();deadline=start+spec["seconds"];updated=[]
    for task in tasks:
        if deadline-time.monotonic()<1:break
        d=task["degree"]
        s=P.run_degree(a.root,by,d,task["limit"],deadline,2,spec["host_timeout"])
        updated.append(s)
        shutil.copytree(a.root/f"degree{d:02d}",a.results/f"degree{d:02d}")
    report=dict(schema=SCHEMA,order=N,archive_md5=MD5,base=a.base,part=a.part,assigned_tasks=tasks,
                source_counts=P.COUNTS,updated=updated,solver_sha256=P.digest_file(C.HERE/"eppa"),
                elapsed_seconds=round(time.monotonic()-start,3))
    (a.results/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(f"ORDER{N}_WORKER",json.dumps(report),flush=True)

def merge(a):
    spec=request(a.request);by=configure(a.archive);old=old_summary(a.root)
    actual=2*sum(s["complete_pairs"] for s in old.values())
    require(actual>=spec["minimum_checkpoint_graphs"],"predecessor checkpoint has not reached required coverage")
    if N==38:require(actual==spec["minimum_checkpoint_graphs"],"stale order-38 request; use actual checkpoint coverage")
    groups,loads=assignment(old,spec['runners'],spec["pairs_per_runner"]);replacements=[];reports=[]
    for i in range(spec['runners']):
        part=a.results/f"order{N}-part-{i}"
        r=json.loads((part/"report.json").read_text())
        require(r["schema"]==SCHEMA and r["order"]==N and r["archive_md5"]==MD5 and r["base"]==a.base and r["part"]==i and r["assigned_tasks"]==groups[i] and r["source_counts"]==P.COUNTS,"wrong worker provenance")
        updates=r["updated"];degrees=[s["degree"] for s in updates]
        require(degrees==[t["degree"] for t in groups[i][:len(degrees)]],"unexpected or overlapping degree updates")
        require({p.name for p in part.iterdir() if p.is_dir()}=={f"degree{d:02d}" for d in degrees},"unexpected artifact directories")
        for s,task in zip(updates,groups[i]):
            d=s["degree"];source=part/f"degree{d:02d}";dest=a.root/f"degree{d:02d}"
            require(s==json.loads((source/"summary.json").read_text()) and s["complement_degree"]==N-1-d and s["source_pairs"]==P.COUNTS[d] and s["requested_pairs"]==task["limit"],"invalid worker summary")
            before=M.read_degree(dest,d,by);after=M.read_degree(source,d,by)
            require(set(before)<=set(after),"lost previous hosts")
            require(all(after[code]==row for code,row in before.items() if row["status"]=="complete"),"changed previously completed record")
            completed=P.complete_sources(after);n=len(completed);statuses=dict(Counter(r["status"] for r in after.values()))
            require(s["complete_pairs"]==n and s["complete_before"]==old.get(d,{}).get("complete_pairs",0) and n>=s["complete_before"],"incorrect completed count")
            require(s["stored_graphs"]==len(after) and s["statuses"]==statuses and statuses.get("complete",0)==2*n,"incorrect record counts")
            require(s["complete"]==(n==P.COUNTS[d]),"incorrect degree completion")
            ranked=P.rank_codes(by[d])
            require(s["request_complete"]==all(code in completed for code in ranked[:task["limit"]]),"incorrect prefix completion")
            replacements.append((source,dest,s))
            print(f"Verified order {N} degree {d}/{N-1-d}: {n}/{P.COUNTS[d]} pairs",flush=True)
        reports.append(r)
    # For the last pass, do not publish a merely successful retry or a
    # changed pair of the wrong family. All prior completed rows are immutable.
    if spec["require_complete"]:
        final_rows=dict(old)
        for source,dest,s in replacements:
            final_rows[s["degree"]]=s
        require(set(final_rows)==set(range(N//2)) and
                all(s["complete"] and s["complete_pairs"]==P.COUNTS[d] and
                    s["statuses"]=={"complete":2*P.COUNTS[d]} for d,s in final_rows.items()),
                f"final order-{N} pass did not complete every stratum")
    if spec["require_complete"] and N==36:
        require(len(replacements)==1 and replacements[0][2]["degree"]==17,
                "unexpected final recovery stratum")
        # Read only the relevant shard(s) in the verified output. Check the
        # final graph6 strings, method and orbit sizes before publication.
        source=replacements[0][0]
        expected=C.exact_double_families.ORDER36_PRISM_CODES
        rank={s:i for i,s in enumerate(P.rank_codes(by[17]))}
        sparse=expected & rank.keys()
        require(len(sparse)==1,"wrong pinned sparse source")
        j=rank[next(iter(sparse))]//P.SHARD
        with gzip.open(source/f"shard{j:04d}.jsonl.gz","rt",encoding="ascii") as inp:
            recovered=[r for line in inp if (r:=json.loads(line))["host_graph6"] in expected]
        require(len(recovered)==2 and {r["host_graph6"] for r in recovered}==expected,
                "missing final complementary pair")
        for r in recovered:
            require(r["status"]=="complete" and r["method"]=="exact-cocktail-prism" and
                    Counter(len(w["selected_vertices"]) for w in r["witnesses"])=={18:1,9:4,2:2},
                    "incorrect final structural result")
    # Do not modify authoritative worktree until all worker artifacts validate.
    a.root.mkdir(parents=True,exist_ok=True)
    for source,dest,s in replacements:
        if dest.exists():shutil.rmtree(dest)
        shutil.copytree(source,dest);old[s["degree"]]=s
    rows=[old[d] for d in sorted(old)];n=sum(s["complete_pairs"] for s in rows)
    result=dict(schema=SCHEMA,order=N,archive_md5=MD5,source_graphs=TOTAL,source_pairs=TOTAL//2,
                source_degree_counts=P.COUNTS,complete_graphs=2*n,complete_pairs=n,complete=n==TOTAL//2,
                strata=rows,parallel_workers=reports,base_commit=a.base,budget_seconds=spec["seconds"],
                sampling="sha256-ranked original sparse graph6 prefix",shard_pairs=P.SHARD)
    if N==38:
        result["pass"]=spec["pass"]
        result["source_archive_sha256"]=P.digest_file(a.archive)
    (a.root/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"ORDER{N}",json.dumps({k:v for k,v in result.items() if k!="parallel_workers"}),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("worker","merge"))
    p.add_argument("--request",type=Path,required=True)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--root",type=Path,required=True)
    p.add_argument("--results",type=Path,required=True)
    p.add_argument("--base",required=True)
    p.add_argument("--part",type=int,choices=(0,1))
    a=p.parse_args()
    if a.mode=="worker":
        require(a.part is not None,"missing part")
        worker(a)
    else:merge(a)
if __name__=="__main__":main()
