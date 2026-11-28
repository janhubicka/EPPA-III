#!/usr/bin/env python3
"""Recover the final order-32 pairs without re-running complete strata.

Use independently proved exact family formulas when recognized and audited.
Otherwise reuse completed profiles; experimental generic results are accepted
only with agreement from production BFS or the independent transversal solver.
A failed or incomplete run cannot modify a checkpoint.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import os
import subprocess
import sys
import time

import build_eppa_catalogue as C
import order32_pilot as P
import exact_double_families as F
from witness_io import read_witnesses
from benchmarks.profile_complement_pairs import equal_orbits, run

def require(condition, message):
    if not condition:
        raise ValueError(message)

def read_shard(path):
    with gzip.open(path, "rt", encoding="ascii") as f:
        return list(map(json.loads, f))

def recoverable_pairs(root, by):
    summary=json.loads((root/"summary.json").read_text())
    require(summary["schema"]=="eppa-order32-sharded-v1" and summary["archive_md5"]==P.MD5,
            "wrong checkpoint provenance")
    require(all(s["complete"] for s in summary["strata"] if s["degree"]!=15),
            "this recovery is restricted to the final 15/16 stratum")
    degree=next(s for s in summary["strata"] if s["degree"]==15)
    rank={s:i for i,s in enumerate(P.rank_codes(by[15]))}
    dense=set(by[16]);seen=set();counts=Counter();pending={};touched={}
    folder=root/"degree15"
    require(not (folder/"journal.jsonl").exists(),"unexpected journal")
    for path in sorted(folder.glob("shard*.jsonl.gz")):
        j=int(path.stem.removeprefix("shard").removesuffix(".jsonl"))
        rows=read_shard(path);groups=defaultdict(list)
        for r in rows:
            code=r["host_graph6"];s=r["computed_from"]
            require(s in rank and rank[s]//P.SHARD==j and code not in seen,
                    "invalid or duplicate shard member")
            require(r["order"]==32 and r["minimum_vertices"]==1 and r["status"] in ("complete","timeout"),
                    "unexpected checkpoint record")
            require((code==s and r["edges"]==240) or (code in dense and r["edges"]==256),
                    "invalid valency membership")
            seen.add(code);groups[s].append(r);counts[r["status"]]+=1
        for s,rs in groups.items():
            require(len(rs)==2 and s in {r["host_graph6"] for r in rs} and
                    rs[0]["complement_graph6"]==rs[1]["host_graph6"] and rs[1]["complement_graph6"]==rs[0]["host_graph6"],
                    "broken complementary pair")
            require(rs[0]["status"]==rs[1]["status"],"mixed pair status")
            if rs[0]["status"]=="timeout":
                pending[s]=(path,sorted(rs,key=lambda r:r["edges"]))
                touched[path]=rows
    require(seen==set(rank)|dense,"degree 15/16 source coverage incomplete")
    require(dict(counts)==degree["statuses"] and degree["complete_pairs"]==counts["complete"]//2,
            "checkpoint summary mismatch")
    require(len(pending)<=2,"refusing a broad retry")
    require(sum(s["complete_pairs"] for s in summary["strata"])*2==summary["complete_graphs"],
            "global count mismatch")
    return summary,degree,rank,pending,touched

def completed_profile_outputs(profile, codes):
    if profile is None:
        return []
    report=json.loads((profile/"summary.json").read_text())
    outputs=[]
    for pair in report["pairs"]:
        if pair["kind"]!="timeout":
            continue
        for key,stats in pair["runs"].items():
            if stats["host_graph6"] not in codes or stats["status"]!="complete":
                continue
            orientation,mode=key.split("-")
            require(mode in ("baseline","candidate") and orientation in ("sparse","dense"),"unknown profile mode")
            label=f"pair{pair['pair']}-{key}"
            data,H,_=read_witnesses(profile/(label+".json"))
            require(data["status"]=="complete" and data["host_graph6"]==stats["host_graph6"] and
                    data["threshold"]["minimum_vertices"]==1 and data["witnesses"],"invalid completed profile output")
            outputs.append((data["host_graph6"],"profile-"+mode,data["witnesses"]))
    return outputs

def solve_pair(entries, profile, bins, work, seconds, family_only=False):
    codes=[e["graph6"] for e in entries]
    start=time.monotonic()
    models=[F.solve(C.read(code),audit=True) for code in codes]
    if any(m is not None for m in models):
        require(all(m is not None for m in models),"family must recognize both orientations")
        require(models[0]["method"]==models[1]["method"],"different complement families")
        transported=C.transport(entries[1],entries[0],models[1]["witnesses"])
        require(equal_orbits(codes[0],models[0]["witnesses"],transported),"structural complement disagreement")
        stats={"method":models[0]["method"],"status":"complete","wall_seconds":round(time.monotonic()-start,5),
               "recognition":[m["recognition"] for m in models],"complement_orbits_agree":True}
        (work/"structural-certificate.json").write_text(json.dumps(stats,indent=2)+"\n")
        return (models[0]["method"],models[0]["witnesses"]),[stats]
    if family_only:
        raise ValueError("family-only recovery requires exact recognition of both hosts")
    observed=completed_profile_outputs(profile,codes)
    comparisons=[]
    def normalized():
        out=[]
        for code,method,rows in observed:
            rep=entries[codes.index(code)]
            out.append((method,C.transport(rep,entries[0],rows)))
        if out:
            for method,rows in out[1:]:
                require(equal_orbits(codes[0],out[0][1],rows),
                        f"independent results disagree: {out[0][0]} / {method}")
        return out
    def trusted(method):
        return method in ("profile-baseline","production-bfs","transversal")
    def attempt(method,orientation):
        label=f"{method}-{orientation}"
        stats,rows=run(bins[method],codes[orientation],work,label,seconds)
        comparisons.append(stats|{"method":method})
        if rows is not None:
            observed.append((codes[orientation],method,rows))
        return normalized()
    results=normalized()
    if not any(trusted(m) for m,_ in results):
        # If a candidate completed during profiling, first seek an independent
        # production answer; otherwise try the optimized checker first.
        if not results:
            results=attempt("candidate",0)
        # The transversal algorithm is independent of BFS; use the other
        # original labelling to vary the search order as well.
        results=attempt("transversal",1)
        if not any(trusted(m) for m,_ in results):
            results=attempt("production-bfs",1)
    trusted_results=[(m,w) for m,w in results if trusted(m)]
    if not trusted_results:
        return None,comparisons
    # A complete result from the unchanged production or transversal solver
    # is sufficient; compare any other completed results, including profiles.
    method,witnesses=trusted_results[0]
    return (method,witnesses),comparisons

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--archive",type=Path,required=True)
    a.add_argument("--profile",type=Path)
    a.add_argument("--baseline",type=Path)
    a.add_argument("--candidate",type=Path)
    a.add_argument("--transversal",type=Path)
    a.add_argument("--family-only",action="store_true")
    a.add_argument("--output",type=Path,required=True)
    a.add_argument("--seconds",type=int,default=90)
    args=a.parse_args()
    require(1<=args.seconds<=120,"invalid per-search budget")
    args.output=args.output.resolve();args.output.mkdir(parents=True,exist_ok=True)
    if not args.family_only:require(all((args.baseline,args.candidate,args.transversal)),"missing generic recovery executables")
    bins={} if args.family_only else {"production-bfs":args.baseline.resolve(),"candidate":args.candidate.resolve(),"transversal":args.transversal.resolve()}
    P.fetch(args.archive);by=P.source_codes(args.archive)
    summary,degree,rank,pending,touched=recoverable_pairs(args.root,by)
    tasks=[]
    for s,(path,rows) in sorted(pending.items()):
        entries=C.index([r["host_graph6"] for r in rows])
        groups=list(C.group_hosts(entries,32))
        require(len(groups)==1 and [x["graph6"] for x in groups[0][1]]==[r["host_graph6"] for r in rows],
                "wrong original complement labels")
        for x in entries:
            P.checked_index(x,x["edges"]//16)
            old=next(r for r in rows if r["host_graph6"]==x["graph6"])
            require(old["canonical_graph6"]==x["canonical"],"canonical checkpoint mismatch")
        tasks.append((s,path,rows,entries))
    def worker(task):
        s,path,rows,entries=task;work=args.output/hashlib.sha256(s.encode()).hexdigest()[:16];work.mkdir(exist_ok=True)
        result,stats=solve_pair(entries,args.profile,bins,work,args.seconds,args.family_only)
        return task,result,stats
    replacements={};audit=[]
    with ThreadPoolExecutor(max_workers=2) as pool:
        for task,result,stats in pool.map(worker,tasks):
            s,path,rows,entries=task
            entry={"sparse":s,"dense":rows[1]["host_graph6"],"searches":stats,"recovered":result is not None}
            if result is not None:
                method,witnesses=result
                entry["accepted_method"]=method;entry["maximal_orbits"]=len(witnesses)
                for x,old in zip(entries,rows):
                    selections=C.transport(entries[0],x,witnesses)
                    rec=dict(old,status="complete",method=method if method.startswith("exact-") else "targeted-"+method,
                             witnesses=sorted(selections,key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"])))
                    rec.pop("error",None)
                    replacements[old["host_graph6"]]=rec
                require(P.complete_sources({r["host_graph6"]:replacements[r["host_graph6"]] for r in rows})=={s},
                        "invalid recovered complement pair")
            audit.append(entry)
    # Stage all replacements and verify the original complete rows are
    # unchanged before writing any compressed shard. The workflow commits
    # only after this script succeeds; an interrupted run is not published.
    staged=[]
    for path,rows in touched.items():
        new=[replacements.get(r["host_graph6"],r) for r in rows]
        if new==rows:continue
        require(all(a==b for a,b in zip(rows,new) if a["status"]=="complete"),"changed prior result")
        require(len(P.complete_sources({r["host_graph6"]:r for r in new}))==
                sum(r["status"]=="complete" for r in new)//2,"invalid modified shard")
        raw="".join(json.dumps(r,separators=(",",":"))+"\n" for r in new).encode("ascii")
        staged.append((path,gzip.compress(raw,compresslevel=5,mtime=0)))
    count=len(replacements)
    if count:
        for path,raw in staged:
            tmp=path.with_suffix(".tmp");tmp.write_bytes(raw);os.replace(tmp,path)
        degree["complete_before"]=degree["complete_pairs"]
        degree["complete_pairs"]+=count//2
        degree["statuses"]["complete"]+=count
        degree["statuses"]["timeout"]-=count
        if not degree["statuses"]["timeout"]:degree["statuses"].pop("timeout")
        degree["complete"]=degree["complete_pairs"]==degree["source_pairs"]
        degree["request_complete"]=degree["complete"]
        degree["attempted_this_pass"]=len(tasks)
        summary["complete_pairs"]+=count//2;summary["complete_graphs"]+=count
        summary["complete"]=summary["complete_graphs"]==summary["source_graphs"]
        summary["targeted_recovery"]={"recovered_graphs":count,"methods":audit,
              "solver_sha256":{m:P.digest_file(p) for m,p in bins.items()},
              "family_sha256":P.digest_file(Path(F.__file__))}
        (args.root/"degree15/summary.json").write_text(json.dumps(degree,indent=2)+"\n")
        (args.root/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    report={"before_graphs":summary["complete_graphs"]-count,"recovered_graphs":count,
            "complete_graphs":summary["complete_graphs"],"complete":summary["complete"],"pairs":audit}
    (args.output/"recovery.json").write_text(json.dumps(report,indent=2)+"\n")
    print("TARGETED_RECOVERY",json.dumps(report),flush=True)
if __name__=="__main__":
    main()
