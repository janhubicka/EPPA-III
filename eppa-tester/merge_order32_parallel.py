#!/usr/bin/env python3
"""Single-writer, fail-closed merge of disjoint order-32 valency checkpoints."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import shutil
import order32_pilot as P

def request(path):
    r=json.loads(path.read_text())
    strata=r["strata"]
    if len(strata)!=2 or len({s["degree"] for s in strata})!=2:
        raise ValueError("two distinct degree pairs are required")
    for s in strata:
        d=s["degree"];limit=s["limit"]
        if type(d) is not int or not 0<=d<16 or type(limit) is not int or not 0<=limit<=P.COUNTS[d]:
            raise ValueError("invalid stratum")
    if type(r["seconds"]) is not int or not 1<=r["seconds"]<=300 or type(r["host_timeout"]) is not int or not 1<=r["host_timeout"]<=90:
        raise ValueError("invalid budget")
    return r

def read_degree(folder,d,by):
    rank={s:i for i,s in enumerate(P.rank_codes(by[d]))}
    dense=set(by[P.N-1-d]);cache={}
    for p in sorted(folder.glob("shard*.jsonl.gz")):
        m=re.fullmatch(r"shard(\d{4})\.jsonl\.gz",p.name)
        if not m:raise ValueError("invalid shard name")
        j=int(m[1])
        with gzip.open(p,"rt",encoding="ascii") as f:
            for line in f:
                r=json.loads(line);code=r["host_graph6"];s=r["computed_from"]
                if s not in rank or rank[s]//P.SHARD!=j or code in cache or r["order"]!=P.N or r.get("minimum_vertices")!=1:
                    raise ValueError("invalid/duplicate checkpoint row")
                if code==s:
                    if r["edges"]!=P.N*d//2 or r["complement_graph6"] not in dense:
                        raise ValueError("wrong sparse host")
                elif code not in dense or r["edges"]!=P.N*(P.N-1-d)//2 or r["complement_graph6"]!=s:
                    raise ValueError("wrong dense host")
                if r["status"] not in ("complete","pending","timeout","error"):
                    raise ValueError("invalid status")
                cache[code]=r
    groups={}
    for r in cache.values():groups.setdefault(r["computed_from"],[]).append(r)
    for s,rs in groups.items():
        if len(rs)!=2 or s not in {r["host_graph6"] for r in rs} or rs[0]["complement_graph6"]!=rs[1]["host_graph6"] or rs[1]["complement_graph6"]!=rs[0]["host_graph6"]:
            raise ValueError("broken complementary pair")
        if any(r["status"]=="complete" for r in rs) and not all(r["status"]=="complete" for r in rs):
            raise ValueError("partially complete complementary pair")
    return cache

def merge(request_path,archive,root,results,base):
    spec=request(request_path)
    P.fetch(archive);by=P.source_codes(archive)
    old=json.loads((root/"summary.json").read_text())
    if old["archive_md5"]!=P.MD5:raise ValueError("wrong prior source")
    old_summaries={s["degree"]:s for s in old["strata"]}
    replacements=[];workers=[]
    # Validate all artifacts before modifying the worktree.
    for i,s in enumerate(spec["strata"]):
        d=s["degree"];part=results/f"order32-part-{i}"
        if (part/"base.txt").read_text().strip()!=base:
            raise ValueError("stale worker checkpoint")
        if json.loads((part/"request.json").read_text())!={"strata":[s]}:
            raise ValueError("wrong worker request")
        report=json.loads((part/"report.json").read_text())
        if report["archive_md5"]!=P.MD5 or report["requested_strata"]!=[s]:
            raise ValueError("worker provenance mismatch")
        folder=part/f"degree{d:02d}";target=root/f"degree{d:02d}"
        summary=json.loads((folder/"summary.json").read_text())
        if summary not in report["strata"] or summary["degree"]!=d or summary["source_pairs"]!=P.COUNTS[d] or summary["complement_degree"]!=31-d:
            raise ValueError("wrong degree report")
        expected=s["limit"] or P.COUNTS[d]
        if summary["requested_pairs"]!=expected:
            raise ValueError("worker did not reach requested stratum")
        before=read_degree(target,d,by)
        after=read_degree(folder,d,by)
        if not set(before)<=set(after):
            raise ValueError("worker lost previously stored hosts")
        for code,r in before.items():
            if r["status"]=="complete" and after[code]!=r:
                raise ValueError("worker changed an already completed record")
        done=P.complete_sources(after)
        if len(done)!=summary["complete_pairs"] or len(after)!=summary["stored_graphs"] or dict(Counter(r["status"] for r in after.values()))!=summary["statuses"]:
            raise ValueError("worker summary differs from actual records")
        if summary["complete"]!=(len(done)==P.COUNTS[d]) or summary["complete_before"]!=old_summaries.get(d,{}).get("complete_pairs",0):
            raise ValueError("invalid prior/completed pair count")
        if sum(r["status"]=="complete" for r in after.values())!=2*len(done):
            raise ValueError("invalid completed pair records")
        ranked=P.rank_codes(by[d])
        if summary["request_complete"]!=all(code in done for code in ranked[:expected]):
            raise ValueError("invalid request coverage")
        if len(done)<old_summaries.get(d,{}).get("complete_pairs",0):
            raise ValueError("regressed coverage")
        replacements.append((folder,target,summary))
        workers.append({"degree":d,"solver_sha256":report["solver_sha256"],"elapsed_seconds":report["elapsed_seconds"],"attempted_pairs":summary["attempted_this_pass"]})
        print(f"Verified degree {d}/{31-d}: {len(done):,}/{P.COUNTS[d]:,} pairs",flush=True)
    for folder,target,summary in replacements:
        if target.exists():shutil.rmtree(target)
        shutil.copytree(folder,target)
        old_summaries[summary["degree"]]=summary
    rows=[old_summaries[d] for d in sorted(old_summaries)]
    done=sum(s["complete_pairs"] for s in rows)
    hashes={w["solver_sha256"] for w in workers}
    summary=dict(schema="eppa-order32-sharded-v1",order=32,archive_md5=P.MD5,
        source_graphs=2*sum(P.COUNTS),source_pairs=sum(P.COUNTS),
        complete_graphs=2*done,complete_pairs=done,complete=done==sum(P.COUNTS),
        strata=rows,requested_strata=spec["strata"],budget_seconds=spec["seconds"],
        elapsed_seconds=max(w["elapsed_seconds"] for w in workers),
        solver_sha256=next(iter(hashes)) if len(hashes)==1 else None,
        parallel_workers=workers,base_commit=base,
        sampling="sha256-ranked original sparse graph6 prefix",shard_pairs=P.SHARD)
    (root/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("ORDER32",json.dumps(summary),flush=True)

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--request",type=Path,required=True)
    a.add_argument("--archive",type=Path,required=True)
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--results",type=Path,required=True)
    a.add_argument("--base",required=True)
    args=a.parse_args()
    merge(args.request,args.archive,args.root,args.results,args.base)
