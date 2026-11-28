#!/usr/bin/env python3
"""Check aggregate coverage against the exact pinned catalogue."""
import argparse
from collections import Counter
import json
from pathlib import Path

def main():
    p=argparse.ArgumentParser()
    p.add_argument("baseline",type=Path)
    p.add_argument("results",type=Path)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--baseline-commit",required=True)
    p.add_argument("--solver-commit",required=True)
    a=p.parse_args()
    old={}
    for path in sorted(a.baseline.glob("eppa[0-9][0-9].jsonl")):
        for r in map(json.loads,path.read_text().splitlines()):
            s=r["host_graph6"]
            if s in old: raise ValueError("duplicate baseline host")
            old[s]=r["status"]
    actual={}
    for path in sorted(a.results.rglob("regression-*.jsonl")):
        for r in map(json.loads,path.read_text().splitlines()):
            s=r["host_graph6"]
            if s in actual: raise ValueError("duplicate tested host")
            actual[s]=r
    if set(old)!=set(actual):
        raise ValueError(f"missing {len(set(old)-set(actual))}, unexpected {len(set(actual)-set(old))}")
    counts=Counter()
    per_order={}
    for s,r in actual.items():
        status=r["status"]
        if (old[s]=="complete")!=(status!="baseline_incomplete"):
            raise ValueError("baseline coverage not preserved")
        counts[status]+=1
        per_order.setdefault(r["order"],Counter())[status]+=1
    summary={"baseline_commit":a.baseline_commit,"solver_commit":a.solver_commit,
             "counts":dict(counts),"orders":{str(n):dict(c) for n,c in sorted(per_order.items())},
             "unresolved":[r for r in actual.values() if r["status"] not in ("passed","baseline_incomplete")]}
    a.output.write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
    if any(counts[s] for s in ("mismatch","timeout","error")):
        raise SystemExit(1)
if __name__=="__main__":
    main()
