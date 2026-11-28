#!/usr/bin/env python3
"""Recompute exact EPPA witness orbits against a pinned catalogue snapshot.

Compare every recorded complete host, including both complement orientations,
using actual marked-host isomorphism (not induced-subgraph isomorphism).
Only one search per complementary pair is needed. The disconnected reduction
is the same as the catalogue builder; connected-component searches use the
new executable. Baseline-incomplete entries are outside the regression scope.
"""
from __future__ import annotations
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from types import SimpleNamespace
import time
import networkx as nx
from build_eppa_catalogue import index, group_hosts, load_order, read, safe_group

def compare(host, old, new):
    """Return None on exact orbit-multiset agreement; reason otherwise."""
    def key(w):
        return (tuple(w["selected_vertices"]),w["subgraph_graph6"])
    a,b=Counter(map(key,old)),Counter(map(key,new))
    if any(v!=1 for v in a.values()) or any(v!=1 for v in b.values()):
        return "duplicate labelled selections"
    if a==b:
        return None
    if len(old)!=len(new) or Counter(len(w["selected_vertices"]) for w in old)!=Counter(len(w["selected_vertices"]) for w in new):
        return "different number or size distribution of maximal selections"
    # Remove identical selections first. For the remaining selections, a
    # colored-host isomorphism is exactly an automorphism carrying one to
    # the other. Matching is bijective, preserving multiple embedding
    # orbits of the same abstract induced graph.
    left=list((a-b).elements())
    right=list((b-a).elements())
    if len(left)!=len(right):
        return "different number of unmatched selections"
    H=read(host)
    def marked(S):
        M=H.copy()
        S=set(S)
        nx.set_node_attributes(M,{v:v in S for v in M},"selected")
        return M
    for S,_ in left:
        A=marked(S)
        for i,(T,_) in enumerate(right):
            if len(S)!=len(T): continue
            B=marked(T)
            if hasattr(nx,"vf2pp_is_isomorphic"):
                eq=nx.vf2pp_is_isomorphic(A,B,node_label="selected")
            else:
                eq=nx.is_isomorphic(A,B,node_match=nx.algorithms.isomorphism.categorical_node_match("selected",False))
            if eq:
                right.pop(i)
                break
        else:
            return "no corresponding ambient automorphism orbit for "+str(S)
    return None

def regression(group, baseline, timeout, solver, family_shortcuts):
    known=[a for a in group if baseline[a["graph6"]]["status"]=="complete"]
    if not known:
        return [{"host_graph6":a["graph6"],"status":"baseline_incomplete"} for a in group]
    args=SimpleNamespace(threshold=Fraction(0),timeout=timeout,solver=solver,skip_disconnected=False,family_shortcuts=family_shortcuts)
    start=time.monotonic()
    actual={r["host_graph6"]:r for r in safe_group(group,args)}
    result=[]
    for a in group:
        s=a["graph6"]
        old=baseline[s]
        r=actual.get(s,{})
        if old["status"]!="complete":
            result.append({"host_graph6":s,"status":"baseline_incomplete"})
            continue
        entry={"host_graph6":s,"seconds_per_pair":round(time.monotonic()-start,6)}
        if r.get("status")!="complete":
            entry.update(status="timeout" if r.get("status")=="timeout" else "error",error=r.get("error",r.get("status","missing output")))
        else:
            difference=compare(s,old["witnesses"],r["witnesses"])
            if difference:
                entry.update(status="mismatch",error=difference,expected=old["witnesses"],actual=r["witnesses"])
            else:
                entry.update(status="passed",witness_orbits=len(r["witnesses"]))
        result.append(entry)
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path,help="Directory containing pinned eppaNN.jsonl and index.json")
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--shards",type=int,default=1)
    p.add_argument("--shard",type=int,default=0)
    p.add_argument("--jobs",type=int,default=3)
    p.add_argument("--timeout",type=float,default=120)
    p.add_argument("--solver",default="eppa",choices=("eppa","eppa_transversal","eppa-pgo"))
    p.add_argument("--no-family-shortcuts",action="store_true",help="Recompute every host using generic search, not family formulas")
    args=p.parse_args()
    if not 0<=args.shard<args.shards or args.jobs<1 or args.timeout<=0:
        p.error("invalid shard, worker count, or timeout")
    args.output.mkdir(parents=True,exist_ok=True)
    manifest=json.loads((args.baseline/"index.json").read_text())
    if [o["order"] for o in manifest["orders"]]!=list(range(1,26)):
        raise ValueError("baseline must cover orders 1–25")
    total=Counter()
    for item in manifest["orders"]:
        n=item["order"]
        path=args.baseline/item["file"]
        blob=path.read_bytes()
        if sha256(blob).hexdigest()!=item["sha256"]:
            raise ValueError(f"baseline checksum mismatch, order {n}")
        old={r["host_graph6"]:r for r in map(json.loads,blob.splitlines())}
        codes=load_order(n)
        if set(old)!=set(codes) or len(old)!=item["hosts"]:
            raise ValueError(f"baseline host list mismatch, order {n}")
        if any(r.get("minimum_vertices")!=1 for r in old.values() if r["status"]=="complete"):
            raise ValueError("regression requires unthresholded baseline")
        groups=[group for i,(_,group) in enumerate(group_hosts(index(codes),n)) if i%args.shards==args.shard]
        counts=Counter()
        with (args.output/f"regression-{n:02d}-{args.shard:03d}.jsonl").open("w") as out, ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures=[pool.submit(regression,g,old,args.timeout,args.solver,not args.no_family_shortcuts) for g in groups]
            for f in as_completed(futures):
                for r in f.result():
                    r["order"]=n
                    out.write(json.dumps(r,separators=(",",":"))+"\n")
                    counts[r["status"]]+=1
                    if r["status"] not in ("passed","baseline_incomplete"):
                        print(n,r["host_graph6"],r["status"],r.get("error",""),flush=True)
                out.flush()
        if sum(counts.values())!=sum(map(len,groups)):
            raise ValueError("incomplete regression output")
        total.update(counts)
        print("order",n,"shard",args.shard,dict(counts),flush=True)
    print("TOTAL",dict(total),flush=True)

if __name__=="__main__":
    main()
