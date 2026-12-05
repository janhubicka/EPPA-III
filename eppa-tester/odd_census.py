#!/usr/bin/env python3
"""Bounded odd-order checkpoints, indexed by exact complement groups.

Singletons count once. Workers emit disjoint deltas; the independent merge
rebuilds the source index and validates the previous snapshot and both deltas
before changing any authoritative files. No publication is performed here.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import re
import time
from types import SimpleNamespace
import build_eppa_catalogue as C
from extend_order import pending_rows
from graph6_selection import Graph6Selection
import odd_preflight as O
import order32_pilot as P

SCHEMA="eppa-odd-sharded-v1"
PINNED_SHA={39:"cf310576e168afbe8db8e12d51dc3bea0e7e18eca41c98772b54fae2e745554f",41:"794e6d747f3ceb2c576fc99cb8c79084957c1e21e2773382c8a1c8c7a2e326c0"}
require=O.require
STATUSES={"complete","pending","timeout","error"}

def read_request(path):
    r=json.loads(path.read_text())
    require(r["order"] in PINNED_SHA, "no verified source SHA for requested order")
    require(r["mode"]=="census", "not a census request")
    require(type(r["runners"]) is int and r["runners"]==2,"two workers required")
    for key,cap in (("seconds",300),("host_timeout",90),("pairs_per_runner",32768)):
        require(type(r[key]) is int and 1<=r[key]<=cap,"invalid budget: "+key)
    require(type(r["pass"]) is int and r["pass"]>=1,"invalid pass")
    require(type(r["minimum_checkpoint_graphs"]) is int and
            0<=r["minimum_checkpoint_graphs"]<=O.SOURCES[r["order"]][0],"invalid checkpoint count")
    return r

def plan(groups):
    # Within each valency use a reproducible hash order. A middle valency
    # containing singleton and two-member groups is treated identically.
    gs=[g for _,g in groups]
    gs.sort(key=lambda g:(g[0]["edges"],hashlib.sha256(g[0]["graph6"].encode("ascii")).digest(),g[0]["graph6"]))
    require(len({x["graph6"] for g in gs for x in g})==sum(map(len,gs)),"duplicate source")
    return gs

def source(n,archive):
    sha=O.fetch(n,archive)
    require(sha==PINNED_SHA[n],"source SHA256 mismatch")
    by=O.source(n,archive)
    return plan(O.indexed_groups(n,by)),sha

def read_rows(path):
    rows={}
    with gzip.open(path,"rt",encoding="ascii") as f:
        for line in f:
            r=json.loads(line);c=r["host_graph6"]
            require(c not in rows,"duplicate checkpoint host")
            rows[c]=r
    return rows

def write_rows(path,rows):
    path.parent.mkdir(parents=True,exist_ok=True)
    raw="".join(json.dumps(r,separators=(",",":"))+"\n" for r in rows).encode("ascii")
    tmp=path.with_suffix(".tmp")
    with tmp.open("wb") as f:
        with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0,compresslevel=5) as z:
            z.write(raw)
    tmp.replace(path)

def group_state(g,cache):
    codes=[x["graph6"] for x in g]
    found=[cache[c] for c in codes if c in cache]
    if not found:return None
    require(len(found)==len(g),"partially stored complement group")
    rep=g[0]; n=len(rep["lab"])
    states={r["status"] for r in found}
    require(len(states)==1 and states<=STATUSES,"inconsistent group status")
    for i,(x,r) in enumerate(zip(g,found)):
        require(r["schema"]=="eppa-catalogue-v1" and r["order"]==n and
            r["edges"]==x["edges"] and r["canonical_graph6"]==x["canonical"] and
            r["generators"]==x["generators"] and r["minimum_vertices"]==1 and
            r["computed_from"]==codes[0] and r["complement_graph6"]==codes[-1-i] and
            r["complement_transport"]==(i!=0),"wrong source metadata")
        require(type(r["connected"]) is bool and isinstance(r["method"],str),"invalid metadata")
        if r["status"]!="complete":
            require("witnesses" not in r,"failed group has witnesses")
            continue
        H=Graph6Selection(x["graph6"]);seen=set()
        require(bool(r["witnesses"]),"missing maximal selections")
        for w in r["witnesses"]:
            S=w["selected_vertices"]
            require(bool(S) and S==sorted(set(S)) and min(S)>=0 and max(S)<n and
                    tuple(S) not in seen and H.induced(S)==w["subgraph_graph6"],"invalid saved selection")
            seen.add(tuple(S))
    if found[0]["status"]=="complete" and len(g)==2:
        expected=C.transport(rep,g[1],found[0]["witnesses"])
        require(sorted(expected,key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))==
                found[1]["witnesses"],"incorrect complement transport")
    return found[0]["status"]

def validate(gs,cache):
    codes={x["graph6"] for g in gs for x in g}
    require(set(cache)<=codes,"unknown checkpoint host")
    counts=Counter();done=set();attempted=set()
    for i,g in enumerate(gs):
        state=group_state(g,cache)
        if state is not None:
            counts[state]+=len(g);attempted.add(i)
            if state=="complete":done.add(i)
    return done,attempted,dict(counts)

def snapshot(root,gs,identity):
    p=root/"summary.json";cache={};rank={g[0]["graph6"]:i for i,g in enumerate(gs)}
    for f in sorted(root.glob("shard*.jsonl.gz")):
        m=re.fullmatch(r"shard(\d{4})\.jsonl\.gz",f.name)
        require(m is not None,"bad shard filename")
        for c,r in read_rows(f).items():
            require(c not in cache and r["computed_from"] in rank and
                    rank[r["computed_from"]]//P.SHARD==int(m[1]),"bad shard placement")
            cache[c]=r
    done,attempted,counts=validate(gs,cache)
    if p.exists():
        s=json.loads(p.read_text())
        require(all(s[k]==v for k,v in identity.items()),"checkpoint identity mismatch")
        require(s["complete_graphs"]==counts.get("complete",0) and s["complete_groups"]==len(done)
                and s["statuses"]==counts and s["complete"]==(len(done)==len(gs)),"invalid checkpoint summary")
        require(type(s["pass"]) is int and s["pass"]>=1,"invalid previous pass")
    else:
        require(not cache,"missing checkpoint summary")
        s={"pass":0,"complete_graphs":0}
    return cache,done,attempted,s

def tasks(gs,done,attempted,part,cap):
    # Stable disjoint partitions; unattempted groups before retries.
    missing=[i for i in range(part,len(gs),2) if i not in done]
    return sorted(missing,key=lambda i:(i in attempted,i))[:cap]

def check_request(spec,s):
    require(spec["pass"]==s["pass"]+1 and
        spec["minimum_checkpoint_graphs"]==s["complete_graphs"],"stale checkpoint request")

def solve(g,cap):
    args=SimpleNamespace(threshold=Fraction(0),timeout=cap,solver="eppa",
        skip_disconnected=False,family_shortcuts=True)
    rows=C.safe_group(g,args)
    if len(rows)!=len(g) or any("computed_from" not in r for r in rows):
        why="; ".join(r.get("error","unexpected result") for r in rows)
        rows=pending_rows(g,"error")
        for r in rows:r["error"]=why
    group_state(g,{r["host_graph6"]:r for r in rows})
    return rows

def worker(gs,identity,spec,root,out,base,part,solve_fn=solve):
    cache,done,attempted,s=snapshot(root,gs,identity)
    check_request(spec,s)
    todo=tasks(gs,done,attempted,part,spec["pairs_per_runner"])
    start=time.monotonic(); deadline=start+spec["seconds"]; delta={};finished=[]
    it=iter(todo)
    with ThreadPoolExecutor(max_workers=2) as pool:
        active={}
        def fill():
            while len(active)<2 and deadline-time.monotonic()>=0.25:
                i=next(it,None)
                if i is None:return
                active[pool.submit(solve_fn,gs[i],min(spec["host_timeout"],deadline-time.monotonic()))]=i
        fill()
        while active:
            ready,_=wait(active,return_when=FIRST_COMPLETED)
            for f in ready:
                i=active.pop(f);rows=f.result()
                g=gs[i]
                require({r["host_graph6"] for r in rows}=={x["graph6"] for x in g},"incomplete worker result")
                group_state(g,{r["host_graph6"]:r for r in rows})
                delta.update({r["host_graph6"]:r for r in rows});finished.append(i)
            fill()
    # Submitted tasks are a prefix, regardless of completion order.
    require(sorted(finished)==sorted(todo[:len(finished)]),"non-prefix worker result")
    out.mkdir(parents=True,exist_ok=True)
    write_rows(out/"delta.jsonl.gz",[delta[x["graph6"]] for i in sorted(finished) for x in gs[i]])
    report=dict(identity,base=base,part=part,request=spec,attempted=len(finished),
                statuses=dict(Counter(r["status"] for r in delta.values())),
                elapsed_seconds=round(time.monotonic()-start,3),solver_sha256=P.digest_file(C.HERE/"eppa"))
    (out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    print("ODD_WORKER",json.dumps(report),flush=True)
    return report

def merge(gs,identity,spec,root,results,base):
    cache,done,attempted,s=snapshot(root,gs,identity);check_request(spec,s)
    updated=dict(cache);reports=[]
    for part in range(2):
        folder=results/f"part-{part}"
        report=json.loads((folder/"report.json").read_text())
        require(all(report[k]==v for k,v in identity.items()) and report["base"]==base
                and report["request"]==spec and report["part"]==part,"wrong worker provenance")
        todo=tasks(gs,done,attempted,part,spec["pairs_per_runner"])
        count=report["attempted"]
        require(type(count) is int and 0<=count<=len(todo),"bad attempted count")
        expected={x["graph6"] for i in todo[:count] for x in gs[i]}
        delta=read_rows(folder/"delta.jsonl.gz")
        require(set(delta)==expected,"worker delta differs from assigned prefix")
        require(report["statuses"]==dict(Counter(r["status"] for r in delta.values())),"bad worker counts")
        require(not any(c in cache and cache[c]["status"]=="complete" for c in delta),"completed row overwritten")
        updated.update(delta);reports.append(report)
    new_done,new_attempted,counts=validate(gs,updated)
    require(done<=new_done and attempted<=new_attempted,"checkpoint regressed")
    require(all(updated[c]==r for c,r in cache.items() if r["status"]=="complete"),"changed completed row")
    # Validate everything before writing. Preserve original graph6 labels.
    for j in range((len(gs)+P.SHARD-1)//P.SHARD):
        rows=[updated[x["graph6"]] for g in gs[j*P.SHARD:(j+1)*P.SHARD] for x in g if x["graph6"] in updated]
        if rows:write_rows(root/f"shard{j:04d}.jsonl.gz",rows)
    root.mkdir(parents=True,exist_ok=True)
    summary=dict(identity,pass_=spec["pass"],complete_graphs=counts.get("complete",0),
        complete_groups=len(new_done),statuses=counts,complete=len(new_done)==len(gs),
        base_commit=base,parallel_workers=reports,shard_groups=P.SHARD,
        failed_groups=[{"host":g[0]["graph6"],"status":updated[g[0]["graph6"]]["status"]}
            for i,g in enumerate(gs) if i in new_attempted-new_done])
    summary["pass"]=summary.pop("pass_")
    (root/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("ODD_MERGE",json.dumps(summary),flush=True)
    return summary

def identity_for(n,gs,sha,md5):
    return dict(schema=SCHEMA,order=n,archive_md5=md5,source_archive_sha256=sha,
        source_graphs=sum(map(len,gs)),source_groups=len(gs),
        self_complementary=sum(len(g)==1 for g in gs))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("worker","merge"));p.add_argument("--request",type=Path,required=True)
    p.add_argument("--archive",type=Path,required=True);p.add_argument("--root",type=Path,required=True)
    p.add_argument("--results",type=Path,required=True);p.add_argument("--base",required=True)
    p.add_argument("--part",type=int,choices=(0,1))
    a=p.parse_args();spec=read_request(a.request);n=spec["order"]
    gs,sha=source(n,a.archive);identity=identity_for(n,gs,sha,O.SOURCES[n][1])
    require(identity["source_graphs"]==O.SOURCES[n][0],"source count mismatch")
    if a.mode=="worker":
        require(a.part is not None,"missing worker part")
        worker(gs,identity,spec,a.root,a.results,a.base,a.part)
    else:merge(gs,identity,spec,a.root,a.results,a.base)

if __name__=="__main__":main()
