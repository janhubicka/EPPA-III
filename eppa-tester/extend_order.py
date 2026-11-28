#!/usr/bin/env python3
"""Budgeted, resumable pass over one complementary census order."""
import argparse,hashlib,json,math,os,time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
import build_eppa_catalogue as C
from fetch_alltrans_order import MD5
def pending_rows(group,status="pending"):
    rep=group[0];n=len(rep["lab"])
    return [{"schema":"eppa-catalogue-v1","host_graph6":x["graph6"],"canonical_graph6":x["canonical"],
        "order":n,"edges":x["edges"],"generators":x["generators"],"connected":C.nx.is_connected(C.read(x["graph6"])),
        "complement_graph6":next((y["graph6"] for y in group if y is not x),x["graph6"]),
        "minimum_vertices":1,"computed_from":rep["graph6"],
        "complement_transport":x["canonical"]!=rep["canonical"],"status":status,"method":"budgeted-pass"} for x in group]
def validate_cached(group,cache):
    for x in group:
        r=cache.get(x["graph6"],{})
        if r.get("status")!="complete" or r.get("minimum_vertices")!=1:return False
        H=C.read(x["graph6"]);seen=set()
        if r.get("order")!=len(H) or not r.get("witnesses"):raise ValueError("invalid completed record")
        for w in r["witnesses"]:
            S=w["selected_vertices"]
            if S!=sorted(set(S)) or not set(S)<=set(H) or not S or tuple(S) in seen or C.induced(H,S)!=w["subgraph_graph6"]:
                raise ValueError("invalid saved selection")
            seen.add(tuple(S))
    return True
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--order",type=int,required=True,choices=sorted(MD5))
    p.add_argument("--output",type=Path,required=True);p.add_argument("--resume",type=Path)
    p.add_argument("--jobs",type=int,default=2);p.add_argument("--seconds",type=float,default=150)
    p.add_argument("--host-timeout",type=float,default=3);p.add_argument("--max-pairs",type=int,default=0)
    a=p.parse_args()
    if not 1<=a.jobs<=4 or not math.isfinite(a.seconds) or not 0<a.host_timeout<=a.seconds or a.max_pairs<0:p.error("invalid budget or jobs")
    start=time.monotonic();deadline=start+a.seconds;n=a.order;codes=C.load_order(n);entries=C.index(codes)
    if len({x["canonical"] for x in entries})!=len(codes):raise ValueError("duplicate isomorphism classes")
    for x in entries:
        orbit={0};todo=[0]
        for v in todo:
            for g in x["generators"]:
                if g[v] not in orbit:orbit.add(g[v]);todo.append(g[v])
        if len(orbit)!=n:raise ValueError("nontransitive source graph")
    groups=[g for _,g in C.group_hosts(entries,n)]
    a.output.mkdir(parents=True,exist_ok=True)
    path=a.output/f"eppa{n:02d}.jsonl";journal=a.output/f"eppa{n:02d}.journal.jsonl";cache={};expected=set(codes)
    for source in (a.resume,path,journal):
        if source and source.is_file():
            for line in source.read_text().splitlines():
                try:r=json.loads(line)
                except ValueError:continue
                if r.get("order")==n and r.get("host_graph6") in expected:cache[r["host_graph6"]]=r
    complete_before=0;todo=[]
    for g in groups:
        if validate_cached(g,cache):complete_before+=len(g);continue
        todo.append(g)
        for row in pending_rows(g):
            if cache.get(row["host_graph6"],{}).get("status") not in ("timeout","error"):cache[row["host_graph6"]]=row
    todo.sort(key=lambda g:(any(cache[x["graph6"]]["status"] in ("timeout","error") for x in g),g[0]["edges"],g[0]["canonical"]))
    if a.max_pairs:todo=todo[:a.max_pairs]
    submitted=finished=0
    def solve(g,timeout):
        args=SimpleNamespace(threshold=Fraction(0),timeout=timeout,solver="eppa",skip_disconnected=False,family_shortcuts=True)
        rows=C.safe_group(g,args)
        if len(rows)!=len(g) or any(r.get("status")=="error" and "generators" not in r for r in rows):
            why="; ".join(r.get("error","unexpected result") for r in rows);rows=pending_rows(g,"error")
            for r in rows:r["error"]=why
        return rows
    with journal.open("a",encoding="ascii") as out,ThreadPoolExecutor(max_workers=a.jobs) as pool:
        active={}
        def fill():
            nonlocal submitted
            while len(active)<a.jobs and submitted<len(todo):
                remaining=deadline-time.monotonic()
                if remaining<0.25:return
                g=todo[submitted];submitted+=1;active[pool.submit(solve,g,min(a.host_timeout,remaining))]=g
        fill()
        while active:
            done,_=wait(active,return_when=FIRST_COMPLETED)
            for f in done:
                active.pop(f);rows=f.result();finished+=1
                for r in rows:cache[r["host_graph6"]]=r;out.write(json.dumps(r,separators=(",",":"))+"\n")
                out.flush()
                if finished%100==0:print(f"order {n}: {finished} pairs attempted",flush=True)
            fill()
    if set(cache)!=expected:raise ValueError("coverage mismatch")
    for g in groups:
        rows=[cache[x["graph6"]] for x in g]
        if any(r["status"]=="complete" for r in rows) and not validate_cached(g,cache):raise ValueError("partially complete complement pair")
    tmp=path.with_suffix(".tmp");tmp.write_text("".join(json.dumps(cache[s],separators=(",",":"))+"\n" for s in codes),encoding="ascii");os.replace(tmp,path)
    statuses=dict(Counter(r["status"] for r in cache.values()))
    summary={"schema":"eppa-order-expansion-v1","order":n,"hosts":len(codes),"complement_groups":len(groups),
             "statuses":statuses,"complete":statuses=={"complete":len(codes)},"previous_complete":complete_before,
             "attempted_pairs":finished,"search_budget_seconds":a.seconds,"per_host_timeout":a.host_timeout,"jobs":a.jobs,
             "elapsed_seconds":round(time.monotonic()-start,3),"unresolved_sample":[{"host_graph6":g[0]["graph6"],"edges":g[0]["edges"],"status":cache[g[0]["graph6"]]["status"]} for g in groups if cache[g[0]["graph6"]]["status"]!="complete"][:20],"sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
             "solver_sha256":hashlib.sha256((C.HERE/"eppa").read_bytes()).hexdigest()}
    (a.output/f"order{n:02d}.json").write_text(json.dumps(summary,indent=2)+"\n")
    # The compact checked snapshot is the checkpoint once it is complete.
    # Do not retain a second copy of every successful record in the journal.
    journal.unlink(missing_ok=True)
    print(json.dumps(summary),flush=True)
if __name__=="__main__":main()
