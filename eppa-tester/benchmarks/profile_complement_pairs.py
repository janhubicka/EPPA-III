#!/usr/bin/env python3
"""Bounded paired profile on exact original order-32 labels.
Both binaries have the same phase instrumentation; completed lists must
agree as ambient embedding orbits, not just by cardinality.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import build_eppa_catalogue as C
from witness_io import read_witnesses

def choose(root,controls):
    hard=[];sample=[]
    for d in (14,15):
        random_best=None;complex_best=None
        for p in sorted((root/f"degree{d:02d}").glob("shard*.jsonl.gz")):
            with gzip.open(p,"rt",encoding="ascii") as stream:
                rows={r["host_graph6"]:r for r in map(json.loads,stream)}
            for code,r in rows.items():
                if r.get("computed_from")!=code:continue
                q=rows.get(r["complement_graph6"])
                if not q or q.get("complement_graph6")!=code:raise ValueError("broken pair")
                if r["status"]=="timeout":
                    if q["status"]!="timeout":raise ValueError("mixed timeout pair")
                    hard.append((d,r,q));continue
                if not (r["status"]==q["status"]=="complete" and r["connected"] and q["connected"]):continue
                key=hashlib.sha256(code.encode("ascii")).hexdigest()
                size=max(len(w["selected_vertices"]) for w in r["witnesses"])
                score=(size,len(r["witnesses"]),key)
                if random_best is None or key<random_best[0]:
                    random_best=(key,(d,r,q))
                if complex_best is None or score>complex_best[0]:
                    complex_best=(score,(d,r,q))
        if random_best:sample.append(random_best[1])
        if complex_best:sample.append(complex_best[1])
    # Deterministically select both known timeouts and controls, no cherry-picking
    # after timing results. The pinned starting snapshot has two timeout pairs.
    if len(hard)!=2:raise ValueError(f"expected 2 timeout pairs, got {len(hard)}")
    unique={r["host_graph6"]:(d,r,q) for d,r,q in sample}
    return [("timeout",x) for x in sorted(hard,key=lambda x:x[1]["host_graph6"])]+[("control",x) for x in list(unique.values())[:controls]]

def marked_keys(code,rows):
    # For these regular connected graphs, append a leaf to each marked
    # vertex. The leaves are exactly the degree-one vertices, so a graph
    # isomorphism of the augmentation is precisely a marked-host
    # isomorphism. Nauty canonical forms avoid expensive Python VF2.
    H=C.read(code);n=len(H)
    if min(dict(H.degree()).values())<=1:raise ValueError("unsupported marked-host augmentation")
    codes=[]
    for w in rows:
        G=H.copy()
        for i,v in enumerate(w["selected_vertices"]):G.add_edge(v,n+i)
        codes.append(C.g6(G))
    return Counter(r["canonical"] for r in C.index(codes)) if codes else Counter()

def equal_orbits(code,a,b):
    def key(w):return (tuple(w["selected_vertices"]),w["subgraph_graph6"])
    if Counter(map(key,a))==Counter(map(key,b)):return True
    if Counter(len(w["selected_vertices"]) for w in a)!=Counter(len(w["selected_vertices"]) for w in b):return False
    return marked_keys(code,a)==marked_keys(code,b)

def run(binary,code,work,label,seconds):
    host=work/(label+".g6");host.write_text(code+"\n",encoding="ascii")
    out=work/(label+".json");log=work/(label+".log");usage=work/(label+".time")
    start=time.monotonic()
    with log.open("wb") as err:
        p=subprocess.Popen(["/usr/bin/time","-f","%U %S %M","-o",str(usage),str(binary),
                            "--format","g6","--include-disconnected","--no-family-shortcuts",
                            "--json",str(out),str(host)],stdout=subprocess.DEVNULL,stderr=err,
                           start_new_session=True)
        try:
            status="complete" if p.wait(timeout=seconds)==0 else f"exit-{p.returncode}"
        except subprocess.TimeoutExpired:
            os.killpg(p.pid,signal.SIGKILL);p.wait();status="timeout"
    elapsed=time.monotonic()-start
    # Keep the last profile record of each kind, including on timeout.
    last={}
    with log.open(encoding="utf-8",errors="replace") as stream:
        for line in stream:
            for kind in ("EPPA_SEARCH_PROFILE","EPPA_EXTENSION_PROFILE","EPPA_SMALL_GROUP_INDEX"):
                if line.startswith(kind+" "):last[kind]=json.loads(line[len(kind)+1:])
    raw=log.read_bytes()
    if len(raw)>32768:log.write_bytes(raw[-32768:])
    result=dict(status=status,wall_seconds=round(elapsed,5),profile=last,host_graph6=code)
    if usage.exists():
        try:
            u,s,m=usage.read_text().strip().split()
            result.update(cpu_seconds=float(u)+float(s),max_rss_kib=int(m))
        except ValueError:pass
    data=None
    if status=="complete":
        data,H,_=read_witnesses(out)
        if data["status"]!="complete" or data["host_graph6"]!=code:raise ValueError("wrong solver output")
        data=data["witnesses"];result["maximal_orbits"]=len(data)
    elif status!="timeout":
        raise RuntimeError(f"{label}: {status}: {raw[-1800:]!r}")
    print("PAIR_PROFILE",json.dumps(dict(label=label,**result)),flush=True)
    return result,data

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint",type=Path,required=True)
    p.add_argument("--baseline",type=Path,required=True)
    p.add_argument("--candidate",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--seconds",type=int,default=18)
    p.add_argument("--controls",type=int,default=3)
    a=p.parse_args()
    if not 1<=a.seconds<=30 or not 1<=a.controls<=4:p.error("invalid bounds")
    a.output=a.output.resolve();a.output.mkdir(parents=True,exist_ok=True)
    bins={"baseline":a.baseline.resolve(),"candidate":a.candidate.resolve()}
    profiles=[];completed_comparisons=0;transport_comparisons=0;known_comparisons=0
    for i,(kind,(d,r,q)) in enumerate(choose(a.checkpoint,a.controls)):
        codes=[r["host_graph6"],q["host_graph6"]]
        groups=list(C.group_hosts(C.index(codes),32))
        if len(groups)!=1 or [x["graph6"] for x in groups[0][1]]!=codes:
            raise ValueError("incorrect pinned complement pair")
        entries=groups[0][1]
        result={"kind":kind,"degree":d,"pair":i,"runs":{}}
        outputs={}
        for j,(side,old) in enumerate(zip(("sparse","dense"),(r,q))):
            for name in (("baseline","candidate") if (i+j)%2==0 else ("candidate","baseline")):
                label=f"pair{i}-{side}-{name}"
                stats,rows=run(bins[name],codes[j],a.output,label,a.seconds)
                result["runs"][side+"-"+name]=stats;outputs[j,name]=rows
                if old["status"]=="complete" and rows is not None:
                    if not equal_orbits(codes[j],old["witnesses"],rows):raise ValueError("checkpoint disagreement "+label)
                    known_comparisons+=1
            A,B=outputs[j,"baseline"],outputs[j,"candidate"]
            if A is not None and B is not None:
                if not equal_orbits(codes[j],A,B):raise ValueError("candidate changes maximal embedding orbits")
                completed_comparisons+=1
                x=result["runs"][side+"-baseline"]["wall_seconds"]
                y=result["runs"][side+"-candidate"]["wall_seconds"]
                result[side+"_instrumented_wall_speedup"]=round(x/y,4)
        for name in bins:
            A,B=outputs[0,name],outputs[1,name]
            if A is not None and B is not None:
                transported=C.transport(entries[0],entries[1],A)
                if not equal_orbits(codes[1],transported,B):raise ValueError("complement orbit disagreement")
                transport_comparisons+=1
        profiles.append(result)
        summary=dict(pairs=profiles,completed_same_label_comparisons=completed_comparisons,
                     complement_transport_comparisons=transport_comparisons,
                     known_checkpoint_comparisons=known_comparisons,
                     seconds_per_process=a.seconds,
                     timing="single-run wall times with identical phase instrumentation; timeout is not a negative result")
        (a.output/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("PROFILE_SUMMARY",json.dumps({k:v for k,v in summary.items() if k!="pairs"}),flush=True)
if __name__=="__main__":main()
