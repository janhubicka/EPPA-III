#!/usr/bin/env python3
"""Paired full-executable timings with identical host labels and native nauty."""
import argparse
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from witness_io import read_witnesses,same_witness_orbits
import classify_eppa_witness as C
def johnson(n,k):
    V=list(itertools.combinations(range(n),k))
    H=nx.empty_graph(len(V))
    H.add_edges_from((i,j) for i,j in itertools.combinations(range(len(V)),2) if len(set(V[i])&set(V[j]))==k-1)
    return H
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--baseline",type=Path,required=True)
    p.add_argument("--new",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    bins={"baseline":a.baseline.resolve(),"new":a.new.resolve()}
    results=[]
    cases=[("R4",nx.cartesian_product(nx.complete_graph(4),nx.complete_graph(4)),3),
           ("J6-3",johnson(6,3),3),("T7",johnson(7,2),3),
           ("T8",johnson(8,2),1),("Schlafli",C.schlaefli_graph(),1)]
    for name,G,reps in cases:
        samples={k:[] for k in bins};expected=None
        with tempfile.TemporaryDirectory() as tmp:
            host=Path(tmp)/"host.g6";host.write_bytes(nx.to_graph6_bytes(G,header=False))
            out=Path(tmp)/"witness.json"
            for i in range(reps):
                for mode in (("baseline","new") if i%2==0 else ("new","baseline")):
                    t=time.monotonic()
                    subprocess.run([str(bins[mode]),"--format","g6","--json",str(out),
                                    "--no-family-shortcuts",str(host)],check=True,timeout=240,
                                   stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
                    elapsed=time.monotonic()-t
                    data,H,_=read_witnesses(out)
                    assert data["status"]=="complete"
                    if expected is None:expected=data["witnesses"]
                    else:assert same_witness_orbits(H,expected,data["witnesses"]),name
                    samples[mode].append(elapsed)
        x,y=(statistics.median(samples[k]) for k in ("baseline","new"))
        r={"name":name,"n":len(G),"legacy_seconds":x,"new_seconds":y,
           "speedup":x/y,"orbits":len(expected),"samples":samples}
        results.append(r)
        print("BENCH",json.dumps(r),flush=True)
        a.output.write_text(json.dumps(results,indent=2)+"\n")
if __name__=="__main__":main()
