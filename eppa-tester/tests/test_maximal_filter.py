#!/usr/bin/env python3
"""Independent exhaustive check of maximal EPPA orbits on orders 1..5.

For each partial induced isomorphism, compare its ordered-tuple orbit
under the full automorphism group. This oracle does not use the BFS
candidate or failure cache, nor the direct maximality filter.
"""
import itertools
import subprocess
import sys
import tempfile
from pathlib import Path
import networkx as nx

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from witness_io import read_witnesses

def oracle(H):
    n=len(H)
    auts=[[p[i] for i in range(n)]
          for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    bad=set()
    for k in range(1,n+1):
        by={}
        for t in itertools.permutations(range(n),k):
            code=tuple(H.has_edge(t[i],t[j]) for i in range(k) for j in range(i))
            orbit=min(tuple(p[i] for i in t) for p in auts)
            by.setdefault(code,{}).setdefault(orbit,set()).add(sum(1<<v for v in t))
        for groups in by.values():
            for u,v in itertools.combinations(groups.values(),2):
                bad.update(a|b for a in u for b in v)
        bad={a for a in bad if not any(b!=a and b&a==b for b in bad)}
    good={m for m in range(1,1<<n) if not any(m&b==b for b in bad)}
    maximal=[m for m in good if not any((m|1<<v) in good for v in range(n) if not(m>>v&1))]
    def canon(m):
        return min(sum(1<<p[v] for v in range(n) if m>>v&1) for p in auts)
    return {canon(m) for m in maximal},canon

def main():
    tested=0
    with tempfile.TemporaryDirectory() as tmp:
        graph=Path(tmp)/"host.g6"
        output=Path(tmp)/"witnesses.json"
        for H in nx.graph_atlas_g():
            if not 1<=len(H)<=5:
                continue
            graph.write_bytes(nx.to_graph6_bytes(H,header=False))
            expected,canon=oracle(H)
            subprocess.run([str(ROOT/"eppa"),"--format","g6","--include-disconnected",
                            "--json",str(output),str(graph)],check=True,
                           stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=20)
            data,_,_=read_witnesses(output)
            assert data["status"]=="complete"
            actual=[canon(sum(1<<v for v in w["selected_vertices"])) for w in data["witnesses"]]
            assert set(actual)==expected and len(actual)==len(set(actual)),(graph.read_text(),actual,expected)
            tested+=1
    assert tested==52
    print(f"Independent brute-force maximal-orbit oracle: {tested} graphs passed.")
if __name__=="__main__":
    main()
