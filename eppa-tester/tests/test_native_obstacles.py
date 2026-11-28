#!/usr/bin/env python3
"""Independent exhaustive obstacle oracle for native search output."""
from pathlib import Path
import itertools,subprocess,tempfile,sys
import networkx as nx
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from witness_io import read_witnesses
def oracle(H):
    n=len(H)
    group=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    bad=set()
    for k in range(1,n+1):
        by={}
        for t in itertools.permutations(range(n),k):
            code=tuple(H.has_edge(t[i],t[j]) for i in range(k) for j in range(i))
            orbit=min(tuple(p[v] for v in t) for p in group)
            by.setdefault(code,{}).setdefault(orbit,set()).add(sum(1<<v for v in t))
        for cls in by.values():
            for A,B in itertools.combinations(cls.values(),2):bad.update(a|b for a in A for b in B)
        bad={a for a in bad if not any(a!=b and a&b==b for b in bad)}
    good={s for s in range(1<<n) if not any(s&b==b for b in bad)}
    V=lambda s:[v for v in range(n) if s>>v&1]
    canon=lambda s:min(sum(1<<p[v] for v in V(s)) for p in group)
    expected={canon(s):s for s in bad}
    strict={k:not any(len(V(s))==len(V(t)) and nx.is_isomorphic(H.subgraph(V(s)),H.subgraph(V(t))) for t in good) for k,s in expected.items()}
    return group,good,canon,strict
def solve(H,threshold=None):
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/"host.g6";q=Path(tmp)/"result.json"
        p.write_bytes(nx.to_graph6_bytes(H,header=False))
        cmd=[str(ROOT/"eppa"),"--format","g6","--include-disconnected","--obstacles","--json",str(q)]
        if threshold:cmd+=["--threshold",threshold]
        subprocess.run(cmd+[str(p)],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,check=True,timeout=60)
        data,_,_=read_witnesses(q)
        assert data["status"]==data["obstacles_status"]=="complete"
        return data
def main():
    count=0
    for H in nx.graph_atlas_g():
        if not 1<=len(H)<=5:continue
        group,good,canon,strict=oracle(H)
        actual={}
        for o in solve(H)["obstacles"]:
            S=sum(1<<v for v in o["selected_vertices"]);k=canon(S)
            assert k not in actual
            actual[k]=o["strict"]
            assert not any(all(p[u]==v for u,v in o["partial_automorphism"]) for p in group)
            if not o["strict"]:assert sum(1<<v for v in o["positive_vertices"]) in good
        assert actual==strict,(list(H.edges),actual,strict)
        count+=1
    assert count==52
    H=nx.disjoint_union(nx.path_graph(3),nx.path_graph(3))
    assert solve(H)["obstacles"]==solve(H,"1/1")["obstacles"]
    assert solve(nx.complete_graph(65))["obstacles"]==[]
    print("Native minimal obstacles, strictness and nonextendible-map certificates:",count,"independent graph oracles passed.")
if __name__=="__main__":main()
