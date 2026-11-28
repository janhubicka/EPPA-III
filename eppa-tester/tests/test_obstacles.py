#!/usr/bin/env python3
"""Independent labelled-subset oracle, including embedding-sensitive types."""
import itertools,sys
from pathlib import Path
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from build_obstacles import run,mask
from build_eppa_catalogue import g6,induced,index

def check(H):
    n=len(H)
    group=[[p[i] for i in range(n)] for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    def orbit(S):return min(mask(p[v] for v in S) for p in group)
    bad=set()
    for k in range(1,n+1):
        by={}
        for t in itertools.permutations(range(n),k):
            code=tuple(H.has_edge(t[i],t[j]) for i in range(k) for j in range(i))
            key=min(tuple(p[i] for i in t) for p in group)
            by.setdefault(code,{}).setdefault(key,set()).add(mask(t))
        for classes in by.values():
            for A,B in itertools.combinations(classes.values(),2):bad.update(a|b for a in A for b in B)
    good={s for s in range(1<<n) if not any(s&b==b for b in bad)}
    def V(s):return [v for v in H if s>>v&1]
    maxima={orbit(V(s)):V(s) for s in good if s and not any(s|1<<v in good for v in H if not s>>v&1)}
    minimal={orbit(V(s)):V(s) for s in range(1<<n) if s not in good and all(s^1<<v in good for v in V(s))}
    if not maxima:return
    code=g6(H)
    row={"host_graph6":code,"status":"complete","minimum_vertices":1,"generators":index([code])[0]["generators"],
         "witnesses":[{"selected_vertices":S,"subgraph_graph6":induced(H,S)} for S in maxima.values()]}
    r=run([row])[0]
    actual={orbit(o["selected_vertices"]):o for o in r["obstacles"]}
    assert set(actual)==set(minimal),(code,actual,minimal)
    for k,S in minimal.items():
        strict=not any(len(S)==s.bit_count() and nx.is_isomorphic(H.subgraph(S),H.subgraph(V(s))) for s in good)
        assert strict==actual[k]["strict"],(code,S,strict)
    assert r["homogeneous"]==(len(good)==1<<n)
if __name__=="__main__":
    # Test transitive atlas graphs, for which primitivity is defined.
    count=0
    for H in nx.graph_atlas_g():
        if not 1<=len(H)<=6:continue
        gm=nx.algorithms.isomorphism.GraphMatcher(H,H)
        if len({p[0] for p in gm.isomorphisms_iter()})!=len(H):continue
        check(H);count+=1
    print("Independent minimal-obstacle oracle:",count,"vertex-transitive atlas graphs passed.")
