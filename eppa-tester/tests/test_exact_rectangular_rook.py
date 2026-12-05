#!/usr/bin/env python3
"""Independent generic-solver comparisons and exact pinned model check."""
from collections import Counter
import itertools,sys,time
from pathlib import Path
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import build_eppa_catalogue as C
from exact_rectangular_rook import solve,recognize,ORDER39_HOST
from benchmarks.profile_complement_pairs import equal_orbits,marked_keys

for a,b in [(2,3),(2,5),(3,4),(3,5),(3,6),(4,5)]:
    H=nx.convert_node_labels_to_integers(nx.cartesian_product(nx.complete_graph(a),nx.complete_graph(b)))
    for G in (H,nx.complement(H)):
        code=C.g6(G);r=solve(G)
        assert r and r["dimensions"]==[a,b]
        # Independent labelled necessary upper bound from the two edge
        # common-neighbour counts. For small models enumerate all maximal
        # admissible sets via maximal cliques, and compare the constructive
        # transversal description using all labelled assignments.
        N={v:set(G[v]) for v in G};types={(u,v):(G.has_edge(u,v),len(N[u]&N[v])) for u,v in itertools.combinations(G,2)}
        cand=set()
        for e,f in itertools.product({c for adj,c in types.values() if adj},{c for adj,c in types.values() if not adj}):
            X=nx.Graph();X.add_nodes_from(G);X.add_edges_from((u,v) for (u,v),(adj,c) in types.items() if c==(e if adj else f))
            cand.update(frozenset(S) for S in nx.find_cliques(X))
        expected={S for S in cand if not any(S<T for T in cand if len(T)>len(S))}
        assert len(expected)==r["labelled_maxima"],(a,b,len(expected),r["labelled_maxima"])
        # Exact generic solver independently proves positivity and obtains
        # the same ambient maximal-orbit list on these smaller examples.
        direct=C.solve_connected(code,30,"eppa",family_shortcuts=False)
        assert direct["status"]=="complete",(a,b,direct)
        assert equal_orbits(code,r["witnesses"],direct["witnesses"]),(a,b)
        assert all(C.induced(G,w["selected_vertices"])==w["subgraph_graph6"] for w in r["witnesses"])
        print("RECTANGULAR_ROOK_GENERIC",a,b,len(r["witnesses"]),len(expected),flush=True)
H=C.read(ORDER39_HOST)
assert recognize(H)[:2]==(3,13)
for G in (H,nx.complement(H)):
    r=solve(G);assert r["dimensions"]==[3,13]
    assert Counter(len(w["selected_vertices"]) for w in r["witnesses"])=={13:21,3:2}
    assert r["labelled_maxima"]==1594804
    assert len(marked_keys(C.g6(G),r["witnesses"]))==23
    assert all(C.induced(G,w["selected_vertices"])==w["subgraph_graph6"] for w in r["witnesses"])
H.remove_edge(*next(iter(H.edges)))
assert solve(H) is None
print("ORDER39_RECTANGULAR_ROOK_VERIFIED",dict(maximum=13,orbits=23,labelled_maxima=1594804,generic_comparisons=12),flush=True)
