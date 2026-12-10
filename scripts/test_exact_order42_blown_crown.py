#!/usr/bin/env python3
"""Independent regression for the final order-42 clique-blown crown pair."""
import itertools
from collections import Counter
from fractions import Fraction
from types import SimpleNamespace
import networkx as nx
import build_eppa_catalogue as C
import exact_double_families as E
from benchmarks.profile_complement_pairs import equal_orbits, marked_keys

def crown(m,t):
    H=nx.Graph()
    H.add_nodes_from(range(2*m*t))
    for u,v in itertools.combinations(H,2):
        s,i=u//(m*t),(u//t)%m
        a,b=v//(m*t),(v//t)%m
        if (s==a and i==b) or (s!=a and i!=b):
            H.add_edge(u,v)
    return H

def small_generic_regression():
    # The new instance has t=3. Compare the exact construction to the unchanged
    # generic solver on the smallest nontrivial t=3 model, in both orientations.
    for G in (crown(3,3),nx.complement(crown(3,3))):
        code=C.g6(G)
        exact=E.solve(G,audit=True)
        assert exact is not None
        assert exact["recognition"]["pair_invariant_maximal_sets"]==167
        direct=C.solve_connected(code,60,"eppa",family_shortcuts=False)
        assert direct["status"]=="complete",direct
        assert equal_orbits(code,exact["witnesses"],direct["witnesses"])
        assert Counter(map(len,exact["recognition"]["selections"]))=={9:1,6:1,3:1}

def actual_pair_regression():
    codes=sorted(E.ORDER42_CROWN_CODES)
    groups=list(C.group_hosts(C.index(codes),42))
    assert len(groups)==1 and len(groups[0][1])==2
    entries=groups[0][1]
    assert [x["edges"] for x in entries]==[420,441]
    args=SimpleNamespace(threshold=Fraction(0),timeout=30,solver="eppa",
                         skip_disconnected=False,family_shortcuts=True)
    rows=C.solve_group(entries,args)
    assert len(rows)==2
    expected_labelled=2+7+6**7-2*3**7
    assert expected_labelled==275571
    for i,row in enumerate(rows):
        code=row["host_graph6"]
        H=C.read(code)
        # Exhaust the independent common-neighbour upper bound once on the
        # actual sparse host; test the dense original label and transport
        # separately without paying the exhaustive cost twice.
        exact=E.solve(H,audit=i==0)
        assert exact is not None and exact["method"]=="exact-clique-blown-crown"
        model=exact["recognition"]
        assert len(model["pairs"])==7
        assert {len(F) for P in model["pairs"] for F in P}=={3}
        if i==0:
            assert model["pair_invariant_maximal_sets"]==expected_labelled
        assert row["status"]=="complete" and row["method"]==exact["method"]
        assert Counter(len(w["selected_vertices"]) for w in row["witnesses"])=={21:1,7:3,6:1}
        assert equal_orbits(code,row["witnesses"],exact["witnesses"])
        assert len(marked_keys(code,row["witnesses"]))==5
        assert all(C.induced(H,w["selected_vertices"])==w["subgraph_graph6"]
                   for w in row["witnesses"])
    # Recognition must fail closed even on a one-edge perturbation.
    H=C.read(entries[0]["graph6"])
    H.remove_edge(*next(iter(H.edges())))
    assert E.solve(H) is None
    print("ORDER42_BLOWN_CROWN_EXACT_VERIFIED",
          dict(orbits=5,independent_maxima=expected_labelled,
               original_labels=2,small_generic_orientations=2),flush=True)

if __name__=="__main__":
    small_generic_regression()
    actual_pair_regression()
