#!/usr/bin/env python3
"""Check order-38 support without requiring a second large source fetch."""
from pathlib import Path
from fractions import Fraction
from types import SimpleNamespace
import sys
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import order36_census as S
import build_eppa_catalogue as C
from graph6_selection import Graph6Selection

S.select_order(38)
assert S.N==38 and S.TOTAL==814216 and S.SCHEMA=="eppa-order38-sharded-v1"
assert S.MD5=="d09a5f14617322d05db581b0c35f8931"
S.P.N=38
S.P.COUNTS=[1,1,1,4,50,100,1000,2000,3000,4000,5000,6000,7000,8000,9000,12000,15000,20000,30000]
old={0:{"complete_pairs":1},18:{"complete_pairs":1000}}
plans,loads=S.assignment(old,2,32768)
tasks=[t for group in plans for t in group]
assert len({t["degree"] for t in tasks})==len(tasks)
assert all(t["degree"]!=0 and t["limit"]<=S.P.COUNTS[t["degree"]] for t in tasks)
assert max(loads)<=32768
for H in [nx.empty_graph(38),nx.cycle_graph(38),nx.complete_bipartite_graph(19,19)]:
    codes=[C.g6(H),C.g6(nx.complement(H))]
    indexed=C.index(codes)
    groups=list(C.group_hosts(indexed,38))
    assert len(groups)==1 and len(groups[0][1])==2
    sparse,dense=groups[0][1]
    d=2*sparse["edges"]//38
    S.P.checked_index(sparse,d);S.P.checked_index(dense,37-d)
    args=SimpleNamespace(threshold=Fraction(0),timeout=30,solver="eppa",skip_disconnected=False,family_shortcuts=True)
    records=C.solve_group(groups[0][1],args)
    assert len(records)==2 and all(r["status"]=="complete" and r["witnesses"] for r in records)
    for r in records:
        g=Graph6Selection(r["host_graph6"])
        assert g.order==38
        assert all(g.induced(w["selected_vertices"])==w["subgraph_graph6"] for w in r["witnesses"])
    assert sorted(len(w["selected_vertices"]) for w in records[0]["witnesses"])==sorted(len(w["selected_vertices"]) for w in records[1]["witnesses"])
    if H.number_of_edges() in (0,19*19):assert all(any(len(w["selected_vertices"])==38 for w in r["witnesses"]) for r in records)
print("ORDER38_REGRESSIONS: native graph6 and complement matching, transitivity, exact solver smoke and bounded allocation passed")
