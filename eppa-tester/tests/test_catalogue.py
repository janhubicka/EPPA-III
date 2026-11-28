#!/usr/bin/env python3
"""Check native labelling transport and the disconnected reduction independently."""
from pathlib import Path
import sys
import unittest
import networkx as nx
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import build_eppa_catalogue as C
from witness_io import same_witness_orbits

class CatalogueTest(unittest.TestCase):
    def test_complement_pairs(self):
        for n in range(1,10):
            codes=C.load_order(n)
            groups=list(C.group_hosts(C.index(codes),n))
            self.assertEqual(sum(len(g) for _,g in groups),len(codes))
            for _,group in groups:
                rep=group[0]
                # Exercise a nontrivial labelled set, not merely the entire host.
                S=list(range(0,n,2))
                row={"selected_vertices":S,"subgraph_graph6":C.induced(C.read(rep["graph6"]),S)}
                for target in group:
                    [result]=C.transport(rep,target,[row])
                    G=C.read(row["subgraph_graph6"])
                    T=C.read(result["subgraph_graph6"])
                    if target["canonical"]!=rep["canonical"]:
                        G=nx.complement(G)
                    self.assertTrue(nx.is_isomorphic(G,T))
    def test_disconnected_exact(self):
        for n in range(2,10):
            for code in C.load_order(n):
                H=C.read(code)
                if nx.is_connected(H):
                    continue
                # This invokes the general unthresholded solver on the full
                # disconnected graph, versus the new component reduction.
                direct=C.solve_connected(code,60,"eppa_transversal")
                reduced=C.disconnected_maxima(H,lambda s:C.solve_connected(s,60,"eppa"))
                self.assertEqual(direct["status"],"complete",code)
                self.assertEqual(reduced["status"],"complete",code)
                self.assertTrue(same_witness_orbits(H,direct["witnesses"],reduced["witnesses"]),code)
    def test_relabelled_host(self):
        H=nx.petersen_graph()
        T=nx.relabel_nodes(nx.complement(H),{i:(3*i+1)%10 for i in H})
        # Graph6 uses insertion order, so explicitly choose the new labels.
        T=nx.Graph([(u,v) for u,v in T.edges])
        B=nx.Graph()
        B.add_nodes_from(range(10))
        B.add_edges_from(T.edges)
        a,b=C.index([C.g6(H),C.g6(B)])
        self.assertEqual(a["canonical"],b["complement_canonical"])
        S=[0,1,2,5]
        [w]=C.transport(a,b,[{"selected_vertices":S}])
        self.assertTrue(nx.is_isomorphic(nx.complement(C.read(C.induced(H,S))),C.read(w["subgraph_graph6"])))

if __name__=="__main__":
    unittest.main()
