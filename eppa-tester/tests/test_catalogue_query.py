#!/usr/bin/env python3
import sys
from pathlib import Path
import unittest
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from query_eppa_catalogue import search_record,embedding

def g6(H):
    return nx.to_graph6_bytes(H,header=False).decode().strip()

class QueryTest(unittest.TestCase):
    def test_induced_not_just_edge_preserving(self):
        H=nx.complete_graph(4)
        w={"selected_vertices":[0,1,2,3],"subgraph_graph6":g6(H)}
        self.assertIsNone(embedding(w,nx.path_graph(3)))
        self.assertEqual(len(embedding(w,nx.complete_graph(2))),2)
    def test_complements_and_actual_embedding(self):
        G=nx.path_graph(3)
        w={"selected_vertices":[2,4,5],"subgraph_graph6":g6(G)}
        E=embedding(w,nx.empty_graph(2))
        self.assertEqual(set(E),{2,5})
        self.assertEqual(len(embedding(w,nx.complete_graph(2))),2)
    def test_incomplete_coverage(self):
        r={"status":"complete","host_graph6":g6(nx.path_graph(4)),
           "order":4,"minimum_vertices":3,"witnesses":[]}
        self.assertEqual(search_record(r,nx.complete_graph(2))[0],"unknown")
        self.assertEqual(search_record(r,nx.complete_graph(3))[0],"no_match")
        r["status"]="timeout"
        self.assertEqual(search_record(r,nx.complete_graph(3))[0],"unknown")

if __name__=="__main__":
    unittest.main()
