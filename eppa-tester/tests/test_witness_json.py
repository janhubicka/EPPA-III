"""Regression tests for labelled data and actual embedding orbits."""
from pathlib import Path
import copy
import subprocess
import sys
import tempfile
import unittest
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from witness_io import read_witnesses, same_embedding_orbit, same_witness_orbits, verify_cover_certificate
from cover_shortcut import find_cover_certificate
import classify_eppa_witness as cew

class WitnessJSONTest(unittest.TestCase):
    def run_solver(self,binary,H,threshold,include=False):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)/"host.g6"
            p.write_bytes(nx.to_graph6_bytes(H,header=False))
            out = Path(tmp)/"witnesses.json"
            cmd = [str(ROOT/binary),"--format","g6","--threshold",threshold,"--json",str(out)]
            if include:
                cmd.append("--include-disconnected")
            subprocess.run(cmd+[str(p)],cwd=tmp,capture_output=True,text=True,check=True,timeout=60)
            data,host,rows = read_witnesses(out)
            self.assertEqual(data["host_graph6"],cew.graph6(H))
            self.assertFalse(list(Path(tmp).glob("*.svg")))
            return data,host,rows

    def test_both_solvers_thresholds(self):
        H = nx.petersen_graph()
        for fraction in ("1/2","1/3","1/4","1/1"):
            a,host,_ = self.run_solver("eppa",H,fraction)
            b,_,_ = self.run_solver("eppa_transversal",H,fraction)
            self.assertEqual(a["status"],"complete")
            self.assertTrue(same_witness_orbits(host,a["witnesses"],b["witnesses"]))
            d = int(fraction[-1])
            self.assertEqual(a["threshold"]["minimum_vertices"],(len(H)+d-1)//d)

    def test_disconnected_and_cluster(self):
        H = nx.disjoint_union(nx.complete_graph(4),nx.complete_graph(4))
        a,_,_ = self.run_solver("eppa",H,"1/2")
        self.assertEqual(a["status"],"skipped_disconnected")
        self.assertEqual(a["witnesses"],[])
        for binary in ("eppa","eppa_transversal"):
            a,_,_ = self.run_solver(binary,H,"1/2",True)
            self.assertEqual(a["method"],"homogeneous-cluster")
            self.assertEqual(a["witnesses"][0]["selected_vertices"],list(range(8)))
            a,_,_ = self.run_solver(binary,nx.complement(H),"1/2")
            self.assertEqual(a["witnesses"][0]["selected_vertices"],list(range(8)))

    def test_marked_host_not_abstract_iso(self):
        H = nx.path_graph(4)
        self.assertFalse(same_embedding_orbit(H,[0,1],[1,2]))
        self.assertTrue(same_embedding_orbit(H,[0,1],[2,3]))

    def test_cover_certificate(self):
        H = cew.generalised_cover_model(3,3,"M","1")
        row = find_cover_certificate(H)
        self.assertIsNotNone(row)
        self.assertEqual(len(row["selected_vertices"]),9)
        verify_cover_certificate(H,row)
        bad = copy.deepcopy(row)
        bad["cover"]["model_to_host"][0] = bad["cover"]["model_to_host"][1]
        with self.assertRaises(ValueError):
            verify_cover_certificate(H,bad)
        self.assertTrue(cew.classify_pair(H,nx.from_graph6_bytes(row["subgraph_graph6"].encode("ascii"))))

    def test_classification_below_half(self):
        H = nx.cycle_graph(7)
        row = {"selected_vertices":[0,1],"subgraph_graph6":"A_"}
        result = cew.classify_witness_records(H,[(row,nx.path_graph(2))])
        self.assertEqual(result[0]["classification_status"],"outside_half_threshold")

if __name__ == "__main__":
    unittest.main()
