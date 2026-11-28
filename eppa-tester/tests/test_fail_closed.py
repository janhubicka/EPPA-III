#!/usr/bin/env python3
"""Regression for malformed input, incomplete groups and failed publication."""
from pathlib import Path
import tempfile
import subprocess
import sys
import unittest
import networkx as nx
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from witness_io import read_witnesses,same_witness_orbits
import json

class FailClosed(unittest.TestCase):
    def invoke(self,solver,host,output,fmt="g6",extra=(),gens=None):
        cmd=[str(ROOT/solver),"--format",fmt,"--include-disconnected","--json",str(output),*extra,str(host)]
        if gens is not None:cmd.append(str(gens))
        return subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=45)
    def test_invalid_graphs_and_cli(self):
        for solver in ("eppa","eppa_transversal"):
            with tempfile.TemporaryDirectory() as t:
                t=Path(t);out=t/"out.json";host=t/"host.txt"
                for fmt,value in [
                    ("g6","A"),("g6","A??"),("g6","A@"),("g6","A!"),
                    ("g6","~??A?"),("g6","A_\nA?\n"),("g6","?"),
                    ("gap","[(4294967296,1)]"),("gap","[(0,-1)]"),
                    ("gap","[(0,1)"),("gap","[(0,1)] junk"),("gap","[(0,0)]"),
                    ("new","bad row\n0 0 []"),("new","0 0"),("new","0 0 [1"),
                    ("new","0 0 [bad]"),("new","0 0 [1]\n1 0 [] trailing"),
                    ("new","0 0 0 []"),("new","1e100 0 []"),("new","0 0 [3]")]:
                    host.write_text(value+"\n")
                    out.unlink(missing_ok=True)
                    r=self.invoke(solver,host,out,fmt)
                    self.assertNotEqual(r.returncode,0,(fmt,value,r.stderr))
                    self.assertFalse(out.exists(),(fmt,value))
                    self.assertNotIn("runtime error:",r.stderr)
                    self.assertNotIn("ERROR: AddressSanitizer",r.stderr)
                host.write_text("DUW\n")
                for args in (("--best","0"),("--best","1garbage"),("--width","nan"),("--width","1foo"),("--threshold","2/1"),("--skip-disconnected",)):
                    r=self.invoke(solver,host,out,extra=args)
                    self.assertNotEqual(r.returncode,0,args);self.assertFalse(out.exists())
    def test_generators_and_atomic_output(self):
        H=nx.cycle_graph(5)
        with tempfile.TemporaryDirectory() as t:
            t=Path(t);host=t/"host.g6";host.write_bytes(nx.to_graph6_bytes(H,header=False))
            out=t/"out.json";gens=t/"gens.txt"
            for solver in ("eppa","eppa_transversal"):
                self.assertEqual(self.invoke(solver,host,out).returncode,0)
                base,_,_=read_witnesses(out)
                for valid in ("[]","[(0,1,2,3,4)]","[()]"):
                    gens.write_text(valid)
                    r=self.invoke(solver,host,out,gens=gens)
                    self.assertEqual(r.returncode,0,r.stderr)
                    actual,_,_=read_witnesses(out)
                    self.assertTrue(same_witness_orbits(H,base["witnesses"],actual["witnesses"]))
                # Proper subgroup on a nonhomogeneous graph actually affects
                # orbit representatives; singleton/full C5 alone is too weak.
                F=nx.cycle_graph(6);host.write_bytes(nx.to_graph6_bytes(F,header=False))
                self.assertEqual(self.invoke(solver,host,out).returncode,0)
                base,_,_=read_witnesses(out)
                gens.write_text("[]")
                self.assertEqual(self.invoke(solver,host,out,gens=gens).returncode,0)
                actual,_,_=read_witnesses(out)
                self.assertTrue(same_witness_orbits(F,base["witnesses"],actual["witnesses"]))
                host.write_bytes(nx.to_graph6_bytes(H,header=False))
                before=out.read_bytes()
                for invalid in ("[(0,1)]","[(0,-1)]","[(0,1)(1,2)]","[(0,0)]",
                                "[(0,999999999999999999999)]","[(0,1)","[] junk","[garbage]","[(),]"):
                    gens.write_text(invalid)
                    r=self.invoke(solver,host,out,gens=gens)
                    self.assertNotEqual(r.returncode,0,invalid)
                    self.assertEqual(out.read_bytes(),before)
                # A homogeneous shortcut must not bypass generator validation.
                host.write_text("A_\n");gens.write_text("[(-1)]")
                self.assertNotEqual(self.invoke(solver,host,out,gens=gens).returncode,0)
                self.assertEqual(out.read_bytes(),before)
                host.write_bytes(nx.to_graph6_bytes(H,header=False))
                self.assertNotEqual(self.invoke(solver,host,t/"missing"/"result.json").returncode,0)
                self.assertNotEqual(self.invoke(solver,host,t).returncode,0)
                link=t/"link";link.unlink(missing_ok=True);link.symlink_to(out)
                self.assertNotEqual(self.invoke(solver,host,link).returncode,0)
                self.assertEqual(out.read_bytes(),before)
                self.assertFalse(list(t.glob("*.tmp.*")))
    def test_graph6_boundaries(self):
        with tempfile.TemporaryDirectory() as t:
            t=Path(t);out=t/"out.json";host=t/"host.g6"
            for n in (1,62,63,64,65,127,128):
                H=nx.complete_graph(n);code=nx.to_graph6_bytes(H,header=False)
                host.write_bytes(b">>graph6<<\n"+code)
                for solver in ("eppa","eppa_transversal"):
                    r=self.invoke(solver,host,out)
                    self.assertEqual(r.returncode,0,r.stderr)
                    data,A,_=read_witnesses(out)
                    self.assertEqual(len(A),n)
                    self.assertEqual(data["witnesses"][0]["selected_vertices"],list(range(n)))

    def test_strict_forbidden_report(self):
        # 2P3: all six independent triples fail, although two contain
        # smaller obstructions.
        with tempfile.TemporaryDirectory() as t:
            t=Path(t);host=t/"host.g6";host.write_text("EQ_O\n")
            r=self.invoke("eppa",host,t/"result.json",extra=("--svg","--base",str(t/"drawing")))
            self.assertEqual(r.returncode,0,r.stderr)
            records=[p.read_text() for p in t.glob("drawing_failure_*_v001.txt")]
            triples=[s for s in records if "Vertices: 3\n" in s and "Edges: 0\n" in s]
            self.assertTrue(triples,records)
            for s in triples:
                self.assertIn("ForbiddenEmbeddings: 6\nForbiddenFailed: 6\nIsStrictForbidden: true",s)
    def test_invalid_witness_reader(self):
        with tempfile.TemporaryDirectory() as t:
            t=Path(t);host=t/"host.g6";host.write_text("A_\n");out=t/"out.json"
            self.assertEqual(self.invoke("eppa",host,out).returncode,0)
            good=json.loads(out.read_text())
            for field,value in [("host_graph6","A@"),("witnesses",[])]:
                broken={**good,field:value}
                out.write_text(json.dumps(broken))
                with self.assertRaises(ValueError):read_witnesses(out)
            out.write_text('{"schema":"duplicate",'+json.dumps(good)[1:])
            with self.assertRaises(ValueError):read_witnesses(out)

if __name__=="__main__":unittest.main()
