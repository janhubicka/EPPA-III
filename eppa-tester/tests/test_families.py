#!/usr/bin/env python3
"""Verify exact family recognizers, actual selected embeddings and thresholds."""
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from witness_io import read_witnesses, same_witness_orbits
ROOT=Path(__file__).resolve().parents[1]

def crown(m):
    H=nx.complete_bipartite_graph(m,m)
    H.remove_edges_from((i,m+i) for i in range(m))
    return H

def pentagon(t):
    H=nx.empty_graph(5*t)
    H.add_edges_from((i*t+a,((i+1)%5)*t+b) for i in range(5)
                     for a in range(t) for b in range(t))
    return H

def relabel(H):
    rng=random.Random(912)
    P=list(H)
    rng.shuffle(P)
    G=nx.empty_graph(len(H))
    G.add_edges_from((P[u],P[v]) for u,v in H.edges)
    return G

def run(H,solver="eppa",extra=()):
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/"host.g6"
        p.write_bytes(nx.to_graph6_bytes(H,header=False))
        q=Path(tmp)/"witness.json"
        subprocess.run([str(ROOT/solver),"--format","g6","--include-disconnected",
                        "--json",str(q),*extra,str(p)],check=True,
                        timeout=60,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        data,_,_=read_witnesses(q)
        assert data["status"]=="complete"
        return data

class Families(unittest.TestCase):
    def test_crowns_and_pentagons_against_generic(self):
        for H,sizes,method in [
            (crown(3),[2,3,3],"exact-crown-family"),
            (crown(4),[2,4,4,4],"exact-crown-family"),
            (crown(5),[2,5,5,5],"exact-crown-family"),
            (pentagon(2),[4,5],"exact-pentagon-blowup")]:
            for A in (relabel(H),relabel(nx.complement(H))):
                shortcut=run(A)
                self.assertEqual(shortcut["method"],method)
                self.assertEqual(sorted(len(w["selected_vertices"]) for w in shortcut["witnesses"]),sizes)
                for solver in ("eppa","eppa_transversal"):
                    direct=run(A,solver,("--no-family-shortcuts",))
                    self.assertTrue(same_witness_orbits(A,shortcut["witnesses"],direct["witnesses"]),(solver,method,sizes))
                    self.assertEqual(run(A,solver)["witnesses"],shortcut["witnesses"])
    def test_large_exact(self):
        for H,sizes,method in [(crown(11),[2]+[11]*6,"exact-crown-family"),
                               (crown(12),[2]+[12]*7,"exact-crown-family"),
                               (pentagon(5),[5,10],"exact-pentagon-blowup")]:
            for A in (relabel(H),relabel(nx.complement(H))):
                r=run(A)
                self.assertEqual(r["method"],method)
                self.assertEqual(sorted(len(w["selected_vertices"]) for w in r["witnesses"]),sizes)
                for p,q in [(1,2),(1,3),(1,4),(1,1)]:
                    filtered=run(A,extra=("--threshold",f"{p}/{q}"))
                    self.assertEqual(filtered["witnesses"],[w for w in r["witnesses"] if q*len(w["selected_vertices"])>=p*len(A)])
    def test_near_misses(self):
        for H in (crown(4),pentagon(2)):
            u,v=next(iter(H.edges))
            H.remove_edge(u,v)
            self.assertNotIn(run(H)["method"],("exact-crown-family","exact-pentagon-blowup"))

if __name__=="__main__": unittest.main()
