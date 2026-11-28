#!/usr/bin/env python3
"""Moderate larger instances under ASan, UBSan and sanity checks."""
import subprocess
import tempfile
from pathlib import Path
import sys
import xml.etree.ElementTree as ET
import networkx as nx
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from witness_io import read_witnesses,same_witness_orbits
from test_families import crown,pentagon

def run(H,exe,tmp,extra=()):
    host=tmp/"host.g6";host.write_bytes(nx.to_graph6_bytes(H,header=False))
    out=tmp/"result.json";out.unlink(missing_ok=True)
    r=subprocess.run([str(ROOT/exe),"--format","g6","--include-disconnected","--json",str(out),*extra,str(host)],
                     stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True,timeout=180)
    if r.returncode:raise RuntimeError(r.stderr)
    assert "runtime error:" not in r.stderr and "AddressSanitizer" not in r.stderr,r.stderr
    return read_witnesses(out)[0]

def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp=Path(directory)
        for name,H in [("Petersen",nx.petersen_graph()),("R4",nx.cartesian_product(nx.complete_graph(4),nx.complete_graph(4))),
                       ("crown22",crown(11)),("crown24",crown(12)),("blowup25",pentagon(5)),
                       ("Frucht",nx.frucht_graph()),("disconnected",nx.disjoint_union(nx.cycle_graph(4),nx.path_graph(3)))]:
            direct=run(H,"eppa",tmp,("--no-family-shortcuts",))
            exact=run(H,"eppa",tmp)
            assert same_witness_orbits(H,direct["witnesses"],exact["witnesses"]),name
            if name not in ("crown22","crown24","blowup25"):
                t=run(H,"eppa_transversal",tmp,("--no-family-shortcuts",))
                assert same_witness_orbits(H,direct["witnesses"],t["witnesses"]),name
            print("SANITIZED",name,len(H),len(direct["witnesses"]),flush=True)
        run(nx.petersen_graph(),"eppa",tmp,("--svg","--half","--base",str(tmp/"figure")))
        files=list(tmp.glob("figure*.svg"));assert files
        for path in files:ET.parse(path)
        print("SANITIZED SVG and failure analysis",len(files))
if __name__=="__main__":main()
