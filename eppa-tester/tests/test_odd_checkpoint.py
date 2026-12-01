#!/usr/bin/env python3
"""Regression gate for the odd census; no production checkpoint is written."""
import json
from pathlib import Path
import sys
import tempfile
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import odd_census as D
import odd_preflight as O
import build_eppa_catalogue as C
from extend_order import pending_rows

def reject(f):
    try:f()
    except ValueError:return
    raise AssertionError("corruption accepted")

def run(n,graphs):
    codes=[C.g6(g) for g in graphs]
    gs=D.plan(O.indexed_groups(n,{d:[C.g6(g) for g in graphs if g.degree(0)==d]
                                 for d in {g.degree(0) for g in graphs}}))
    identity=D.identity_for(n,gs,"fixture","fixture")
    assert identity["source_graphs"]==len(codes)
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)/"checkpoint"; results=Path(td)/"results"
        spec=dict(order=n,mode="census",runners=2,seconds=30,host_timeout=20,
                  pairs_per_runner=1,minimum_checkpoint_graphs=0,**{"pass":1})
        # Deliberately fail one partition; only actual completed rows count.
        for part in range(2):
            D.worker(gs,identity,spec,root,results/f"part-{part}","initial",part,
                solve_fn=(lambda g,cap:pending_rows(g,"timeout")) if part==0 else D.solve)
        s=D.merge(gs,identity,spec,root,results,"initial")
        assert not s["complete"] and s["statuses"]["timeout"]>0
        old,done,_,_=D.snapshot(root,gs,identity)
        reject(lambda:D.worker(gs,identity,spec,root,results/"stale","initial",0))
        spec.update({"pass":2,"minimum_checkpoint_graphs":s["complete_graphs"],"pairs_per_runner":32768})
        for part in range(2):D.worker(gs,identity,spec,root,results/f"part-{part}","next",part)
        # A stale worker lease must fail without modifying authoritative files.
        before={p.name:p.read_bytes() for p in root.iterdir()}
        reject(lambda:D.merge(gs,identity,spec,root,results,"wrong"))
        assert before=={p.name:p.read_bytes() for p in root.iterdir()}
        s=D.merge(gs,identity,spec,root,results,"next")
        assert s["complete"] and s["complete_graphs"]==len(codes)
        assert s["statuses"]=={"complete":len(codes)} and not s["failed_groups"]
        cache,_,_,_=D.snapshot(root,gs,identity)
        assert all(cache[c]==r for c,r in old.items() if r["status"]=="complete")
        for r in cache.values():
            G=C.read(r["host_graph6"]);expected,autos=O.exact_small(G)
            actual={frozenset(a[v] for v in w["selected_vertices"]) for w in r["witnesses"] for a in autos}
            assert actual==expected
        # Reject a missing member of a pair and an altered singleton link.
        pair=next(g for g in gs if len(g)==2)
        bad=dict(cache);del bad[pair[1]["graph6"]]
        reject(lambda:D.validate(gs,bad))
        for g in gs:
            if len(g)==1:
                c=g[0]["graph6"];bad=dict(cache);bad[c]=dict(cache[c],complement_graph6=pair[0]["graph6"])
                reject(lambda:D.validate(gs,bad))
    print("Verified checkpoint resume, exact maxima, failure retention and leases",n,flush=True)

if __name__=="__main__":
    run(5,[nx.empty_graph(5),nx.complete_graph(5),nx.cycle_graph(5)])
    H=nx.cycle_graph(7)
    run(7,[nx.empty_graph(7),nx.complete_graph(7),H,nx.complement(H)])
