#!/usr/bin/env python3
"""Precompute paper-case annotations for the static EPPA viewer.

Use the existing exact Python classifier; nauty only avoids calling it on
hosts that cannot possibly be any of its finite candidate models.
"""
import argparse
from collections import Counter
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import signal
import networkx as nx
import classify_eppa_witness as C
from build_eppa_catalogue import index
from witness_io import same_embedding_orbit, verify_cover_certificate

@lru_cache(maxsize=4096)
def canonical(code):
    return index([code])[0]

def native_iso(A,B):
    a,b=canonical(C.graph6(A)),canonical(C.graph6(B))
    if a["canonical"]!=b["canonical"]:
        return None
    # graph6 uses node insertion order; restore the original labels.
    X,Y=list(A),list(B)
    mapping={X[i]:Y[j] for i,j in zip(a["lab"],b["lab"])}
    if len(mapping)!=len(A) or len(set(mapping.values()))!=len(B) or any(
        A.has_edge(u,v)!=B.has_edge(mapping[u],mapping[v]) for u in A for v in A
    ):
        raise RuntimeError("invalid canonical isomorphism")
    return mapping

def init_worker():
    C._model_iso_backend=native_iso

def marked_iso(H,S,T):
    if sorted(S)==sorted(T):return True
    if len(S)!=len(T):return False
    A,B=H.copy(),H.copy()
    a,b=set(S),set(T)
    nx.set_node_attributes(A,{v:v in a for v in A},"selected")
    nx.set_node_attributes(B,{v:v in b for v in B},"selected")
    if hasattr(nx,"vf2pp_is_isomorphic"):
        return nx.vf2pp_is_isomorphic(A,B,node_label="selected")
    return same_embedding_orbit(H,S,T)

def possible_models(n):
    models=[G for _,G in C.homogeneous_bases(n)]
    for k in range(5,n+1):
        if k*(k-1)//2==n:
            models.append(C.triangular(k))
    if n%2==0:
        m=n//2
        for _,G in C.homogeneous_bases(m):
            models.extend([nx.disjoint_union(G,G), C.taylor_double(G)])
        for s in range(1,m+1):
            if m%s: continue
            for X,Y in C.generalised_cover_specs():
                models.append(C.generalised_cover_model(s,m//s,X,Y))
        if m>=3: models.append(C.two_cliques_with_matching(m))
    models.extend(G for _,_,G in C.sporadic_hosts() if len(G)==n)
    codes={C.graph6(G) for G in models}
    return {r[key] for r in index(sorted(codes)) for key in ("canonical","complement_canonical")}

class Deadline(Exception): pass
def timeout_handler(*_): raise Deadline("classification time limit")

def annotate(job):
    r,possible=job
    code=r["host_graph6"]
    H=nx.from_graph6_bytes(code.encode("ascii"))
    out={"host_graph6":code,"outer_cases":[],"status":"complete","pairs":{}}
    signal.signal(signal.SIGALRM,timeout_handler)
    signal.alarm(20)
    try:
        if r["canonical_graph6"] in possible:
            out["outer_cases"]=C.classify_outer_graph(H)
        eligible=[w for w in r.get("witnesses",[]) if len(w["selected_vertices"])*2>=len(H)]
        # Known canonical cover halves are coherent by the simultaneous
        # symmetric-group action on corresponding blocks. Require an
        # isomorphism of marked hosts, not only abstract base isomorphism.
        cover_matches=None
        for w in eligible:
            S=w["selected_vertices"]
            G=nx.from_graph6_bytes(w["subgraph_graph6"].encode("ascii"))
            labels=C.classify_pair(H,G)
            row={"cases":labels}
            out["pairs"][",".join(map(str,S))]=row
            if any("Case 3(b)" in label for label in labels):
                if cover_matches is None:
                    cover_matches=list(C.iter_generalised_cover_matches(H))
                for match in cover_matches:
                    T=sorted(match["model_to_host"][:match["s"]*match["t"]])
                    cert={"cover":match,"selected_vertices":T}
                    verify_cover_certificate(H,cert)
                    if len(S)==len(T) and marked_iso(H,S,T):
                        row["coherent_certificate"]="Canonical uniform clique-cover half (marked-host isomorphism checked)."
                        break
    except Deadline as exc:
        out["status"]="timeout"
        out["error"]=str(exc)
    except Exception as exc:
        out["status"]="error"
        out["error"]=str(exc)
    finally:
        signal.alarm(0)
    # Sparse sidecar: omitted records have no host case and no >=half
    # witnesses (or have an explicitly incomplete host search in the census).
    if out["outer_cases"] or out["pairs"] or out["status"]!="complete":
        return out
    return None

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--jobs",type=int,default=4)
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    for file in sorted(a.catalogue.glob("eppa[0-9][0-9].jsonl")):
        n=int(file.stem[-2:])
        rows=[json.loads(line) for line in file.read_text().splitlines()]
        possible=possible_models(n)
        # Recompute canonical labels with the currently built native index;
        # don't assume that a different nauty release uses the same form.
        for actual,row in zip(index(r["host_graph6"] for r in rows),rows):
            row["canonical_graph6"]=actual["canonical"]
        jobs=[(r,possible) for r in rows if r["canonical_graph6"] in possible
              or any(2*len(w["selected_vertices"])>=n for w in r.get("witnesses",[]))]
        with ProcessPoolExecutor(max_workers=a.jobs,initializer=init_worker) as ex:
            out=[r for r in ex.map(annotate,jobs,chunksize=1) if r is not None]
        (a.output/f"cases{n:02d}.json").write_text(json.dumps({r["host_graph6"]:r for r in out},separators=(",",":"))+"\n")
        print(n, len(rows), "host records;",len(out),"case annotations;",dict(Counter(r["status"] for r in out)),flush=True)
if __name__=="__main__": main()
