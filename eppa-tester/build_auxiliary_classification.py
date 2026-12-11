#!/usr/bin/env python3
"""Sparse exact theorem annotations in the published archive's coordinates."""
import argparse, json, subprocess, hashlib, sys
from pathlib import Path
from collections import Counter
import networkx as nx
import annotate_catalogue as A
import classify_eppa_witness as C
from build_eppa_catalogue import index

def run(root,site,out,set_index):
    reg=json.loads((site/"compact-catalogue/index.json").read_text())["orders"]
    extra=json.loads((site/"large-ordinary.json").read_text())["orders"]
    out.mkdir(parents=True,exist_ok=True)
    A.init_worker()
    # Compare coloured canonical labels independently of VF2++ on symmetric
    # hosts. This certifies a marked embedding, not merely the base type.
    def marked_iso(H,S,T):
        if len(S)!=len(T):return False
        code=C.graph6(H)
        p=subprocess.run([str(set_index)],input="".join(f"{code} {sum(1<<v for v in X):x}\n" for X in (S,T)),
            text=True,capture_output=True,check=True,timeout=30)
        keys=p.stdout.splitlines()
        if len(keys)!=2:raise ValueError("bad marked-index output")
        return keys[0]==keys[1]
    A.marked_iso=marked_iso
    reports=[]
    for e in extra:
        n=e["order"];folder=root/f"order{n:02d}"
        info=json.loads((folder/"manifest.json").read_text());rows=json.loads((folder/"half-candidates.json").read_text())
        assert info["records"]==e["hosts"] and info["source_sha256"]==e["sha256"] and reg[str(n)]["source_sha256"]==e["sha256"]
        assert len(rows)==info["half_candidates"]
        assert len({r["id"] for r in rows})==len(rows) and all(0<=r["id"]<info["records"] for r in rows)
        possible=A.possible_models(n)
        indexed=index([r["host_graph6"] for r in rows])
        actual={r["canonical"] for r in indexed}
        assert len(actual)==len(indexed)
        # The positive half-size screen is safe for the OUTER classification
        # only if every generated outer model is present in the screened set.
        missing=sorted(possible-actual);unlisted=sorted(actual-possible)
        if missing or unlisted:
            (out/f"order{n:02d}-discrepancy.json").write_text(json.dumps(dict(missing_models=missing,unlisted_positive=unlisted),indent=2)+"\n")
            raise ValueError(f"Order {n}: generated models and half-size hosts differ ({len(missing)} missing, {len(unlisted)} unlisted)")
        data={};certs=0;pair_count=0;cases=Counter()
        for r,meta in zip(rows,indexed):
            assert r["host_graph6"]==meta["graph6"] and r["status"]=="complete" and r["minimum_vertices"]==1
            r["canonical_graph6"]=meta["canonical"]
            annotation=A.annotate((r,possible))
            assert annotation and annotation["status"]=="complete" and annotation["outer_cases"],(n,r["id"],annotation)
            expected={",".join(map(str,w["selected_vertices"])) for w in r["witnesses"] if 2*len(w["selected_vertices"])>=n}
            assert expected==set(annotation["pairs"])
            for p in annotation["pairs"].values():
                assert p["cases"],(n,r["id"],p)
                certs+="coherent_certificate" in p;pair_count+=1
                cases.update(p["cases"])
            data[str(r["id"])]=annotation
        entry=dict(order=n,records=info["records"],source_sha256=info["source_sha256"],archive_manifest_sha256=info["archive_manifest_sha256"],
            classified_hosts=len(data),classified_half_pairs=pair_count,coherent_certificates=certs,complete=True,
            method="exact outer-model inventory plus half-size pair classifier")
        raw=(json.dumps(dict(schema="eppa-sparse-classification-v1",**entry,annotations=data),separators=(",",":"))+"\n").encode()
        import gzip
        name=f"order{n:02d}.json.gz";packed=gzip.compress(raw,compresslevel=9,mtime=0)
        (out/name).write_bytes(packed)
        reports.append(dict(**entry,file=name,bytes=len(raw),packedBytes=len(packed),sha256=hashlib.sha256(raw).hexdigest()))
        print("CLASSIFICATION_ORDER",json.dumps(reports[-1]),flush=True)
    (out/"index.json").write_text(json.dumps(dict(schema="eppa-classification-index-v1",orders=reports),indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("reverse",type=Path);p.add_argument("site",type=Path);p.add_argument("output",type=Path);p.add_argument("set_index",type=Path)
    a=p.parse_args();run(a.reverse,a.site,a.output,a.set_index)
