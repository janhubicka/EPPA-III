#!/usr/bin/env python3
"""Make small browser-only buckets from checked immutable census files."""
import argparse
from contextlib import ExitStack
import hashlib
import json
import math
from pathlib import Path

def bucket(code,n):
    h=2166136261
    for c in code.encode("ascii"):
        h=((h^c)*16777619)&0xffffffff
    return h%n

def build(site):
    catalogue=site/"catalogue"
    root=site/"browser-catalogue"
    root.mkdir(exist_ok=True)
    manifest=json.loads((catalogue/"index.json").read_text())
    index={"schema":"eppa-browser-shards-v1","orders":{}}
    for order in manifest["orders"]:
        n=order["order"];source=catalogue/order["file"]
        # Small orders can continue to use their archival file.
        if source.stat().st_size<=16*1024*1024:continue
        count=max(8,math.ceil(source.stat().st_size/(2*1024*1024)))
        if count>1024:raise ValueError("too many browser shards")
        folder=root/f"{n:02d}";folder.mkdir(exist_ok=True)
        for p in folder.glob("*.jsonl"):p.unlink()
        counts=[0]*count;seen=set();digest=hashlib.sha256()
        with ExitStack() as stack:
            out=[stack.enter_context((folder/f"{i:03d}.jsonl").open("wb")) for i in range(count)]
            with source.open("rb") as f:
                for line in f:
                    digest.update(line)
                    r=json.loads(line);code=r["host_graph6"]
                    if r["order"]!=n or code in seen:raise ValueError("duplicate or wrong-order host")
                    seen.add(code);i=bucket(code,count);out[i].write(line);counts[i]+=1
        if sum(counts)!=order["hosts"] or digest.hexdigest()!=order["sha256"]:raise ValueError("source mismatch")
        # Independently read every emitted bucket and verify its exact routing.
        seen2=set();hashes=[]
        for i in range(count):
            path=folder/f"{i:03d}.jsonl";raw=path.read_bytes();hashes.append(hashlib.sha256(raw).hexdigest())
            rows=[json.loads(line) for line in raw.splitlines()]
            if len(rows)!=counts[i]:raise ValueError("bucket count mismatch")
            for r in rows:
                code=r["host_graph6"]
                if r["order"]!=n or bucket(code,count)!=i or code in seen2:raise ValueError("bucket coverage mismatch")
                seen2.add(code)
        if seen!=seen2:raise ValueError("missing browser hosts")
        index["orders"][str(n)]={"source_sha256":order["sha256"],"buckets":count,"counts":counts,"sha256":hashes}
        print(f"order {n}: {len(seen)} hosts in {count} browser shards",flush=True)
    (root/"index.json").write_text(json.dumps(index,indent=2)+"\n")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("site",type=Path);build(p.parse_args().site)
