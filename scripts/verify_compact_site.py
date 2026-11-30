#!/usr/bin/env python3
"""Check the optional compact overlay and actual publication capacity."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def read(p):
    return json.loads(p.read_text())

def verify(site, complete=False):
    root = site / "compact-catalogue"
    if root.exists():
        legacy = {str(o["order"]): o for o in read(site / "catalogue/index.json")["orders"]}
        registry = read(root / "index.json")
        require(registry["schema"] == "eppa-compact-registry-v1", "registry schema")
        require(set(registry["orders"]) <= set(legacy), "unknown compact order")
        if complete:
            require(set(registry["orders"]) == set(legacy), "incomplete compact coverage")
        inventory = {"index.json", "report.json"}
        graphs = 0
        for n, s in registry["orders"].items():
            folder = f"order{int(n):02d}"
            require(s["file"] == folder + "/manifest.json", "invalid manifest path")
            inventory.add(s["file"])
            m = read(root / s["file"])
            count = legacy[n]["hosts"]
            require(m["schema"] == "eppa-compact-pilot-v1" and m["order"] == int(n), "manifest schema")
            require(s["source_sha256"] == m["source_sha256"] == legacy[n]["sha256"], "source mismatch")
            require(s["records"] == m["records"] == count, "record count")
            require(m["index"]["file"] == "search.bin.gz" and m["index"]["bytes"] == 5*count, "index size")
            chunks, lookup = m["chunks"], m["lookup"]
            require(m["chunkSize"] > 0 and len(chunks) == (count+m["chunkSize"]-1)//m["chunkSize"], "chunk dimensions")
            require(lookup["buckets"] == len(lookup["files"]) > 0, "lookup dimensions")
            require(sum(x["rows"] for x in chunks) == count == sum(x["rows"] for x in lookup["files"]), "detail coverage")
            specs = [m["index"]]
            for j,c in enumerate(chunks):
                require(c["file"] == f"details/{j:06d}.jsonl.gz", "detail path")
                require(c["facts"]["file"] == f"facts/{j:06d}.json.gz", "facts path")
                require(c["rows"] == min(m["chunkSize"],count-j*m["chunkSize"]), "chunk rows")
                specs.extend([c,c["facts"]])
            for j,x in enumerate(lookup["files"]):
                require(x["file"] == f"lookup/{j:03d}.bin.gz" and x["bytes"] == 8*x["rows"], "lookup path/size")
                specs.append(x)
            for x in specs:
                name = folder + "/" + x["file"]
                require(name not in inventory, "duplicate payload")
                inventory.add(name)
                p = root / name
                require(p.is_file() and not p.is_symlink() and p.stat().st_size == x["packedBytes"], "packed size " + name)
                raw = gzip.decompress(p.read_bytes())
                require(len(raw) == x["bytes"] and hashlib.sha256(raw).hexdigest() == x["sha256"], "checksum " + name)
            graphs += count
        actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
        require(actual == inventory, "compact inventory mismatch")
        require(sum(o["graphs"] for o in read(root / "report.json")["orders"]) == graphs, "report coverage")
        compact = sum((root / p).stat().st_size for p in actual)
    else:
        require(not complete, "compact overlay missing")
        graphs = compact = 0
    files = [p for p in site.rglob("*") if p.is_file()]
    require(all(not p.is_symlink() for p in files), "unexpected symlink")
    total = sum(p.stat().st_size for p in files)
    largest = max((p.stat().st_size for p in files),default=0)
    print(json.dumps(dict(graphs=graphs,site_bytes=total,compact_bytes=compact,largest_file_bytes=largest,warning=total>=700_000_000,hard_cap=800_000_000)))
    require(largest < 100*1024*1024, "GitHub file size gate")
    require(total < 800_000_000, "Pages capacity gate; no publication")
    return total

if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("site",type=Path)
    p.add_argument("--complete",action="store_true")
    a=p.parse_args()
    verify(a.site,a.complete)
