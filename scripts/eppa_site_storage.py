#!/usr/bin/env python3
"""Lossless gzip storage of the EPPA website, not of its authoritative archive.

Public large orders have only gzip hash buckets and a compact reconstruction
sequence. The sequence recovers the exact original JSONL bytes, in order,
so the existing catalogue and analysis SHA-256 digests remain authoritative.
This script is also used on the trusted default branch to verify deployments.
"""
import argparse
from contextlib import ExitStack
import gzip
import hashlib
import json
from pathlib import Path
import struct

MARKER = "site-storage.json"
CHECKS = "storage-checksums.json.gz"
SCHEMA = "eppa-site-gzip-v1"

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def gz(path):
    return path.with_name(path.name + ".gz")

def read_json(path):
    return json.loads(path.read_bytes())

def write_gzip(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))

def bucket(code, n):
    h = 2166136261
    for c in code.encode("ascii"):
        h = ((h ^ c) * 16777619) & 0xffffffff
    return h % n

def require(ok, message):
    if not ok:
        raise ValueError(message)

def indices(site):
    index = read_json(site / "catalogue/index.json")
    analysis = read_json(site / "analysis/index.json")
    orders = [o["order"] for o in index["orders"]]
    require(index["schema"] == "eppa-catalogue-index-v1", "catalogue schema")
    require(orders == sorted(set(orders)) and orders[:25] == list(range(1, 26)), "order coverage")
    require(max(orders) <= 37 and (max(orders) <= 30 or orders[:30] == list(range(1, 31))), "order range")
    gaps = sorted(set(range(1, max(orders)+1)) - set(orders))
    require(index.get("missing_orders", []) == gaps, "missing orders")
    require(index.get("complete_through", max(orders)) == (gaps[0]-1 if gaps else max(orders)), "complete prefix")
    require(index["complete"] and all(o["statuses"] == {"complete": o["hosts"]} and o["min_vertices"] == [1] for o in index["orders"]), "incomplete census")
    require([o["order"] for o in analysis["orders"]] == orders, "analysis coverage")
    for o in index["orders"]:
        require(o["file"] == f"eppa{o['order']:02d}.jsonl", "catalogue filename")
    p = site / "browser-catalogue/index.json"
    shards = {}
    if p.is_file():
        s = read_json(p)
        require(s["schema"] == "eppa-browser-shards-v1", "shard schema")
        shards = s["orders"]
        for key, spec in shards.items():
            o = next((o for o in index["orders"] if str(o["order"]) == key), None)
            require(o is not None and spec["source_sha256"] == o["sha256"], "shard source")
            k = spec["buckets"]
            require(type(k) is int and 1 <= k <= 1024 and len(spec["counts"]) == len(spec["sha256"]) == k, "shard dimensions")
            require(all(type(c) is int and c >= 0 for c in spec["counts"]) and sum(spec["counts"]) == o["hosts"], "shard counts")
    return index, analysis, shards

def shard_path(n, j):
    return f"browser-catalogue/{n:02d}/{j:03d}.jsonl"

def sequence_path(n):
    return f"browser-catalogue/{n:02d}/order.bin"

def expected_payloads(index, analysis, shards, packed, names):
    paths = {}
    for o in index["orders"]:
        n = o["order"]
        if not packed or str(n) not in shards:
            paths["catalogue/" + o["file"]] = o["sha256"]
        paths[f"cases/cases{n:02d}.json"] = None
        if str(n) in shards:
            for j, sha in enumerate(shards[str(n)]["sha256"]):
                paths[shard_path(n, j)] = sha
            if packed:
                paths[sequence_path(n)] = None
    for item in analysis["orders"]:
        n = item["order"]
        paths[f"analysis/filters{n:02d}.json"] = item["filters_sha256"]
        for shard, sha in item["shards"].items():
            require(len(shard) == 2 and all(c in "0123456789abcdef" for c in shard), "obstacle shard name")
            paths[f"analysis/obstacles{n:02d}-{shard}.json"] = sha
    if names:
        paths["named-graphs.json"] = None
    return paths

def raw_payload(site, name, packed):
    p = site / name
    if packed:
        require(not p.exists(), "duplicate raw payload: " + name)
        return gzip.decompress(gz(p).read_bytes())
    return p.read_bytes()

def reconstruct(site, o, spec, target=None):
    """Stream exact original order by consuming one line from each bucket."""
    n = o["order"]
    seq = raw_payload(site, sequence_path(n), True)
    require(len(seq) == 2 * o["hosts"], "reconstruction sequence length")
    h = hashlib.sha256()
    counts = [0] * spec["buckets"]
    with ExitStack() as stack:
        files = [stack.enter_context(gzip.open(gz(site / shard_path(n, j)), "rb")) for j in range(spec["buckets"])]
        out = stack.enter_context(target.open("wb")) if target is not None else None
        for (j,) in struct.iter_unpack(">H", seq):
            require(j < len(files), "invalid sequence bucket")
            line = files[j].readline()
            require(bool(line), "short reconstruction bucket")
            counts[j] += 1
            h.update(line)
            if out is not None:
                out.write(line)
        require(all(not f.read(1) for f in files) and counts == spec["counts"], "unused reconstruction rows")
    require(h.hexdigest() == o["sha256"], f"reconstructed order {n} SHA-256 mismatch")

def payload_inventory(site, packed):
    paths = set()
    for folder in ("catalogue", "analysis", "cases", "browser-catalogue"):
        for p in (site / folder).rglob("*"):
            if not p.is_file() or p.name == "index.json":
                continue
            name = p.relative_to(site).as_posix()
            if name.endswith(".gz"):
                require(packed, "unexpected gzip payload: " + name)
                paths.add(name[:-3])
            else:
                require(not packed, "uncompressed payload: " + name)
                paths.add(name)
    p = site / "named-graphs.json"
    if p.exists() or gz(p).exists():
        require((gz(p) if packed else p).is_file(), "name registry format")
        require(not (p.exists() and gz(p).exists()), "duplicate name registry")
        paths.add("named-graphs.json")
    return paths

def verify(site):
    index, analysis, shards = indices(site)
    for name in ("index.html", "app.mjs", "worker.mjs", "core.mjs", "style.css", "site-meta.json"):
        require((site / name).is_file(), "missing " + name)
    packed = (site / MARKER).is_file()
    marker = read_json(site / MARKER) if packed else None
    inventory = payload_inventory(site, packed)
    expected = expected_payloads(index, analysis, shards, packed, "named-graphs.json" in inventory)
    if packed:
        require(marker["schema"] == SCHEMA and marker["codec"] == "gzip", "storage schema")
        checks_raw = gzip.decompress((site / CHECKS).read_bytes())
        require(digest(checks_raw) == marker["checksums_sha256"], "storage index checksum")
        checks = json.loads(checks_raw)
        require(set(checks) == inventory == set(expected), "packed payload inventory")
        require((site / "catalogue-io.mjs").is_file(), "missing gzip-aware browser")
    else:
        require(inventory == set(expected), "raw payload inventory")
        checks = {}
    for name, sha in expected.items():
        raw = raw_payload(site, name, packed)
        actual = digest(raw)
        if sha is not None:
            require(actual == sha, "source SHA-256 mismatch: " + name)
        if packed:
            require(checks[name] == [actual, len(raw), gz(site / name).stat().st_size], "packed payload mismatch: " + name)
    if packed:
        for o in index["orders"]:
            if str(o["order"]) in shards:
                require(not (site / "catalogue" / o["file"]).exists() and not gz(site / "catalogue" / o["file"]).exists(), "redundant full catalogue")
                reconstruct(site, o, shards[str(o["order"])])
        print("Compressed payloads:", len(checks), "files;", marker["after_bytes"], "bytes")
    print("Verified", sum(o["hosts"] for o in index["orders"]), "hosts; complete included orders:", index["complete"])
    return index, analysis, shards

def pack(site):
    require(not (site / MARKER).exists(), "already packed")
    index, analysis, shards = verify(site)
    before = sum(p.stat().st_size for p in site.rglob("*") if p.is_file())
    for o in index["orders"]:
        n = o["order"]
        if str(n) not in shards:
            continue
        spec = shards[str(n)]
        seq = bytearray()
        with (site / "catalogue" / o["file"]).open("rb") as f:
            for line in f:
                r = json.loads(line)
                require(r["order"] == n, "wrong archive order")
                seq.extend(struct.pack(">H", bucket(r["host_graph6"], spec["buckets"])))
        require(len(seq) == 2 * o["hosts"], "sequence length")
        (site / sequence_path(n)).write_bytes(seq)
    expected = expected_payloads(index, analysis, shards, True, (site / "named-graphs.json").is_file())
    checks = {}
    for name, sha in expected.items():
        p = site / name
        raw = p.read_bytes()
        actual = digest(raw)
        require(sha is None or sha == actual, "source checksum")
        write_gzip(gz(p), raw)
        require(gzip.decompress(gz(p).read_bytes()) == raw, "gzip round-trip failed")
        checks[name] = [actual, len(raw), gz(p).stat().st_size]
        p.unlink()
    # Verify the exact sequence against the full archive before dropping it.
    for o in index["orders"]:
        if str(o["order"]) in shards:
            reconstruct(site, o, shards[str(o["order"])])
            (site / "catalogue" / o["file"]).unlink()
    raw_checks = (json.dumps(checks, separators=(",", ":"), sort_keys=True) + "\n").encode()
    write_gzip(site / CHECKS, raw_checks)
    after = sum(p.stat().st_size for p in site.rglob("*") if p.is_file())
    marker = dict(schema=SCHEMA, codec="gzip", checksums_sha256=digest(raw_checks), before_bytes=before, after_bytes=after, payload_files=len(checks))
    (site / MARKER).write_text(json.dumps(marker, indent=2) + "\n")
    verify(site)
    print(f"Website bytes before/after: {before:,} / {after:,}; reduction {100*(1-after/before):.2f}%")

def restore(site):
    if not (site / MARKER).exists():
        print("Existing site uses uncompressed data")
        return
    index, analysis, shards = verify(site)
    checks = json.loads(gzip.decompress((site / CHECKS).read_bytes()))
    for o in index["orders"]:
        if str(o["order"]) in shards:
            reconstruct(site, o, shards[str(o["order"])], site / "catalogue" / o["file"])
    for name in checks:
        p = site / name
        if not name.endswith("/order.bin"):
            p.write_bytes(gzip.decompress(gz(p).read_bytes()))
        gz(p).unlink()
    (site / CHECKS).unlink()
    (site / MARKER).unlink()
    verify(site)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("pack", "restore", "verify"))
    p.add_argument("site", type=Path)
    a = p.parse_args()
    {"pack": pack, "restore": restore, "verify": verify}[a.mode](a.site)
