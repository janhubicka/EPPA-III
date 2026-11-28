"""Synthetic end-to-end test of the lossless compressed website format."""
import gzip
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import eppa_site_storage as S

def raw_json(obj):
    return (json.dumps(obj,separators=(",",":"))+"\n").encode()

def fixture(site):
    def put(name,data):
        p=site/name
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(data)
        return hashlib.sha256(data).hexdigest()
    orders=[];analysis=[];shards={}
    for n in range(1,26):
        rows=[raw_json({"order":n,"host_graph6":f"host-{n}-{i}","witnesses":[]}) for i in range(12 if n==25 else 1)]
        name=f"eppa{n:02d}.jsonl"
        sha=put("catalogue/"+name,b"".join(rows))
        orders.append(dict(order=n,hosts=len(rows),file=name,sha256=sha,statuses={"complete":len(rows)},min_vertices=[1]))
        filters=put(f"analysis/filters{n:02d}.json",raw_json({"n":n}))
        obstacle=put(f"analysis/obstacles{n:02d}-00.json",raw_json({"n":n}))
        analysis.append(dict(order=n,filters_sha256=filters,shards={"00":obstacle}))
        put(f"cases/cases{n:02d}.json",raw_json({}))
        if n==25:
            k=4;buckets=[[] for _ in range(k)]
            for row in rows:buckets[S.bucket(json.loads(row)["host_graph6"],k)].append(row)
            hashes=[put(S.shard_path(n,j),b"".join(b)) for j,b in enumerate(buckets)]
            shards[str(n)]=dict(buckets=k,counts=[len(b) for b in buckets],sha256=hashes,source_sha256=sha)
    put("catalogue/index.json",raw_json(dict(schema="eppa-catalogue-index-v1",orders=orders,complete=True,missing_orders=[],complete_through=25)))
    put("analysis/index.json",raw_json(dict(orders=analysis)))
    put("browser-catalogue/index.json",raw_json(dict(schema="eppa-browser-shards-v1",orders=shards)))
    for name in ("index.html","app.mjs","worker.mjs","core.mjs","catalogue-io.mjs","style.css","site-meta.json","named-graphs.json"):put(name,b"{}\n")
def snapshot(site):
    return {p.relative_to(site).as_posix():p.read_bytes() for p in site.rglob("*") if p.is_file()}
with TemporaryDirectory() as tmp:
    site=Path(tmp);fixture(site);before=snapshot(site)
    S.pack(site)
    assert not (site/"catalogue/eppa25.jsonl").exists()
    assert not (site/"catalogue/eppa25.jsonl.gz").exists()
    assert (site/"browser-catalogue/25/order.bin.gz").is_file()
    assert (site/"analysis/filters25.json.gz").is_file()
    S.verify(site)
    p=site/"analysis/filters25.json.gz";good=p.read_bytes()
    p.write_bytes(gzip.compress(b"{}",mtime=0))
    try:
        S.verify(site)
    except ValueError:
        pass
    else:
        raise AssertionError("changed sidecar accepted")
    p.write_bytes(good)
    S.restore(site)
    assert snapshot(site)==before,"round trip changed original bytes"
    print("Compressed website round-trip, removed duplicate catalogue, sidecar corruption rejection passed.")
