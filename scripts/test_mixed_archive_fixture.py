#!/usr/bin/env python3
"""Build a test-only checkpoint from previously published complete orders.
Preserve every original labelled record and complement link. No solving.
"""
import gzip,json,sys
from pathlib import Path
from collections import defaultdict

src,out,n,expected=sys.argv[1:]
n,expected=int(n),int(expected)
rows=[json.loads(line) for line in gzip.decompress(Path(src).read_bytes()).splitlines()]
assert len(rows)==expected
by=defaultdict(list)
for r in rows:
    assert r["order"]==n and r["status"]=="complete" and r["minimum_vertices"]==1
    by[r["computed_from"]].append(r)
assert sum(map(len,by.values()))==expected
assert len({r["host_graph6"] for r in rows})==expected
groups=[]
for c,rs in sorted(by.items()):
    rs.sort(key=lambda r:r["host_graph6"]!=c)
    assert rs[0]["host_graph6"]==c and len(rs) in (1,2)
    assert all(r["complement_graph6"]==rs[-1-i]["host_graph6"] for i,r in enumerate(rs))
    groups.append(rs)
singletons=sum(len(rs)==1 for rs in groups)
assert singletons>0,"fixture must contain actual self-complementary graphs"
root=Path(out);root.mkdir(parents=True,exist_ok=False)
# A different shard size forces the mixed codec to preserve source groups
# independently of its 512-record display chunks.
shard_groups=113
for i in range(0,len(groups),shard_groups):
    data="".join(json.dumps(r,separators=(",",":"))+"\n" for rs in groups[i:i+shard_groups] for r in rs).encode("ascii")
    (root/f"shard{i//shard_groups:04d}.jsonl.gz").write_bytes(gzip.compress(data,mtime=0))
summary=dict(schema="eppa-odd-sharded-v1",order=n,source_graphs=expected,source_groups=len(groups),
    self_complementary=singletons,complete_graphs=expected,complete_groups=len(groups),
    statuses={"complete":expected},complete=True,shard_groups=shard_groups,failed_groups=[],fixture=True)
(root/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print("MIXED_FIXTURE",n,expected,singletons,flush=True)
