#!/usr/bin/env python3
"""Sample fixed chunks without downloading the full historical archive."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("commit");p.add_argument("out",type=Path);p.add_argument("--chunks",type=int,default=24)
a=p.parse_args()
assert len(a.commit)==40 and 1<=a.chunks<=64
for n in (32,36,38,39):
    name=f"order{n}"
    raw=subprocess.check_output(["git","show",f"{a.commit}:{name}/manifest.json"])
    m=json.loads(raw);assert m["schema"]=="eppa-compact-pairs-v2" and m["order"]==n
    dest=a.out/name;(dest/"sample").mkdir(parents=True)
    (dest/"manifest.json").write_bytes(raw)
    # Uniform deterministic hash sampling of entire detail chunks. Record
    # the exact sample in the report directory for reproducibility.
    picked=sorted(m["chunks"],key=lambda c:hashlib.sha256(f"orbital-v1:{n}:{c['file']}".encode()).digest())[:a.chunks]
    for i,c in enumerate(sorted(picked,key=lambda c:c["file"])):
        z=subprocess.check_output(["git","show",f"{a.commit}:{name}/{c['file']}"])
        assert len(z)==c["packedBytes"]
        import gzip
        assert hashlib.sha256(gzip.decompress(z)).hexdigest()==c["sha256"]
        (dest/"sample"/f"{i:04d}.jsonl.gz").write_bytes(z)
    (dest/"sample-manifest.json").write_text(json.dumps(picked,indent=2)+"\n")
    print("SAMPLE",n,len(picked),sum(c["rows"] for c in picked),flush=True)
