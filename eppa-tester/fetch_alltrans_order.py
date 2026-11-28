#!/usr/bin/env python3
"""Fetch one source order from the checksum-pinned Holt--Royle census."""
import argparse,gzip,hashlib,io,json,tarfile,time,urllib.request
from pathlib import Path
import networkx as nx
from build_eppa_catalogue import DATA,COUNTS
MD5={26:"03ec5257de23b150f1643e7dc4f40e72",27:"05e34040be7cb6f333f5fb82bbd1b101",
     28:"b338223be7eb76b997e0ee1965b2336b",29:"591b85b3d76ed3a0888aaeca540c3f3a",
     30:"31ccffc012fa41fb21af7be885f813e5",
     31:"2f2fc65b7de8f207db66d02b8e35ea2d",33:"15b93c84eb8f7e4e2a45cce7defa5b56",
     35:"d0be7ffd96eeb05508d6032e3f12a05f",37:"004607e357f2f55da7a5f15bda5b40d6"}
def check(codes,n):
    if len(codes)!=COUNTS[n] or len(set(codes))!=COUNTS[n]:
        raise ValueError(f"order {n}: expected {COUNTS[n]} distinct codes, got {len(codes)}")
    for s in codes:
        H=nx.from_graph6_bytes(s.encode("ascii"))
        if len(H)!=n or len(set(dict(H.degree()).values()))!=1:
            raise ValueError("invalid graph order or degree")
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("order",type=int,choices=sorted(MD5));n=p.parse_args().order
    dest=DATA/f"alltrans{n}.g6";provenance=dest.with_suffix(".source.json")
    if dest.exists() and provenance.exists():
        data=dest.read_bytes();m=json.loads(provenance.read_text())
        if m["archive_md5"]==MD5[n] and m["sha256"]==hashlib.sha256(data).hexdigest():
            check(data.decode("ascii").splitlines(),n);print("Verified cached source",n);return
    errors=[]
    for attempt in range(2):
        url=(f"https://zenodo.org/records/4010122/files/alltrans{n}.tar?download=1" if attempt==0 else
             f"https://zenodo.org/api/records/4010122/files/alltrans{n}.tar/content")
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"EPPA-III bounded catalogue/1"}),timeout=30) as r:
                raw=r.read(20_000_001)
            if len(raw)>20_000_000 or hashlib.md5(raw).hexdigest()!=MD5[n]:raise ValueError("archive checksum mismatch or size")
            break
        except Exception as e:errors.append(str(e));time.sleep(1)
    else:raise RuntimeError("download failed: "+str(errors))
    codes=[]
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:*") as tar:
        for m in sorted(tar.getmembers(),key=lambda m:m.name):
            if not m.isfile() or not Path(m.name).name.startswith(f"alltrans{n}_k="):continue
            data=tar.extractfile(m).read()
            if m.name.endswith(".gz"):data=gzip.decompress(data)
            codes.extend(s.strip().removeprefix(">>graph6<<") for s in data.decode("ascii").splitlines() if s.strip() and s.strip()!=">>graph6<<")
    check(codes,n);blob=("\n".join(codes)+"\n").encode("ascii")
    tmp=dest.with_suffix(".tmp");tmp.write_bytes(blob);tmp.replace(dest)
    provenance.write_text(json.dumps({"source":"https://doi.org/10.5281/zenodo.4010122","order":n,"archive_md5":MD5[n],"sha256":hashlib.sha256(blob).hexdigest()},indent=2)+"\n")
    print(f"Verified order {n}: {len(codes)} graphs; archive MD5 {MD5[n]}",flush=True)
if __name__=="__main__":main()
