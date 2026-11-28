#!/usr/bin/env python3
"""Fetch and verify the missing order-24 Holt--Royle source archive."""
import gzip
import hashlib
import io
from pathlib import Path
import tarfile
import urllib.request
import networkx as nx

ROOT = Path(__file__).resolve().parent / "data" / "alltrans"
URL = "https://zenodo.org/records/4010122/files/alltrans24.tar?download=1"
MD5 = "ae25f5d4de95d23be208958d142362a2"

def main():
    dest = ROOT / "alltrans24.g6"
    if dest.exists():
        lines = dest.read_text().splitlines()
        if len(lines)==15506 and len(set(lines))==15506:
            return
        raise ValueError("existing order-24 file has wrong census count")
    import time
    errors=[]
    for attempt in range(4):
        try:
            url = URL if attempt%2==0 else "https://zenodo.org/api/records/4010122/files/alltrans24.tar/content"
            request = urllib.request.Request(url,headers={"User-Agent":"EPPA-III catalogue/1"})
            with urllib.request.urlopen(request,timeout=120) as response:
                data = response.read()
            break
        except Exception as exc:
            errors.append(str(exc))
            time.sleep(2**attempt)
    else:
        raise RuntimeError("order-24 download failed: "+str(errors))
    if hashlib.md5(data).hexdigest()!=MD5:
        raise ValueError("Holt--Royle archive checksum mismatch")
    codes = []
    with tarfile.open(fileobj=io.BytesIO(data),mode="r:*") as tar:
        for member in sorted(tar.getmembers(),key=lambda m:m.name):
            if not member.isfile() or not Path(member.name).name.startswith("alltrans24_k="):
                continue
            raw = tar.extractfile(member).read()
            if member.name.endswith(".gz"):
                raw = gzip.decompress(raw)
            for s in raw.decode("ascii").splitlines():
                s=s.strip().removeprefix(">>graph6<<")
                if s:
                    H=nx.from_graph6_bytes(s.encode("ascii"))
                    if len(H)!=24 or len(set(dict(H.degree()).values()))!=1:
                        raise ValueError("invalid census record")
                    codes.append(s)
    if len(codes)!=15506 or len(set(codes))!=15506:
        raise ValueError(f"expected 15506 distinct graphs, got {len(codes)}")
    dest.write_text("\n".join(codes)+"\n",encoding="ascii")
    print(f"Verified {len(codes)} order-24 graph6 records; archive MD5 {MD5}")

if __name__=="__main__":
    main()
