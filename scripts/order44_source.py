#!/usr/bin/env python3
"""Streaming source certification for the checksum-pinned Holt--Royle order 44."""
import argparse, gzip, hashlib, json, re, tarfile, urllib.request
from pathlib import Path

N=44
TOTAL=39134640
MD5="445f8b5f4bb19b01733a000917d0a913"
LIMIT=5_000_000_000
URL="https://zenodo.org/records/4010122/files/alltrans44.tar?download=1"

POPCOUNT=bytes((i-63).bit_count() if 63<=i<=126 else 0 for i in range(256))

def require(ok,msg):
    if not ok: raise ValueError(msg)

def archive_identity(path):
    h=hashlib.md5();s=hashlib.sha256();size=0
    with path.open("rb") as f:
        for data in iter(lambda:f.read(1<<20),b""):
            size+=len(data);require(size<=LIMIT,"archive exceeds size cap")
            h.update(data);s.update(data)
    require(h.hexdigest()==MD5,"wrong Holt--Royle archive MD5")
    return dict(archive_md5=MD5,archive_sha256=s.hexdigest(),archive_bytes=size)

def ensure(path):
    if not path.exists():
        path.parent.mkdir(parents=True,exist_ok=True)
        tmp=path.with_suffix(".tmp")
        try:
            request=urllib.request.Request(URL,headers={"User-Agent":"EPPA-III order44 census"})
            size=0
            with urllib.request.urlopen(request,timeout=60) as f,tmp.open("wb") as out:
                for data in iter(lambda:f.read(1<<20),b""):
                    size+=len(data);require(size<=LIMIT,"source download size cap")
                    out.write(data)
            archive_identity(tmp);tmp.replace(path)
        finally: tmp.unlink(missing_ok=True)
    return archive_identity(path)

def degree_members(tar):
    result={}
    for m in tar.getmembers():
        match=re.fullmatch(r"alltrans44_k=(\d+)(\.gz)?",Path(m.name).name)
        if not m.isfile() or not match: continue
        d=int(match[1]);require(0<=d<N and d not in result,"duplicate or invalid valency member")
        result[d]=(m,bool(match[2]))
    require(set(result)==set(range(N)),"missing degree member")
    return result

def read_degree(tar,item,retain=False):
    m,z=item;seen=set();digest=hashlib.sha256();codes=[];count=0
    degree=int(re.fullmatch(r"alltrans44_k=(\d+)(\.gz)?",Path(m.name).name)[1])
    expected_edges=N*degree//2
    raw=tar.extractfile(m);require(raw is not None,"unreadable degree member")
    f=gzip.GzipFile(fileobj=raw) if z else raw
    try:
        for l in f:
            s=l.strip()
            if not s or s==b">>graph6<<":continue
            s=s.removeprefix(b">>graph6<<")
            require(len(s)==159 and s[0]==N+63 and min(s)>=63 and max(s)<=126,"invalid order-44 graph6")
            # 946 adjacency bits occupy 158 sextets with two zero padding bits.
            require((s[-1]-63)&3==0,"nonzero graph6 padding")
            require(sum(s[1:].translate(POPCOUNT))==expected_edges,"wrong degree-stream edge count")
            require(s not in seen,"duplicate source code")
            seen.add(s);digest.update(s+b"\n");count+=1
            if retain:codes.append(s.decode("ascii"))
    finally:
        f.close();raw.close()
    return dict(count=count,sha256=digest.hexdigest()),codes

def certify(path,identity):
    with tarfile.open(path,"r:*") as tar:
        members=degree_members(tar);rows=[]
        for d in range(N):
            info,_=read_degree(tar,members[d]);rows.append(dict(degree=d,**info))
            print("SOURCE44_DEGREE",d,info["count"],flush=True)
    counts=[r["count"] for r in rows]
    require(sum(counts)==TOTAL and all(counts[d]==counts[N-1-d] for d in range(N//2)),"source or complement count mismatch")
    return dict(schema="eppa-order44-source-v1",order=N,source_graphs=TOTAL,source_pairs=TOTAL//2,**identity,degrees=rows)

def load_certificate(path,archive):
    c=json.loads(path.read_text());identity=archive_identity(archive);rows=c["degrees"]
    require(c["schema"]=="eppa-order44-source-v1" and c["order"]==N and c["source_graphs"]==TOTAL and c["source_pairs"]==TOTAL//2 and all(c[k]==v for k,v in identity.items()),"wrong source certificate")
    counts=[r["count"] for r in rows]
    require([r["degree"] for r in rows]==list(range(N)) and all(type(n) is int and n>=0 for n in counts) and sum(counts)==TOTAL and all(counts[d]==counts[N-1-d] for d in range(N//2)),"wrong certificate counts")
    return c

def selected(path,c,degrees):
    by={}
    with tarfile.open(path,"r:*") as tar:
        members=degree_members(tar)
        for d in sorted({v for x in degrees for v in (x,N-1-x)}):
            info,codes=read_degree(tar,members[d],True)
            require(dict(degree=d,**info)==c["degrees"][d],"degree source digest mismatch")
            by[d]=codes
    return by

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("archive",type=Path);p.add_argument("output",type=Path);p.add_argument("--previous",type=Path)
    a=p.parse_args();identity=ensure(a.archive)
    if a.previous:
        c=load_certificate(a.previous,a.archive)
    else:c=certify(a.archive,identity)
    a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(c,indent=2)+"\n")
    print("ORDER44_SOURCE_VERIFIED",c["archive_sha256"],c["source_graphs"],flush=True)
