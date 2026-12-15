#!/usr/bin/env python3
"""Materialize only requested order-46 checkpoint and certified index shards."""
import argparse,json,subprocess
from pathlib import Path
def git(*args):return subprocess.check_output(["git",*args])
def restore(sha,path,dest,required=True):
    found=git("ls-tree","--name-only",sha,"--",path).decode().splitlines()
    if not found:
        if required:raise ValueError("missing immutable path "+path)
        return
    assert found==[path],found
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("wb") as out:subprocess.run(["git","show",sha+":"+path],stdout=out,check=True)
p=argparse.ArgumentParser()
p.add_argument("--request",type=Path,required=True);p.add_argument("--base",required=True);p.add_argument("--index-commit",required=True)
p.add_argument("--root",type=Path,required=True);p.add_argument("--index",type=Path,required=True);p.add_argument("--part",type=int,choices=[0,1])
a=p.parse_args();q=json.loads(a.request.read_text());assert q["checkpoint"]==a.base
assert q["order"]==46 and q["runners"]==2 and q["mode"]=="indexed-multidegree"
allids=[tuple(x) for g in q["parts"] for x in g];assert allids and len(allids)==len(set(allids))
assert all(type(d)is int and type(i)is int and 0<=d<23 and i>=0 for d,i in allids)
ids=q["parts"][a.part] if a.part is not None else allids
restore(a.base,"order46/summary.json",a.root/"summary.json")
for d in sorted({d for d,i in allids}):
    f=f"degree{d:02d}"
    restore(a.base,"order46/"+f+"/summary.json",a.root/f/"summary.json",False)
    restore(a.index_commit,"order46-index/"+f+"/manifest.json",a.index/f/"manifest.json")
for d,i in ids:
    f=f"degree{d:02d}";name=f"shard{i:04d}.jsonl.gz"
    restore(a.base,"order46/"+f+"/"+name,a.root/f/name,False)
    restore(a.index_commit,"order46-index/"+f+"/"+name,a.index/f/name)

