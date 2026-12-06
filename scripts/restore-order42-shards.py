#!/usr/bin/env python3
"""Restore only explicitly assigned immutable source and result shard blobs."""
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
d=q["degree"];assert 11<=d<=20
folder=f"degree{d:02d}";ids=q["parts"][a.part] if a.part is not None else [i for g in q["parts"] for i in g]
assert len(ids)==len(set(ids))
restore(a.base,"order42/summary.json",a.root/"summary.json")
restore(a.base,"order42/"+folder+"/summary.json",a.root/folder/"summary.json",False)
restore(a.index_commit,"order42-index/"+folder+"/manifest.json",a.index/"manifest.json")
for i in ids:
    name=f"shard{i:04d}.jsonl.gz"
    restore(a.base,"order42/"+folder+"/"+name,a.root/folder/name,False)
    restore(a.index_commit,"order42-index/"+folder+"/"+name,a.index/name)
