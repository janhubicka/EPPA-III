#!/usr/bin/env python3
"""Read only pinned Git tree metadata and fetch a bounded list of exact blobs."""
import argparse, json, os, re, subprocess
from pathlib import Path

def run(*a, **kw):
    return subprocess.check_output(a, **kw)

def api(repo, path):
    return json.loads(run("gh", "api", f"repos/{repo}/{path}"))

def tree(repo, commit):
    root=api(repo, "git/commits/"+commit)["tree"]["sha"]
    t=api(repo, f"git/trees/{root}?recursive=1")
    assert not t["truncated"] and t["sha"]==root
    out={}
    for x in t["tree"]:
        if x["type"]=="tree": continue
        assert x["type"]=="blob" and x["mode"] in ("100644","100755")
        assert x["path"] not in out and type(x["size"]) is int and x["size"]>=0
        assert re.fullmatch(r"[a-f0-9]{40}",x["sha"])
        out[x["path"]]=(x["sha"],x["size"])
    return out

def plan(q, source, pages):
    assert sum(n for p,(_,n) in source.items() if p.startswith("order44/"))==q["source_tree_bytes"]
    assert sum(n for _,n in pages.values())==q["current_site_bytes"]
    shards=q["selected_shards"]
    all_shards=sorted(p.removeprefix("order44/") for p in source if p.startswith("order44/") and p.endswith(".jsonl.gz"))
    assert len(all_shards)==q["total_shards"]==4791
    assert 0<=q["first_shard"]<len(all_shards) and 1<=len(shards)<=256
    assert shards==all_shards[q["first_shard"]:q["first_shard"]+len(shards)]
    assert len(shards)==len(set(shards)) and all(re.fullmatch(r"degree(?:0[0-9]|1[0-9]|2[01])/shard[0-9]{4}\.jsonl\.gz",p) for p in shards)
    assert sum(source["order44/"+p][1] for p in shards)==q["selected_packed_bytes"]
    chosen=sorted(set(shards+["summary.json"]+[p.split("/")[0]+"/summary.json" for p in shards]))
    files=[(Path("source")/p,*source["order44/"+p]) for p in chosen]
    files.append((Path("public-index.json"),*pages["compact-catalogue/index.json"]))
    assert sum(n for _,_,n in files)<600_000_000
    return files

def restore(files):
    # Explicit object requests (same protocol as Git's promisor lazy fetch),
    # never ls-tree -l on a blobless checkout: it fetches all missing sizes.
    oids=sorted(set(oid for _,oid,_ in files))
    subprocess.run(["git","-c","fetch.negotiationAlgorithm=noop","fetch","origin",
                    "--no-tags","--no-write-fetch-head","--recurse-submodules=no",
                    "--filter=blob:none","--stdin"],input="\n".join(oids)+"\n",text=True,check=True,timeout=600)
    env=dict(os.environ,GIT_NO_LAZY_FETCH="1")
    for dest,oid,n in files:
        dest.parent.mkdir(parents=True,exist_ok=True)
        assert not dest.exists()
        with dest.open("wb") as f:
            subprocess.run(["git","cat-file","blob",oid],stdout=f,env=env,check=True)
        assert dest.stat().st_size==n
        assert run("git","hash-object","--no-filters",str(dest)).decode().strip()==oid
    print("ORDER44_PILOT_EXACT_BLOBS",len(files),sum(n for _,_,n in files),flush=True)

if __name__=="__main__":
    import shutil
    p=argparse.ArgumentParser();p.add_argument("request",type=Path);a=p.parse_args()
    q=json.loads(a.request.read_text());repo=os.environ["GITHUB_REPOSITORY"]
    assert shutil.disk_usage(".").free>10_000_000_000
    source=tree(repo,q["source"]);pages=tree(repo,q["pages"])
    restore(plan(q,source,pages))
