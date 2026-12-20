#!/usr/bin/env python3
"""Read only pinned order-46 Git trees; fetch one contiguous bounded batch.
No raw Git writes. Original packed object IDs and sizes are checked before use.
The full inventory includes every original result/index metadata blob.
"""
import argparse, hashlib, json, os, re, shutil, subprocess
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
    print("ORDER46_EXACT_BLOBS",len(files),sum(n for _,_,n in files),flush=True)

REPO = "janhubicka/EPPA-III"
SOURCE_SHA = "40aa47555c7e2a066e1f33f66e5f98634f3cd83d5a4c430653b90a92c03dfb61"
SOURCE_MD5 = "5f3e57a07f635e849f40f68cf20bb7ba"
GRAPHS, PAIRS, SHARDS = 34333800, 17166900, 4206
def sha(x): return hashlib.sha256(x).hexdigest()
def inv(tree, prefix):
    assert all(p.startswith(prefix) for p in tree)
    short = {p[len(prefix):]:v for p,v in tree.items()}
    for p in short:
        assert re.fullmatch(r"(?:summary\.json|degree(?:0[0-9]|1[0-9]|2[0-2])/(?:shard[0-9]{4}\.jsonl\.gz|summary\.json|manifest\.json))",p),p
    return short
def inventory_bytes(tree):
    return "".join(f"{p}\t{h}\t{n}\n" for p,(h,n) in sorted(tree.items())).encode()
def plan(q, source, index, pages):
    assert q["order"]==46 and q["source_graphs"]==GRAPHS and q["source_pairs"]==PAIRS
    assert q["source_archive_sha256"]==SOURCE_SHA and q["source_archive_md5"]==SOURCE_MD5
    assert q["total_shards"]==SHARDS
    src = inv(source,"order46/"); idx = inv(index,"order46-index/")
    sp = sorted(p for p in src if p.endswith(".jsonl.gz"))
    assert len(sp)==SHARDS and sp==sorted(p for p in idx if p.endswith(".jsonl.gz"))
    assert set(src)-set(sp)=={"summary.json"}|{f"degree{d:02d}/summary.json" for d in range(23)}
    assert set(idx)-set(sp)=={f"degree{d:02d}/manifest.json" for d in range(23)}
    for t,kind in ((src,"source"),(idx,"index")):
        b=inventory_bytes(t)
        assert sha(b)==q[kind+"_inventory_sha256"]
        assert sum(n for _,n in t.values())==q[kind+"_tree_bytes"]
    assert sum(n for _,n in pages.values())==q["current_site_bytes"]
    first=q["first_shard"]; selected=q["selected_shards"]
    assert type(first) is int and 0<=first<SHARDS and 1<=len(selected)<=256
    assert first+len(selected)<=SHARDS and selected==sp[first:first+len(selected)]
    assert sum(src[p][1] for p in selected)==q["selected_packed_bytes"]
    assert sum(idx[p][1] for p in selected)==q["selected_index_packed_bytes"]
    ds=sorted({p.split("/")[0] for p in selected})
    files=[(Path("source")/p,*src[p]) for p in sorted(set(selected+["summary.json"]+[d+"/summary.json" for d in ds]))]
    files += [(Path("index46")/p,*idx[p]) for p in sorted(set(selected+[d+"/manifest.json" for d in ds]))]
    files.append((Path("public-index.json"),*pages["compact-catalogue/index.json"]))
    assert sum(n for _,_,n in files)<600_000_000
    return src,idx,files
def verify(q):
    s=json.loads(Path("source/summary.json").read_text())
    assert s["schema"]=="eppa-order46-sharded-v1" and s["order"]==46 and s["complete"] is True
    assert s["pass"]==q["source_pass"]
    assert s["source_graphs"]==s["complete_graphs"]==GRAPHS
    assert s["source_pairs"]==s["complete_pairs"]==PAIRS
    assert s["archive_md5"]==s["source_certificate"]["archive_md5"]==SOURCE_MD5
    assert s["source_archive_sha256"]==s["source_certificate"]["archive_sha256"]==SOURCE_SHA
    assert len(s["strata"])==23 and s["shard_pairs"]==s["large_shard_pairs"]==4096
    assert sum(x["source_shards"] for x in s["strata"])==SHARDS
    assert sum(x["source_pairs"] for x in s["strata"])==PAIRS
    assert all(x["complete"] and x["complete_pairs"]==x["source_pairs"] and x["complete_shards"]==list(range(x["source_shards"])) for x in s["strata"])
    cert=(json.dumps(s["source_certificate"],indent=2)+"\n").encode()
    assert sha(cert)=="e11f4fdd5ed563974f8fc69d0d44045d5b3970fb4d3bd8c2e4446fee647226bc"
    public=json.loads(Path("public-index.json").read_text())["orders"]
    assert "46" not in public and all(str(i) in public for i in range(1,48) if i!=46)
    assert public["44"]["records"]==39134640
    assert public["40"]["source_commit"]=="8ea1e81d62c4e93a1847b9a49b8115498ecbd673" and public["40"]["records"]==13104170
    assert public["42"]["source_commit"]=="e244744a5d35af40e29580c8bbe7d93af9291cda" and public["42"]["records"]==9462226
    pairs=0
    for p in q["selected_shards"]:
        d,f=p.split("/")
        m=json.loads(Path("index46",d,"manifest.json").read_text())
        assert m["source_archive_sha256"]==SOURCE_SHA and m["order"]==46
        a=next(x for x in m["shards"] if x["file"]==f)
        assert a["packed_sha256"]==sha(Path("index46",p).read_bytes())
        pairs+=a["pairs"]
    assert pairs==q["expected_pairs"]
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("request",type=Path);a=p.parse_args()
    q=json.loads(a.request.read_text());repo=os.environ["GITHUB_REPOSITORY"]
    assert repo==REPO and shutil.disk_usage(".").free>10_000_000_000
    src,idx,files=plan(q,tree(repo,q["source"]),tree(repo,q["index"]),tree(repo,q["pages"]))
    Path("source-inventory.tsv").write_bytes(inventory_bytes(src))
    Path("index-inventory.tsv").write_bytes(inventory_bytes(idx))
    restore(files);verify(q)
    print("ORDER46_PINNED_BATCH_INPUT_VERIFIED",len(files),q["expected_pairs"])
