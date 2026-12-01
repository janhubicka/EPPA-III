#!/usr/bin/env python3
"""Fail-closed retirement audit for superseded, complete census checkpoints.

The paired archive contains the exact original uncompressed JSONL records,
the original shard inventory and all source summary bytes. The website
must contain the very same archive blobs. Do not run on a partial conversion.
This program never modifies a Git ref. The workflow performs a separate
atomic, lease-checked retirement after this audit and a full restore.
"""
import hashlib
import json
import subprocess
from pathlib import Path
import sys

def require(ok, message):
    if not ok:
        raise ValueError(message)

def gh(path):
    return json.loads(subprocess.check_output(["gh","api",path],text=True))

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def read(p):
    return json.loads(p.read_bytes())

def tree(repo,commit):
    # The recursive Trees REST endpoint can truncate or return incomplete
    # JSON for the large Pages tree. Inspect the exact, shallow-fetched Git
    # object instead; no pagination, API size limit or untrusted row count.
    raw=subprocess.check_output(["git","ls-tree","-r","-l","-z",commit])
    require(raw.endswith(b"\0"),"incomplete local Git tree")
    blobs={}
    for row in raw[:-1].split(b"\0"):
        meta,p=row.split(b"\t",1)
        mode,kind,sha,size=meta.split()
        name=p.decode("utf-8")
        require(kind==b"blob" and mode in (b"100644",b"100755") and name not in blobs,"unexpected Git tree entry")
        blobs[name]={"path":name,"sha":sha.decode("ascii"),"size":int(size)}
    return blobs

def branch(repo,name):
    return gh(f"repos/{repo}/git/ref/heads/{name}")["object"]["sha"]

def run(repo,id,name,head=None):
    r=gh(f"repos/{repo}/actions/runs/{id}")
    require(r["status"]=="completed" and r["conclusion"]=="success" and r["name"]==name,
            f"required workflow did not succeed: {id}")
    if head:
        require(r["head_sha"]==head,"workflow source revision mismatch")
    return r

def audit(repo,request,archive_dir,output):
    q=read(request)
    require(q["schema"]=="eppa-retire-order38-v1","wrong retirement request")
    require(q["orders"]==[38],"only order 38 may be retired")
    old={"38":"f9099706318ff4c58d9ee900ff7e78ffa4162b93"}
    counts={38:814216}
    require(q["sources"]==old,"unexpected original checkpoint revision")
    require(q["conversion_run"]==46561433844 and q["deployment_run"]==46562525171 and q["census_run"]==46538201670,"wrong provenance")
    build=run(repo,q["conversion_run"],"EPPA incremental site","c4cbba81c7dfb301eaccaea288871b6429b58a1c")
    run(repo,q["census_run"],"Bounded order-38 EPPA census","1ee104b05356482010b741a7e7868b6b86804518")
    deploy=run(repo,q["deployment_run"],"Publish EPPA explorer to GitHub Pages")
    require(deploy["head_branch"]=="main" and deploy["event"]=="workflow_run" and
            deploy["created_at"]>=build["created_at"],"wrong deployment provenance")
    require(branch(repo,"gh-pages")==q["pages"] and branch(repo,"eppa-paired-data")==q["archive"],"publication lease changed")
    archive_tree=tree(repo,q["archive"]);pages_tree=tree(repo,q["pages"])
    result=[]
    for n in q["orders"]:
        name=f"order{n}"
        original=f"eppa-order{n}-data";commit=old[str(n)]
        require(branch(repo,original)==commit,"original checkpoint lease changed")
        source_tree=tree(repo,commit)
        a=read(archive_dir/name/"archive.json")
        m=read(archive_dir/name/"manifest.json")
        r=read(archive_dir/name/"report.json")
        require(a["schema"]=="eppa-pair-archive-v2" and not a["sample"] and
                m["scope"]=="ordinary-eppa-complete" and m["order"]==n and
                a["source_commit"]==m["source_commit"]==r["source_commit"]==commit and
                a["source_sha256"]==m["source_sha256"]==r["source_sha256"] and
                m["records"]==r["records"]==r["sourceGraphs"]==counts[n] and
                not r["sample"],"archive coverage or provenance mismatch")
        summary=json.loads(a["source_meta"]["summary.json"])
        require(summary["complete"] is True and summary["source_graphs"]==summary["complete_graphs"]==counts[n] and
                all(x["complete"] and x["statuses"]=={"complete":2*x["source_pairs"]} for x in summary["strata"]),
                "incomplete original checkpoint")
        require(summary["archive_md5"]=="d09a5f14617322d05db581b0c35f8931" and
                summary["source_archive_sha256"]=="4b2513f36e4188d14e203dc2aa0e2457d4be70b32c4efdfa49aee5be3ae10267" and
                summary["complete_pairs"]==summary["source_pairs"]==407108 and summary["pass"]==7,
                "original source provenance mismatch")
        require(digest(a["source_meta"]["summary.json"].encode())==m["source_summary_sha256"],"summary digest mismatch")
        # Account for every original blob. Source JSON summaries are compared
        # byte-for-byte by their Git object hashes. Original shard sizes and
        # names match the conversion's archived inventory; uncompressed
        # contents are separately verified by the recorded conversion and
        # the full independent restoration before deleting the old refs.
        inventory={name+"/"+p for p in a["source_meta"]}
        for p,t in a["source_meta"].items():
            data=t.encode("utf-8")
            blob=hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
            require(source_tree[name+"/"+p]["sha"]==blob,"source summary bytes changed")
        start=0
        for x in a["source_shards"]:
            p=name+"/"+x["path"]
            require(p not in inventory and x["start"]==start and x["pairs"]>0 and
                    source_tree[p]["size"]==x["packedBytes"],"source shard inventory mismatch")
            inventory.add(p);start+=x["pairs"]
        require(start*2==counts[n] and inventory==set(source_tree),"unaccounted original data")
        prefix=name+"/"
        archived={p:x for p,x in archive_tree.items() if p.startswith(prefix)}
        published={p.removeprefix("compact-catalogue/"):x for p,x in pages_tree.items() if p.startswith("compact-catalogue/"+prefix)}
        require(archived.keys()==published.keys() and all(x["sha"]==published[p]["sha"] for p,x in archived.items()),
                "archive differs from website")
        result.append({"order":n,"graphs":counts[n],"old_branch":original,"old_commit":commit,
                       "source_sha256":a["source_sha256"],"source_summary_sha256":m["source_summary_sha256"],
                       "original_files":len(source_tree),"original_tree_bytes":sum(x["size"] for x in source_tree.values()),
                       "paired_files":len(archived),"paired_tree_bytes":sum(x["size"] for x in archived.values())})
    receipt={"schema":"eppa-checkpoint-retirement-v1","archive_base":q["archive"],"pages":q["pages"],
             "conversion_run":q["conversion_run"],"deployment_run":q["deployment_run"],"census_run":q["census_run"],"orders":result,
             "scope":"Original complete checkpoint refs only; no public files, solver history or other branches removed."}
    output.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))

if __name__=="__main__":
    repo,req,archive,output=sys.argv[1:]
    audit(repo,Path(req),Path(archive),Path(output))
