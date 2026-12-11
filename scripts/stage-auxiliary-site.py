#!/usr/bin/env python3
"""Stage verified auxiliary indices; never rewrite existing archive payloads."""
import gzip,hashlib,json,shutil,sys
from pathlib import Path
site,artifact=map(Path,sys.argv[1:3])
web=Path("webapp")
read=lambda p:json.loads(p.read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def write(p,x):p.write_text(json.dumps(x,indent=2)+"\n")
root=site/"compact-catalogue";registry=read(root/"index.json")
reverse=read(artifact/"reverse/index.json");classes=read(artifact/"classification/index.json")
classmap={x["order"]:x for x in classes["orders"]}
assert reverse["schema"]=="eppa-reverse-index-v1" and classes["schema"]=="eppa-classification-index-v1"
assert sum(x["records"] for x in reverse["orders"])==14147781 and len(reverse["orders"])==44
assert set(map(int,registry["orders"]))=={x["order"] for x in reverse["orders"]}
assert len(classmap)==10
aux=site/"auxiliary";assert not aux.exists();aux.mkdir()
def copy_payload(src,dest,p,name):
    packed=(src/p["file"]).read_bytes();raw=gzip.decompress(packed)
    assert len(packed)==p["packedBytes"] and len(raw)==p["bytes"] and sha(raw)==p["sha256"]
    (dest/name).write_bytes(packed)
    return {**p,"file":name}
entries=[]
for r in reverse["orders"]:
    n=r["order"];spec=registry["orders"][str(n)];folder=f"order{n:02d}"
    assert spec["source_sha256"]==r["source_sha256"] and spec["records"]==r["records"] and spec["format"]==r["format"]
    assert sha((root/spec["file"]).read_bytes())==r["archive_manifest_sha256"]
    dest=aux/folder;dest.mkdir();src=artifact/"reverse"/folder
    entry={k:r[k] for k in ("order","format","records","source_sha256","archive_manifest_sha256","types","maximal_orbits","independentChecks")}
    for key,name in [("payload","reverse.json.gz"),("signatures","signatures.bin.gz")]:
        entry[key]=copy_payload(src,dest,r[key],name)
    if spec["format"]=="orbital-v1":
        entry["typeSets"]=copy_payload(src,dest,r["typeSets"],"type-sets.json.gz")
        entry["signatureSets"]=r["signatureSets"]
    if n in classmap:
        a=classmap[n]
        assert a["complete"] and a["records"]==r["records"] and a["source_sha256"]==r["source_sha256"] and a["archive_manifest_sha256"]==r["archive_manifest_sha256"]
        entry["classification"]=copy_payload(artifact/"classification",dest,a,"classification.json.gz")
    spec["auxiliary"]=entry;entries.append(entry)
write(root/"index.json",registry)
write(aux/"index.json",{"schema":"eppa-public-auxiliary-v1","source_pages":"30538e718f97fd2fddcd671e9d446edb552344ca","publication_base":"d8a5fd59bb5040fd83570351b9be9d8ef54ff1e4","audit_run":48738296842,"orders":entries})
# Preserve the legacy storage scope metadata: the new auxiliary index has
# its own independent checksums and is an additive overlay.
for f in ("orbital-reader.mjs","orbital-compact-adapter.mjs","compact-browse.mjs","coverage.mjs","auxiliary-reader.mjs","auxiliary-query.mjs","orbital-reverse.mjs","coverage-auxiliary.mjs"):
    shutil.copyfile(web/f,site/f)
def patch(name,old,new):
    p=site/name;s=p.read_text();assert old in s,(name,old);p.write_text(s.replace(old,new))
patch("index.html","app.mjs?v=results-scroll-1","app.mjs?v=auxiliary-2")
assert "style.css?v=results-scroll-1" in (site/"index.html").read_text()
assert "text.className='result-copy';detail.className='result-size'" in (site/"app.mjs").read_text()
css=(site/"style.css").read_bytes()
assert hashlib.sha1(b"blob "+str(len(css)).encode()+b"\0"+css).hexdigest()=="57b421fe345892cdadd398990ac0382b102d8d74"
patch("app.mjs","compact-browse.mjs?v=orbital-whole-1","compact-browse.mjs?v=auxiliary-2")
patch("app.mjs","worker.mjs?v=orbital-whole-1","worker.mjs?v=auxiliary-2")
patch("worker.mjs","from './compact-browse.mjs?v=orbital-whole-1'","from './compact-browse.mjs?v=auxiliary-2'")
patch("coverage.html","coverage.mjs?v=paired-archive-2","coverage.mjs?v=auxiliary-2")
patch("coverage.html","Theorem classification and minimal-obstacle annotations are not published. Unavailable annotations are not negative results.","See the full auxiliary coverage matrix for the separately published reverse indices, theorem annotations and obstacle analysis. Unavailable annotations are not negative results.")
meta=read(site/"site-meta.json");meta["auxiliary_audit_run"]=48738296842;meta["auxiliary_source_pages"]="30538e718f97fd2fddcd671e9d446edb552344ca";meta["auxiliary_publication_base"]="d8a5fd59bb5040fd83570351b9be9d8ef54ff1e4";write(site/"site-meta.json",meta)
whole=read(site/"whole-orbital-report.json")
whole["auxiliaryBytes"]=sum(p.stat().st_size for p in aux.rglob("*") if p.is_file())
whole["siteBytes"]=sum(p.stat().st_size for p in site.rglob("*") if p.is_file() and p.name!=".git")
assert whole["siteBytes"]<800_000_000
write(site/"whole-orbital-report.json",whole)
print("STAGED_FULL_AUXILIARY",len(entries),sum(x["records"] for x in entries),whole["auxiliaryBytes"])
