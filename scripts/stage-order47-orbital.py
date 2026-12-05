"""Append one audited semantic order without altering existing payloads."""
import json, shutil, sys
from pathlib import Path
site, packed, direct, old, audit_path = map(Path, sys.argv[1:6])
fallback_sha = sys.argv[6]
assert len(fallback_sha) == 40 and all(c in "0123456789abcdef" for c in fallback_sha)
def read(p): return json.loads(p.read_text())
def write(p, d): p.write_text(json.dumps(d,indent=2)+"\n")
def size(p): return sum(x.stat().st_size for x in p.rglob("*") if x.is_file())
root=site/"compact-catalogue"
registry=read(root/"index.json")
report=read(root/"report.json")
meta=read(site/"site-meta.json")
whole=read(site/"whole-orbital-report.json")
m=read(direct/"manifest.json")
a=read(audit_path)
p=read(packed/"manifest.json")
r=read(direct/"report.json")
n=m["order"]
assert n==47 and m["schema"]=="eppa-orbital-recipes-v1" and m["scope"]=="complete-semantic"
assert m["records"]==p["records"]==364724 and m["source_commit"]==p["source_commit"]=="860b2d30972bba534978908e4a0622969a8bcdba"
assert a["order"]==n and a["graphs"]==m["records"] and a["source"]==m["source_sha256"]==p["source_sha256"]
assert a["allFiveIndexBytesEqual"] and a["allSourceOrdinalsUnique"] and a["verifiedBothOrientations"]
assert r["graph6Only"] and r["full"] and r["graphs"]==m["records"]
folder="order47"; dst=root/folder
s=registry["orders"][str(n)]
assert s["source_commit"]==m["source_commit"] and s["source_sha256"]==m["source_sha256"]
assert s["scope"]=="ordinary-eppa-complete" and "format" not in s
before,after=size(dst),size(direct)
assert after<before/5, "Semantic archive failed compression gate"
old.mkdir(parents=True,exist_ok=True)
shutil.move(dst,old/folder)
shutil.copytree(direct,dst)
s["format"]="orbital-v1"; s["legacyPages"]=fallback_sha
if "packedManifest" in s: s["legacyPackedManifest"]=s.pop("packedManifest")
row=next(x for x in report["orders"] if x["order"]==n)
row.update(format="orbital-v1",archiveBytes=after,previousArchiveBytes=before)
assert n not in meta["orbital_orders"] and "order47_commit" not in meta
meta["orbital_orders"]=sorted(meta["orbital_orders"]+[n])
meta["order47_commit"]=m["source_commit"]
meta["order47_orbital_fallback"]=fallback_sha
assert whole["schema"]=="eppa-whole-orbital-publication-v1"
assert whole["records"]==sum(x["records"] for x in registry["orders"].values())-m["records"]
assert whole["orders"]==len(registry["orders"])-1
whole["records"]+=m["records"];whole["orders"]+=1
whole["oldArchiveBytes"]+=before;whole["newArchiveBytes"]+=after
whole["changes"].append(dict(order=n,format="orbital-v1",before=before,after=after,graphs=m["records"],audit=a))
write(root/"index.json",registry);write(root/"report.json",report);write(site/"site-meta.json",meta)
whole["siteBytes"]=size(site)
assert whole["siteBytes"]<800_000_000
write(site/"whole-orbital-report.json",whole)
print("STAGED_AUDITED_ORBITAL_ORDER47",whole["records"],before,after)
