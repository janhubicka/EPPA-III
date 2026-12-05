"""Register only the independently audited order-45 labelled orbital addition."""
import json,sys
from pathlib import Path
site,archive,cert_path=map(Path,sys.argv[1:])
read=lambda p:json.loads(p.read_text())
def write(p,value):p.write_text(json.dumps(value,indent=2)+"\n")
size=lambda p:sum(x.stat().st_size for x in p.rglob("*") if x.is_file() and x.name!=".git")
root=site/"compact-catalogue"
registry=read(root/"index.json");report=read(root/"report.json")
meta=read(site/"site-meta.json");whole=read(site/"whole-orbital-report.json")
m=read(archive/"manifest.json");a=read(archive/"labelled-report.json");c=read(cert_path)
s=registry["orders"]["45"]
assert m["order"]==45 and m["records"]==c["graphs"]==a["graphs"]==399420 and m["singletons"]==c["singletons"]==130
assert m["schema"]=="eppa-compact-groups-v3" and m["orbitalLabels"]["schema"]=="eppa-labelled-orbits-v1"
assert m["source_commit"]==c["source"]==s["source_commit"]=="353fe427d626a2f96ce241896e272332365412ff"
assert m["source_sha256"]==a["source_sha256"]==c["source_sha256"]==s["source_sha256"]
assert a["exactRows"] and a["exactAnnotations"] and a["allFiveIndexBytesEqual"] and c["exactRestore"] and c["exactIndices"]
assert s["scope"]=="ordinary-eppa-complete" and "format" not in s and "packedManifest" not in s
assert size(root/"order45")==c["newBytes"]
s["format"]="orbital-labelled-v2"
row=next(x for x in report["orders"] if x["order"]==45)
row.update(format="orbital-labelled-v2",archiveBytes=c["newBytes"],previousArchiveBytes=c["oldBytes"])
assert "order45_commit" not in meta and 45 not in meta["orbital_labelled_orders"]
meta["order45_commit"]=m["source_commit"]
meta["orbital_labelled_orders"]=sorted(meta["orbital_labelled_orders"]+[45])
assert whole["schema"]=="eppa-whole-orbital-publication-v1"
assert whole["records"]==sum(x["records"] for x in registry["orders"].values())-m["records"]
assert whole["orders"]==len(registry["orders"])-1
whole["records"]+=399420;whole["orders"]+=1
whole["oldArchiveBytes"]+=c["oldBytes"];whole["newArchiveBytes"]+=c["newBytes"]
whole["changes"].append(dict(order=45,format="orbital-labelled-v2",before=c["oldBytes"],after=c["newBytes"],graphs=399420,audit=a))
write(root/"index.json",registry);write(root/"report.json",report);write(site/"site-meta.json",meta)
whole["siteBytes"]=size(site)
assert whole["siteBytes"]<800_000_000
write(site/"whole-orbital-report.json",whole)
print("STAGED_VERIFIED_ORDER45",whole["records"],c["oldBytes"],c["newBytes"])
