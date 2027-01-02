#!/usr/bin/env python3
"""Package already verified order49 checkpoints; no solving or Git data refs."""
import hashlib,json,os,subprocess,sys,shutil
from pathlib import Path
repo="janhubicka/EPPA-III"
root=Path("/tmp/order49-final-input")
out=Path("/tmp/order49-final-assets")
out.mkdir(exist_ok=False)
def run(*a):return subprocess.check_output(a,text=True)
def api(p):return json.loads(run("gh","api",f"repos/{repo}/{p}"))
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
inv=json.loads(Path("eppa-tester/order49-final-parts.json").read_text())
for item in inv:
    tag=item["tag"]
    r=api("releases/tags/"+tag)
    assert r["immutable"] and not r["draft"]
    name="order49-pilot-checkpoint.zip" if item["batch"]==-1 else f"order49-part-{item['part']}.zip"
    a=next(x for x in r["assets"] if x["name"]==name)
    assert a["digest"]=="sha256:"+item["sha256"]
    p=root/str(item["batch"])/name
    assert sha(p)==item["sha256"]
    dest=f"checkpoint-{item['batch']:04d}-{item['part']}.zip"
    shutil.copyfile(p,out/dest)
    item.update(asset=dest,release_id=r["id"],asset_id=a["id"],bytes=a["size"])
for f in ["scripts/generate-order49-source.cpp","scripts/rook-order49-exact.py","scripts/rook_order49_loader.py","scripts/order49-pilot.py","scripts/audit-order49-final-coverage.py","benchmarks/order49-rook-proof.md","eppa-tester/order49-402189-rook-certificate.json"]:
    shutil.copyfile(f,out/Path(f).name)
for f in ["build_eppa_catalogue.py","odd_census.py","graph6_selection.py","exact_triangular.py","exact_double_families.py","witness_io.py"]:
    shutil.copyfile(Path("/tmp/eppa49-frozen/eppa-tester")/f,out/f)
shutil.copyfile("/tmp/order49-pairs.txt",out/"source-masks.txt")
manifest=dict(schema="eppa-order49-final-v1",order=49,graphs=816730,groups=408410,pairs=408320,singletons=90,
 source_mask_sha256="c56d76c05a57ff62a56e1b80c4c09b29aaf7cc8bde40a57595937f506b907aef",
 canonical_pairs_sha256="17a8d98701e27e6da9e809286057b281915cdfafee6604996a8b5e3f2fcf23ab",
 frozen_solver="1d2b46c74aae8343dac3fc66bebd38a9e78d2cba",
 inventory=inv,files={p.name:dict(bytes=p.stat().st_size,sha256=sha(p)) for p in sorted(out.iterdir())},
 run_id=int(os.environ["GITHUB_RUN_ID"]),head_sha=os.environ["GITHUB_SHA"],coverage_audit="passed")
(out/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
print("ORDER49_FINAL_ASSETS",len(list(out.iterdir())),sha(out/"manifest.json"))
