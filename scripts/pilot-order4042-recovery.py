#!/usr/bin/env python3
"""Read-only pilot for the two completed censuses. No releases or refs are written."""
import gzip, hashlib, importlib, json, os, re, shutil, subprocess, sys
from pathlib import Path
R=importlib.import_module("restore-order44-pilot")
def check(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def oid(b): return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
def load(p): return json.loads(Path(p).read_text())
def dump(p,v): Path(p).write_text(json.dumps(v,indent=2)+"\n")
def ref(name):
    return subprocess.check_output(["git","ls-remote","origin","refs/heads/"+name],text=True).split()[0]
def run(*a,timeout=900):
    subprocess.run(a,check=True,timeout=timeout)
q0=load("eppa-tester/order4042-recovery-pilot-request.json")
repo=os.environ["GITHUB_REPOSITORY"]
check(repo=="janhubicka/EPPA-III" and q0["retirement_authorized"] is False,"wrong repository or authority")
check([q["order"] for q in q0["orders"]]==[40,42],"wrong orders")
out=Path("legacy-recovery-pilot");out.mkdir()
def preflight():
    check(shutil.disk_usage(".").free>5_000_000_000,"insufficient free disk")
    check(ref("gh-pages")==q0["pages"],"Pages changed; re-audit pinned source registry")
    active=[]
    for status in ("queued","in_progress","waiting","requested","pending"):
        data=R.api(repo,"actions/runs?status="+status+"&per_page=100")
        check(data["total_count"]<=100,"active runs truncated")
        for r in data["workflow_runs"]:
            if r["id"]==int(os.environ["GITHUB_RUN_ID"]): continue
            name=r["name"].lower()
            if any(s in name for s in ("order 40","order-40","order40","order 42","order-42","order42","publish","pages","retire","recovery")): active.append([r["id"],name,status])
    check(not active,active)
    for q in q0["orders"]:
        for k,b in [("source",f"eppa-order{q['order']}-data"),("index",f"eppa-order{q['order']}-index-data")]:
            check(ref(b)==q[k],"pinned raw ref changed: "+b)
    reg=R.tree(repo,q0["pages"])["compact-catalogue/index.json"]
    R.restore([(out/"public-index.json",*reg)])
    public=load(out/"public-index.json")["orders"]
    check(all(str(n) in public for n in range(1,48) if n!=46),"ordinary catalogue coverage changed")
    for q in q0["orders"]:
        p=public[str(q["order"])]
        check(p["source_commit"]==q["source"] and p["records"]==q["source_graphs"] and p["format"]=="orbital-v1","public source mismatch")
def prepare(q,d):
    n=q["order"]
    spec={}
    for k,prefix,folder in [("source",f"order{n}/","source"),("index",f"order{n}-index/","index")]:
        t=R.tree(repo,q[k])
        check(all(p.startswith(prefix) for p in t),"unrelated data in dedicated ref")
        check(len(t)==q[k+"_tree_files"] and sum(v[1] for v in t.values())==q[k+"_tree_bytes"],"pinned tree mismatch")
        t={p.removeprefix(prefix):v for p,v in t.items()}
        check(all(re.fullmatch(r"(summary\.json|degree\d\d/(?:summary|manifest)\.json|degree\d\d/shard\d{4}\.jsonl\.gz)",p) for p in t),"unexpected path")
        check(sum(p.endswith(".gz") for p in t)==q[k+"_tree_shards"],"shard count")
        for p,(h,size) in q[k+"_selected"].items(): check(t[p]==(h,size),"selected blob changed")
        spec[k]=t
        (d/f"{k}-inventory.tsv").write_text("".join(f"{p}\t{h}\t{z}\n" for p,(h,z) in sorted(t.items())))
    raw={p for p in spec["source"] if p.endswith(".gz")}
    index={p for p in spec["index"] if p.endswith(".gz")}
    check(index<=raw and set(q["selected_shards"])<=index and set(q["legacy_shards"])<=raw-index,"shard classes")
    legacy=sorted(raw-index)
    dump(d/"inventory-report.json",dict(order=n,source=q["source"],index=q["index"],source_shards=len(raw),index_shards=len(index),legacy_shards=len(legacy),legacy_bytes=sum(spec["source"][p][1] for p in legacy),source_tree_bytes=q["source_tree_bytes"],index_tree_bytes=q["index_tree_bytes"],source_inventory_sha256=sha((d/"source-inventory.tsv").read_bytes()),index_inventory_sha256=sha((d/"index-inventory.tsv").read_bytes())))
    files=[]
    for k,folder in [("source","source"),("index","index")]:
        for p,(h,z) in q[k+"_selected"].items():
            if k=="source" and p in q["legacy_shards"]: files.append((d/"legacy-original"/p,h,z))
            else: files.append((d/folder/p,h,z))
    check(sum(v[2] for v in files)<50_000_000,"pilot too large")
    R.restore(files)
    s=load(d/"source/summary.json")
    check(s["schema"]==f"eppa-order{n}-sharded-v1" and s["order"]==n and s["complete"] is True,"incomplete source")
    for k in ("source_graphs","source_pairs","source_archive_sha256","archive_md5"):check(s[k]==q[k],"source certificate mismatch")
    check(s["source_certificate"]["archive_sha256"]==q["source_archive_sha256"] and s["complete_graphs"]==q["source_graphs"] and s["complete_pairs"]==q["source_pairs"],"source coverage mismatch")
    check(all(x["complete"] and x["complete_pairs"]==x["source_pairs"] for x in s["strata"]),"incomplete strata")
    # Keep unmatched older shards as exact packed bytes, never synthesize an index.
    # Include the pilot legacy metadata in an independent byte-exact ZIP round trip.
    import zipfile
    legacy_manifest=[]
    with zipfile.ZipFile(d/"legacy.zip","w",compression=zipfile.ZIP_STORED) as z:
        for p in q["legacy_shards"]:
            b=(d/"legacy-original"/p).read_bytes()
            rawb=gzip.decompress(b)
            check(rawb.endswith(b"\n"),"legacy JSONL")
            rows=[json.loads(l) for l in rawb.splitlines()]
            check(len(rows)%2==0 and rows and all(r["order"]==n and r["status"]=="complete" for r in rows),"legacy records")
            by={r["host_graph6"]:r for r in rows}
            check(len(by)==len(rows),"duplicate labels")
            for r in rows:
                c=by.get(r["complement_graph6"])
                check(c and c["complement_graph6"]==r["host_graph6"] and r["computed_from"]==c["computed_from"] and r["edges"]+c["edges"]==n*(n-1)//2,"legacy complementary labels")
            z.writestr(p,b)
            legacy_manifest.append(dict(path=p,sha256=sha(b),raw_sha256=sha(rawb),git_oid=oid(b),pairs=len(rows)//2))
            m=p.split("/")[0]+"/summary.json"
            if m not in z.namelist():z.writestr(m,(d/"source"/m).read_bytes())
        if q["legacy_shards"]:z.writestr("summary.json",(d/"source/summary.json").read_bytes())
    with zipfile.ZipFile(d/"legacy.zip") as z:
        for p in z.namelist():
            b=z.read(p);h,size=q["source_selected"][p]
            check(oid(b)==h and len(b)==size,"legacy packed/metadata restore mismatch")
        for v in legacy_manifest:
            b=z.read(v["path"]);check(sha(gzip.decompress(b))==v["raw_sha256"],"legacy raw mismatch")
    dump(d/"legacy-report.json",legacy_manifest)
    # The pair archive builder must see exactly the indexed sample metadata.
    for p in list((d/"source").glob("degree*/summary.json")):
        if p.parent.name not in {x.split("/")[0] for x in q["selected_shards"]}:
            p.unlink();p.parent.rmdir()
    dump(d/"request.json",q)
def pilot(q):
    n=q["order"];d=out/f"order{n}";d.mkdir()
    prepare(q,d)
    frozen="/tmp/eppa4042-frozen/eppa-tester/graph-index"
    native=str(Path("eppa-tester/graph-index").resolve());action=str(Path("eppa-tester/action-index").resolve())
    node=["node","--max-old-space-size=6144"]
    run(*node,"scripts/build_pair_archive.mjs","build",str(d/"source"),str(d/"pair"),native,q["source"],"sample")
    run(*node,"scripts/build_pair_archive.mjs","restore",str(d/"pair"),str(d/"pair-restored"))
    for rel in q["selected_shards"]:
        check(gzip.decompress((d/"source"/rel).read_bytes())==gzip.decompress((d/"pair-restored"/rel).read_bytes()),"pair archive mismatch")
    run(*node,"scripts/build_orbital_archive.mjs",str(d/"pair"),str(d/"orbital"),action,"sample")
    run(*node,"scripts/audit-orbital-migration.mjs",str(d/"pair"),str(d/"orbital"),action,str(d/"orbital-audit.json"),"/tmp/graph-set-index")
    run(*node,"scripts/order4042-recovery-codec.mjs","build",str(d/"orbital"),str(d/"source"),str(d/"index"),str(d/"recovery"),frozen,action,str(d/"request.json"))
    run(*node,"scripts/order4042-recovery-codec.mjs","restore",str(d/"orbital"),str(d/"recovery"),str(d/"restored"),frozen)
    m=load(d/"recovery/manifest.json");a=load(d/"orbital-audit.json")
    check(m["source"]==q["source"] and m["index"]==q["index"] and m["scope"]=="sample","wrong archive binding")
    check(a["verifiedBothOrientations"] and a["allFiveIndexBytesEqual"] and a["allSourceOrdinalsUnique"],"failed semantic audit")
    for rel in q["selected_shards"]:
        for k,folder in [("source","results"),("index","index")]:
            b=(d/"restored"/folder/rel).read_bytes();old=(d/k/rel).read_bytes()
            check(b==old and gzip.decompress(b)==gzip.decompress(old) and oid(b)==q[k+"_selected"][rel][0],"byte exact restore mismatch")
    for rel in m["metadata"]:
        folder,p=rel.split("/",1);k="source" if folder=="results" else "index"
        check((d/"restored"/rel).read_bytes()==(d/k/p).read_bytes(),"metadata mismatch")
    packed=sum(p.stat().st_size for folder in ("orbital","recovery") for p in (d/folder).rglob("*") if p.is_file())
    orig=sum(q[k+"_selected"][p][1] for k in ("source","index") for p in q["selected_shards"])
    report=dict(order=n,source=q["source"],index=q["index"],scope="pilot-only",pairs=m["pairs"],indexed_shards=len(m["specs"]),original_packed_bytes=orig,recovery_bytes=packed,exact_raw=True,exact_packed=True,exact_metadata=True,published=False,retirement_authorized=False)
    dump(d/"report.json",report);print("ORDER4042_PILOT",json.dumps(report),flush=True)
preflight()
failed=[]
for q in q0["orders"]:
    try:pilot(q)
    except Exception as e:
        print("PILOT_FAILED",q["order"],repr(e),flush=True)
        dump(out/f"order{q['order']}/failure.json",dict(order=q["order"],error=repr(e),retirement_authorized=False));failed.append(q["order"])
check(not failed,f"failed pilots: {failed}")
