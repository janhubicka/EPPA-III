#!/usr/bin/env python3
"""Independently retrieve immutable release assets and restore a bounded,
contiguous set. Recheck exact Git object identities, SHA256s and prefix hash.
No repository writes or publication actions."""
import gzip, hashlib, json, os, subprocess, sys, tempfile, zipfile
from pathlib import Path
from importlib import import_module
audit=import_module("audit-order44-retrieved-batch")
R=import_module("restore-order44-batch")
repo=os.environ["GITHUB_REPOSITORY"]
tag="order44-exact-recovery-v1"
def read(p): return json.loads(p.read_text())
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def write(p,d): p.write_text(json.dumps(d,sort_keys=True,indent=2)+"\n")
def api(p): return json.loads(subprocess.check_output(["gh","api",f"repos/{repo}/{p}"]))
def download(url,p,spec):
    assert url.startswith(f"https://github.com/{repo}/releases/download/{tag}/")
    # Deliberately anonymous public retrieval. curl sends no auth header.
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","3","--max-time","240","--output",str(p),url],check=True)
    assert p.stat().st_size==spec["size"] and "sha256:"+sha(p)==spec["digest"],p

def main():
    q=read(Path(sys.argv[1]));pub=read(Path(q["publication_receipt"]))
    assert pub["schema"]=="eppa-order44-release-v1" and pub["immutable"] and pub["tag"]==tag
    assert pub["retirement_authorized"] is False
    assert q["publication_receipt_sha256"]==sha(Path(q["publication_receipt"]))
    first=q["first_batch"]; stop=q["stop_batch"]
    assert type(first)==type(stop)==int and 0<=first<stop<=28 and stop-first<=4
    release=api("releases/tags/"+tag)
    assert release["id"]==pub["id"] and release["immutable"] and not release["draft"]
    a=api(f"releases/{release['id']}/assets?per_page=100")
    assert len(a)==len(pub["assets"])
    for x in a:
        assert all(x[k]==pub["assets"][x["name"]][k] for k in ("id","size","digest","browser_download_url"))
    out=Path("published-audit");out.mkdir()
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        for name in ("order44-recovery-manifest.json","original-git-inventory.tsv","SHA256SUMS"):
            x=pub["assets"][name];download(x["browser_download_url"],d/name,x)
        mp=d/"order44-recovery-manifest.json";ip=d/"original-git-inventory.tsv"
        assert sha(mp)==pub["manifest_sha256"] and sha(ip)==pub["inventory_sha256"]
        m=read(mp);assert m["inventory_sha256"]==sha(ip) and m["pairs"]==19567320 and len(m["parts"])==28
        # The pre-retirement audit compared this exact published inventory
        # against both full Git trees. Later restorations must remain possible
        # without the retired raw refs; use the immutable, digest-pinned inventory.
        assert m['source_commit']=='bc6f7adde76c8badd649dce6d245014f1f66f6ae'
        assert m['index_commit']=='222d0c06ddd63cd6739de99887a7811b4b752815'
        s={}; i={}
        for line in ip.read_text().splitlines():
            kind,path,oid,n=line.split('\t')
            assert kind in ('source','index')
            dst=s if kind=='source' else i
            assert path not in dst and len(oid)==40 and all(c in '0123456789abcdef' for c in oid)
            assert int(n)>=0
            dst[path]=(oid,int(n))
        assert len(s)==4814 and len(i)==4813
        assert sum(p.endswith('.jsonl.gz') for p in s)==sum(p.endswith('.jsonl.gz') for p in i)==4791
        total_pairs=sum(r["pairs"] for r in m["parts"][:first])
        total_shards=sum(r["shards"] for r in m["parts"][:first])
        prev="-";prefix_bytes=0
        if first:
            p=Path(q["previous_audit"]);pr=read(p)
            assert sha(p)==q["previous_audit_sha256"] and pr["stop_batch"]==first
            assert pr["release_id"]==pub["id"] and pr["manifest_sha256"]==sha(mp)
            assert pr["pairs"]==total_pairs and pr["shards"]==total_shards
            prev=str(Path(q["previous_state"]));assert sha(Path(prev))==pr["state_sha256"]
            prefix_bytes=pr["prefix_bytes"]
        skipped=first;details=[]
        subprocess.run(["cc","-O2","-Wno-deprecated-declarations","scripts/sha256-resumable.c","-lcrypto","-o",str(d/"sha256-resumable")],check=True)
        for b in range(first,stop):
            r=m["parts"][b]
            assert r["batch"]==b and r["first_shard"]==total_shards
            name=f"order44-recovery-part-{b:04d}.zip";spec=pub["assets"][name]
            assert spec["digest"]=="sha256:"+r["zip_sha256"] and spec["size"]==r["zip_bytes"]
            part=d/name;download(spec["browser_download_url"],part,spec)
            package=d/"package";package.mkdir()
            with zipfile.ZipFile(part) as z:
                names=z.namelist();assert len(set(names))==len(names)
                assert all(not n.startswith("/") and ".." not in Path(n).parts for n in names)
                z.extractall(package)
            assert sha(package/"SHA256SUMS")==r["internal_sums_sha256"]
            subprocess.run(["sha256sum","-c","SHA256SUMS","--quiet"],cwd=package,check=True)
            assert sha(package/"recovery44/manifest.json")==r["recovery_manifest_sha256"]
            assert sha(package/"orbital44/manifest.json")==r["orbital_manifest_sha256"]
            source_archive=subprocess.check_output(["git","archive",m["frozen_solver"],"eppa-tester"])
            assert gzip.decompress((package/"frozen-source.tar.gz").read_bytes())==source_archive
            restored=d/"restored"
            subprocess.run(["node","--max-old-space-size=6144","scripts/order44-recovery-codec.mjs","restore-rebuilt",str(package/"orbital44"),str(package/"recovery44"),str(restored),sys.argv[2],str(package/"graph-index")],check=True,timeout=1200)
            audit.verify(r,package,restored,s,i)
            recovery=read(package/"recovery44/manifest.json")
            state=out/f"state-{b:04d}.txt"
            p=subprocess.Popen([str(d/"sha256-resumable"),prev,str(state)],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
            local=hashlib.sha256();size=0
            for x in recovery["specs"]:
                # Decompress the independently restored exact Git blobs in the
                # same lexicographic shard order used by build_pair_archive.
                fsha=hashlib.sha256();n=0
                with gzip.open(restored/"results"/x["path"],"rb") as f:
                    while chunk:=f.read(1024*1024):
                        fsha.update(chunk);local.update(chunk);p.stdin.write(chunk);n+=len(chunk)
                assert fsha.hexdigest()==x["raw_sha256"] and n==x["raw_bytes"]
                size+=n
            p.stdin.close();got=p.stdout.read().decode().split();assert p.wait()==0
            prefix_bytes+=size;assert int(got[1])==prefix_bytes
            assert local.hexdigest()==read(package/"orbital44/manifest.json")["source_sha256"]
            assert local.hexdigest()==read(package/"audit44.json")["source"]
            total_pairs+=r["pairs"];total_shards+=r["shards"]
            details.append({"batch":b,"pairs":r["pairs"],"shards":r["shards"],"zip_sha256":sha(part),"source_raw_sha256":local.hexdigest(),"prefix_sha256":got[0],"prefix_bytes":prefix_bytes,"state_sha256":sha(state)})
            prev=str(state)
            import shutil
            shutil.rmtree(package);shutil.rmtree(restored);part.unlink()
            print("ORDER44_PUBLISHED_RESTORE",b,total_pairs,total_shards,got[0],flush=True)
        if stop==28: assert total_pairs==19567320 and total_shards==4791
        write(out/"audit.json",dict(schema="eppa-order44-published-independent-restore-v1",release_id=pub["id"],manifest_sha256=sha(mp),first_batch=first,stop_batch=stop,pairs=total_pairs,shards=total_shards,prefix_bytes=prefix_bytes,prefix_sha256=got[0],state_sha256=sha(Path(prev)),parts=details,complete=stop==28,retirement_authorized=False))
if __name__=="__main__": main()
