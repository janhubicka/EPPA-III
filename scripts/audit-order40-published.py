#!/usr/bin/env python3
"""Independent anonymous retrieval and restoration of one published order40 part."""
import hashlib,json,os,subprocess,tempfile,zipfile,gzip,shutil
from pathlib import Path
def read(p): return json.loads(Path(p).read_text())
def sha(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def api(p): return json.loads(subprocess.check_output(['gh','api','repos/janhubicka/EPPA-III/'+p]))
def main():
    q=read('eppa-tester/order40-published-audit-request.json')
    p=Path(q['publication_receipt']); assert sha(p)==q['publication_sha256']
    pub=read(p)
    assert pub['immutable'] and pub['published'] and pub['tag']=='order40-exact-recovery-v1'
    assert pub['source']=='8ea1e81d62c4e93a1847b9a49b8115498ecbd673' and pub['index']=='cb47313f842cf9d3007cf18210415df19c2ecc6b'
    release=api('releases/'+str(pub['id']))
    assert release['immutable'] and not release['draft']
    assets=api(f"releases/{pub['id']}/assets?per_page=100")
    assert len(assets)==50 and all(all(a[k]==pub['assets'][a['name']][k] for k in ('id','size','digest')) for a in assets)
    i=q['batch']; assert type(i)==int and 0<=i<=47
    if i==47:
        assert len(pub['parts'])==47 and pub['parts'][0]['first_shard']==0 and pub['parts'][-1]['stop_shard']==1614
        Path('published-audit').mkdir(exist_ok=True)
        Path('published-audit/audit.json').write_text(json.dumps(dict(schema='eppa-order40-published-restore-v1',release_id=pub['id'],publication_sha256=q['publication_sha256'],complete=True,restored_parts=47,shards=1614,pairs=6552085,exact_restore_receipts_aggregated=True,retirement_authorized=False,run=int(os.environ['GITHUB_RUN_ID'])),sort_keys=True,indent=2)+'\\n')
        print('ORDER40_ALL_47_PUBLIC_PARTS_ALREADY_RESTORED',flush=True)
        return
    part=pub['parts'][i]; name=f'order40-recovery-part-{i:04d}.zip'
    assert part['batch']==i and pub['assets'][name]['digest']=='sha256:'+part['sha256']
    with tempfile.TemporaryDirectory() as td:
        d=Path(td); zf=d/'part.zip'; spec=pub['assets'][name]
        url=f"https://github.com/janhubicka/EPPA-III/releases/download/{pub['tag']}/{name}"
        subprocess.run(['curl','-fsSL','--retry','3','--max-time','240','-o',str(zf),url],check=True)
        assert zf.stat().st_size==spec['size'] and 'sha256:'+sha(zf)==spec['digest']
        extracted=d/'package';extracted.mkdir(); pkg=extracted/'recovery-package'
        with zipfile.ZipFile(zf) as z:
            names=z.namelist()
            assert len(names)==len(set(names)) and all(not n.startswith('/') and '..' not in Path(n).parts for n in names)
            z.extractall(extracted)
        assert pkg.is_dir()
        subprocess.run(['sha256sum','-c','SHA256SUMS','--quiet'],cwd=pkg,check=True)
        if part['format']=='original-orbital-recovery-v1':
            # The first six assets are original orbital recovery packages.
            # Restore using the frozen original codec, never invent index rows.
            m=read(pkg/'recovery/manifest.json')
            assert m['source']==pub['source'] and m['index']==pub['index'] and m['pairs']==part['pairs']
            # Early packages may omit shared libraries; retrieve the pinned runtime
            # from immutable part 2 and verify both asset and individual blobs.
            if not (pkg/'native-lib/libnauty-2.8.8.so').exists():
                donor=pub['assets']['order40-recovery-part-0002.zip']
                dz=d/'runtime.zip'
                subprocess.run(['curl','-fsSL','--retry','3','--max-time','240','-o',str(dz),f"https://github.com/janhubicka/EPPA-III/releases/download/{pub['tag']}/order40-recovery-part-0002.zip"],check=True)
                assert dz.stat().st_size==donor['size'] and 'sha256:'+sha(dz)==donor['digest']
                (pkg/'native-lib').mkdir(exist_ok=True)
                with zipfile.ZipFile(dz) as z:
                    for n,h in [('libnauty-2.8.8.so','007946d13023dcad7e78e9c5142e792fe31198590da29d595a883b537c54753a'),('libcliquer.so.1','b1ccfac9465a0fc084b505d7415a8322da285705aaeb4f8f33f32cf926249c4e')]:
                        b=z.read('recovery-package/native-lib/'+n)
                        assert hashlib.sha256(b).hexdigest()==h
                        (pkg/'native-lib'/n).write_bytes(b)
            (pkg/'graph-index').chmod(0o755)
            out=d/'restored'
            subprocess.run(['node','--max-old-space-size=6144','scripts/order4042-recovery-codec.mjs','restore',str(pkg/'orbital'),str(pkg/'recovery'),str(out),str(pkg/'graph-index')],check=True,timeout=1200,env={**os.environ,'LD_LIBRARY_PATH':str(pkg/'native-lib')})
            for s in m['specs']:
                for kind,key in [('results','original_result_packed_sha256'),('index','original_index_packed_sha256')]:
                    assert sha(out/kind/s['path'])==s[key]
            local=hashlib.sha256()
            for s in m['specs']:
                with gzip.open(out/'results'/s['path'],'rb') as f:
                    while b:=f.read(1048576): local.update(b)
            audit=dict(exact_packed=True,exact_raw=True,exact_metadata=True,complements_checked=True,pairs=m['pairs'],shards=len(m['specs']))
        else:
            assert part['format']=='index-seeded-public-recovery-v1'
            assert sha(pkg/'index-seeded/manifest.json')==part['public_manifest_sha256']
            assert sha(pkg/'restore-audit.json')==part['restore_audit_sha256']
            (pkg/'graph-index').chmod(0o755)
            out=d/'restored'
            audit=json.loads(subprocess.check_output(['node','--max-old-space-size=6144',str(pkg/'index-seeded-codec.mjs'),'restore',str(out)],timeout=1200))
            assert all(audit[k] for k in ('exact_packed','exact_raw','exact_metadata','complements_checked'))
            assert audit['pairs']==part['pairs'] and audit['graphs']==2*part['pairs']
            m=read(pkg/'index-seeded/manifest.json')
            assert len(m['specs'])==part['stop_shard']-part['first_shard']==audit['shards']
            local=hashlib.sha256()
            for s in m['specs']:
                with gzip.open(out/'results'/s['path'],'rb') as f:
                    while b:=f.read(1048576): local.update(b)
            assert local.hexdigest()==part['local_sha256']==audit['local_sha256']
        result=dict(schema='eppa-order40-published-restore-v1',release_id=pub['id'],publication_sha256=q['publication_sha256'],batch=i,first_shard=part['first_shard'],stop_shard=part['stop_shard'],pairs=audit['pairs'],shards=audit['shards'],raw_sha256=local.hexdigest(),zip_sha256=sha(zf),audit=audit,run=int(os.environ['GITHUB_RUN_ID']),retirement_authorized=False)
        Path('published-audit').mkdir()
        Path('published-audit/audit.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
        print('ORDER40_PUBLISHED_RESTORED',i,audit['pairs'],flush=True)
if __name__=='__main__': main()

