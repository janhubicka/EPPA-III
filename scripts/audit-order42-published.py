#!/usr/bin/env python3
"""Independently restore one immutable order 42 release asset."""
import hashlib,json,os,subprocess,tempfile,zipfile,gzip
from pathlib import Path
def read(p): return json.loads(Path(p).read_text())
def sha(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def api(p): return json.loads(subprocess.check_output(['gh','api','repos/janhubicka/EPPA-III/'+p]))
def main():
    q=read('eppa-tester/order42-published-audit-request.json')
    p=Path(q['publication_receipt']); assert sha(p)==q['publication_sha256']
    pub=read(p)
    assert pub['immutable'] and pub['published'] and pub['tag']=='order42-exact-recovery-v1'
    assert pub['source']=='e244744a5d35af40e29580c8bbe7d93af9291cda' and pub['index']=='78ac25133a83e2bf063c98ceaa092e742fcb7936'
    release=api('releases/'+str(pub['id']))
    assert release['immutable'] and not release['draft']
    assets=api(f"releases/{pub['id']}/assets?per_page=100")
    assert len(assets)==30 and all(all(a[k]==pub['assets'][a['name']][k] for k in ('id','size','digest')) for a in assets)
    i=q['batch']; assert type(i)==int and 0<=i<=30
    if i==30:
        end=0
        for n,x in enumerate(pub['parts']):
            assert x['batch']==n and x['first_shard']==end
            end=x['stop_shard']
        assert end==1250 and sum(x['pairs'] for x in pub['parts'])==4731113
        out=dict(schema='eppa-order42-published-restore-v1',release_id=pub['id'],publication_sha256=q['publication_sha256'],batch=i,complete=True,restored_parts=30,shards=1250,pairs=4731113,exact_restore_receipts_aggregated=True,retirement_authorized=False,run=int(os.environ['GITHUB_RUN_ID']))
    else:
        part=pub['parts'][i]; name=f'order42-recovery-part-{i:04d}.zip'
        spec=pub['assets'][name]
        assert part['batch']==i and spec['digest']=='sha256:'+part['sha256']
        with tempfile.TemporaryDirectory() as td:
            d=Path(td); zf=d/'part.zip'
            subprocess.run(['curl','-fsSL','--retry','3','--max-time','240','-o',str(zf),f"https://github.com/janhubicka/EPPA-III/releases/download/{pub['tag']}/{name}"],check=True)
            assert zf.stat().st_size==spec['size'] and 'sha256:'+sha(zf)==spec['digest']
            with zipfile.ZipFile(zf) as z:
                names=z.namelist()
                assert len(names)==len(set(names)) and all(not n.startswith('/') and '..' not in Path(n).parts for n in names)
                z.extractall(d)
            pkg=d/'recovery-package'
            subprocess.run(['sha256sum','-c','SHA256SUMS','--quiet'],cwd=pkg,check=True)
            env={**os.environ,'LD_LIBRARY_PATH':str(pkg/'native-lib')}
            (pkg/'graph-index').chmod(0o755)
            if i==0:
                audit=json.loads(subprocess.check_output(['node','--max-old-space-size=6144',str(pkg/'verify-legacy.mjs')],env=env,timeout=1200))
                assert audit==read(pkg/'legacy-report.json') and audit['index_rows_created']==0 and audit['exact_witness_transport']
                local=audit['prefix_sha256']
            else:
                restored=d/'restored'
                audit=json.loads(subprocess.check_output(['node','--max-old-space-size=6144',str(pkg/'index-seeded-codec.mjs'),'restore',str(restored)],env=env,timeout=1200))
                assert all(audit[k] for k in ('exact_packed','exact_raw','exact_metadata','complements_checked'))
                local=audit['local_sha256']
            assert audit['pairs']==part['pairs'] and local==part['local_sha256']
            out=dict(schema='eppa-order42-published-restore-v1',release_id=pub['id'],publication_sha256=q['publication_sha256'],batch=i,first_shard=part['first_shard'],stop_shard=part['stop_shard'],pairs=part['pairs'],raw_sha256=local,zip_sha256=sha(zf),audit=audit,run=int(os.environ['GITHUB_RUN_ID']),retirement_authorized=False)
    Path('published-audit').mkdir(exist_ok=True)
    Path('published-audit/audit.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('ORDER42_PUBLISHED_RESTORE_CHECKED',i,flush=True)
if __name__=='__main__': main()
