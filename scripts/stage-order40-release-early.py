#!/usr/bin/env python3
"""Stage six existing, independently restored order40 packages as exact draft assets.
No raw/index/Pages writes, no publication or retirement. Reuse artifacts without re-encoding.
"""
import base64, hashlib, importlib, json, os, re, subprocess, tempfile, zipfile
from pathlib import Path
from urllib.parse import quote

REPO = 'janhubicka/EPPA-III'
SOURCE = '8ea1e81d62c4e93a1847b9a49b8115498ecbd673'
INDEX = 'cb47313f842cf9d3007cf18210415df19c2ecc6b'
TAG = 'order40-exact-recovery-v1'
NAME = 'EPPA-III order 40: exact census recovery archive'
BASE = Path('eppa-tester/order4042-recovery-audits')
R = importlib.import_module('restore-order44-pilot')

def run(*a, **kw): return subprocess.check_output(a, **kw)
def api(p): return R.api(REPO, p)
def sha(b): return hashlib.sha256(b).hexdigest()
def oid(b): return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def digest(p): return sha(p.read_bytes())
def load(p): return json.loads(p.read_bytes())
def write(p,x): p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def ref(name):
    got=run('git','ls-remote','--refs','origin',name,text=True).split()
    assert len(got)==2 and got[1]==name
    return got[0]

def inventory_bytes(t):
    return ''.join(f'{p}\t{h}\t{n}\n' for p,(h,n) in sorted(t.items())).encode()

def active_check():
    for status in ('queued','in_progress','waiting','requested','pending'):
        x=api('actions/runs?status='+status+'&per_page=100')
        assert x['total_count']<=100
        assert not [r for r in x['workflow_runs'] if r['id']!=int(os.environ['GITHUB_RUN_ID'])]
        
def assets(r):
    a=api(f"releases/{r['id']}/assets?per_page=100")
    assert len(a)<100 and len({x['name'] for x in a})==len(a)
    return {x['name']:x for x in a}

def restore_inventory(commit,prefix):
    tree=R.tree(REPO,commit)
    assert all(p.startswith(prefix) for p in tree)
    return {p.removeprefix(prefix):v for p,v in tree.items()}

def early_asset(i, spec, src, idx, shards, audit, target):
    stem=BASE/f'order40-batch-{i:04d}'
    get=lambda suffix:Path(str(stem)+'-'+suffix)
    receipt, transfer, prefix=(get(s) for s in ('receipt.json','transfer.json','drive-prefix.json'))
    for p,k in ((receipt,'receipt_sha256'),(transfer,'transfer_sha256'),(prefix,'prefix_receipt_sha256')):
        assert digest(p)==spec[k]
    r,t,p=map(load,(receipt,transfer,prefix))
    assert r['order']==t['order']==p['order']==40 and r['batch']==t['batch']==p['batch']==i
    assert r['source']==p['source']==SOURCE and r['index']==p['index']==INDEX
    assert r['pairs']==p['local_pairs']==spec['pairs'] and r['shards']==spec['stop_shard']-spec['first_shard']
    assert t['artifact_zip_sha256']==t['drive_sha256']==spec['drive_sha256']
    assert t['artifact_zip_bytes']==t['drive_size']==spec['drive_size']
    assert t['drive_retrieval_exact_zip'] and t['drive_retrieval_all_internal_hashes']
    assert all(r[k] for k in ('exact_raw','exact_packed','exact_metadata','complements_checked'))
    rr=api(f"actions/runs/{t['run']}")
    assert rr['conclusion']=='success' and rr['head_sha']==t['head_sha']
    a=api(f"actions/artifacts/{t['artifact_id']}")
    assert a['workflow_run']['id']==t['run'] and a['workflow_run']['head_sha']==t['head_sha']
    assert a['name']==t['artifact_name'] and not a['expired']
    assert a['digest']=='sha256:'+spec['drive_sha256'] and a['size_in_bytes']==spec['drive_size']
    with target.open('xb') as f:
        subprocess.run(['gh','api',f"repos/{REPO}/actions/artifacts/{a['id']}/zip"],stdout=f,check=True,timeout=180)
    assert target.stat().st_size==spec['drive_size'] and digest(target)==spec['drive_sha256']
    with zipfile.ZipFile(target) as z:
        names=z.namelist()
        assert len(names)==len(set(names))
        assert all(not Path(n).is_absolute() and '..' not in Path(n).parts for n in names)
        assert not any(n.endswith('previous-transfer.json') for n in names)
        root='recovery-package/'
        sums=z.read(root+'SHA256SUMS')
        assert sha(sums)==r['package_manifest_sha256']==t['package_manifest_sha256']
        listed=set()
        for line in sums.decode().splitlines():
            h,n=line.split('  ',1);n=root+n.removeprefix('./')
            assert n not in listed and sha(z.read(n))==h,n
            listed.add(n)
        assert listed=={n for n in names if n.startswith(root) and n!=root+'SHA256SUMS' and not n.endswith('/')}
        assert z.read('batch-receipt.json')==receipt.read_bytes()
        # Early packages contain no private Drive receipt or locator. Check all textual fields.
        for n in names:
            if n.endswith(('.json','.txt','.mjs','.py')):
                b=z.read(n)
                assert not any(s in b for s in (b'drive.google.com',b'"drive_file"',b'"drive_folder"',b'"drive_segments"',b'Authorization: Bearer')),n
        m=json.loads(z.read(root+'recovery/manifest.json'))
        assert m['source']==SOURCE and m['index']==INDEX and m['pairs']==spec['pairs']
        assert m['source_archive_sha256']=='f257f84d3bea7f0d74a0748a33d9e159a57748269d0b575fb77d2c6fc42f1224'
        assert [v['path'] for v in m['specs']]==shards[spec['first_shard']:spec['stop_shard']]
        assert sum(v['pairs'] for v in m['specs'])==p['local_pairs']
        assert sum(v['raw_bytes'] for v in m['specs'])==p['local_bytes']
        degrees={v['path'].split('/')[0] for v in m['specs']}
        assert set(m['metadata'])=={'results/summary.json'}|{f'results/{d}/summary.json' for d in degrees}|{f'index/{d}/manifest.json' for d in degrees}
        for n,v in m['metadata'].items():
            kind,path=n.split('/',1);b=base64.b64decode(v['base64'],validate=True)
            assert (oid(b),len(b))==(src if kind=='results' else idx)[path]
            assert sha(b)==v['sha256']==audit['metadata_sha256'][n]
        assert sha(z.read(root+'graph-index'))=='2f2da34b812d551f3bb54d63377e3031df4766b35f8f0ec384d70624dbf390bb'
        assert sha(z.read(root+'frozen-source.tar.gz'))=='0cf3851958c727286d5cd34fddb38e0fd74dfd8eb6d9fa69b6a0816819dab22f'
        if i>=2:
            for n,h in [('libnauty-2.8.8.so','007946d13023dcad7e78e9c5142e792fe31198590da29d595a883b537c54753a'),('libcliquer.so.1','b1ccfac9465a0fc084b505d7415a8322da285705aaeb4f8f33f32cf926249c4e')]:
                assert sha(z.read(root+'native-lib/'+n))==h
    return dict(batch=i,run=t['run'],head_sha=t['head_sha'],artifact_id=t['artifact_id'],sha256=spec['drive_sha256'],size=spec['drive_size'],first_shard=spec['first_shard'],stop_shard=spec['stop_shard'],pairs=spec['pairs'],format='original-orbital-recovery-v1')

def main():
    q=load(Path('eppa-tester/order40-release-early-request.json'))
    assert os.environ['GITHUB_REPOSITORY']==REPO and q['source']==SOURCE and q['index']==INDEX and q['release_tag']==TAG
    assert q['draft_only'] is True and q['retirement_authorized'] is False
    assert q['first_batch']==0 and q['stop_batch']==6
    assert q['tool_sha256']==digest(Path(__file__))
    active_check()
    assert ref('refs/heads/eppa-order40-data')==SOURCE and ref('refs/heads/eppa-order40-index-data')==INDEX
    assert ref('refs/heads/main')==q['target_commit']
    assert api('releases/tags/order44-exact-recovery-v1')['immutable'] is True
    src=restore_inventory(SOURCE,'order40/');idx=restore_inventory(INDEX,'order40-index/')
    shards=sorted(p for p in src if p.endswith('.jsonl.gz'))
    assert len(src)==1635 and len(idx)==1634 and len(shards)==1614 and shards==sorted(p for p in idx if p.endswith('.jsonl.gz'))
    audit_path=BASE/'order40-complete-drive-audit.json'
    assert digest(audit_path)==q['drive_audit_sha256']
    d=load(audit_path)
    assert d['source']==SOURCE and d['index']==INDEX and d['pairs']==6552085 and d['graphs']==13104170 and d['shards']==1614
    assert d['drive_complete'] and d['all_parts_independent_semantic_restore'] and d['exact_metadata_coverage'] and d['all_original_packed_and_raw_verified']
    assert d['source_stream_sha256']=='b76521c881c0b823526ebc87b6e8c1f04fb286b1426ca43504a652d196ccb318'
    assert len(d['parts'])==47 and d['parts'][-1]['stop_shard']==1614
    si,ii=inventory_bytes(src),inventory_bytes(idx)
    assert sha(si)==d['source_inventory_sha256'] and sha(ii)==d['index_inventory_sha256']
    with tempfile.TemporaryDirectory(prefix='order40-release-early-') as tmp:
        out=Path(tmp);parts=[]
        (out/'source-inventory.tsv').write_bytes(si);(out/'index-inventory.tsv').write_bytes(ii)
        (out/'order40-complete-drive-audit.json').write_bytes(audit_path.read_bytes())
        for i in range(6):
            parts.append(early_asset(i,d['parts'][i],src,idx,shards,d,out/f'order40-recovery-part-{i:04d}.zip'))
        files={p.name:(digest(p),p.stat().st_size) for p in out.iterdir()}
        assert len(files)==9 and sum(z for _,z in files.values())<12_000_000
        # All input preparation and privacy checks precede any release write.
        active_check()
        assert ref('refs/heads/eppa-order40-data')==SOURCE and ref('refs/heads/eppa-order40-index-data')==INDEX
        assert ref('refs/heads/main')==q['target_commit']
        existing=q.get('existing_draft_id')
        if existing is None:
            matches=[]
            for page in range(1,101):
                rows=api(f'releases?per_page=100&page={page}')
                matches.extend(x for x in rows if x['tag_name']==TAG)
                if len(rows)<100: break
            else: raise RuntimeError('Release enumeration bound exceeded')
            assert not matches,'Existing release: inspect its actual asset IDs and pin draft explicitly before retry'
            assert not run('git','ls-remote','--refs','origin',f'refs/tags/{TAG}',text=True).strip()
            existing=json.loads(run('gh','api','--method','POST',f'repos/{REPO}/releases','-f','tag_name='+TAG,'-f','target_commitish='+q['target_commit'],'-f','name='+NAME,'-F','draft=true','-f','body=Exact recovery packages for all 13,104,170 order 40 census records. Draft staging only; independent immutable-release restoration and live catalogue audit are required before retirement.'))['id']
        rel=api(f'releases/{existing}')
        assert rel['draft'] and rel['tag_name']==TAG and rel['target_commitish']==q['target_commit'] and rel['name']==NAME
        assert rel['upload_url']==f'https://uploads.github.com/repos/{REPO}/releases/{existing}/assets{{?name,label}}'
        current=assets(rel);assert set(current)<=set(files)
        for name,(h,n) in sorted(files.items()):
            if name in current:
                a=current[name];assert a['state']=='uploaded' and a['size']==n and a['digest']=='sha256:'+h
                continue
            url=f'https://uploads.github.com/repos/{REPO}/releases/{existing}/assets?name='+quote(name,safe='')
            a=json.loads(run('curl','--fail-with-body','--silent','--show-error','--max-time','180','--request','POST','--header','Authorization: Bearer '+os.environ['GH_TOKEN'],'--header','Content-Type: application/octet-stream','--data-binary','@'+str(out/name),url,timeout=190))
            assert a['name']==name and a['state']=='uploaded' and a['size']==n and a['digest']=='sha256:'+h
        final=assets(rel);assert set(final)==set(files)
        for name,(h,n) in files.items():
            a=final[name];assert a['state']=='uploaded' and a['size']==n and a['digest']=='sha256:'+h
        assert api(f'releases/{existing}')['draft'] is True
        write(Path('order40-draft-early-receipt.json'),dict(schema='eppa-order40-draft-early-v1',id=existing,tag=TAG,target_commit=q['target_commit'],source=SOURCE,index=INDEX,run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA'],drive_audit_sha256=q['drive_audit_sha256'],first_batch=0,stop_batch=6,parts=parts,assets={n:{k:a[k] for k in ('id','size','digest','browser_download_url')} for n,a in final.items()},draft=True,published=False,retirement_authorized=False))
        print('ORDER40_DRAFT_EARLY_READY',existing,len(files),sum(n for _,n in files.values()),flush=True)
if __name__=='__main__':main()
