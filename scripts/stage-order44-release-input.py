#!/usr/bin/env python3
"""Retrieve exact published release bytes and check full audit provenance."""
import hashlib,json,os,subprocess,zipfile
from pathlib import Path
repo=os.environ['GITHUB_REPOSITORY']
assert repo=='janhubicka/EPPA-III'
def read(p):return json.loads(Path(p).read_text())
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def api(p):return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
q=read('eppa-tester/order44-site-release-request.json');pub=read(q['publication_receipt'])
assert sha(q['publication_receipt'])==q['publication_receipt_sha256']
assert pub['schema']=='eppa-order44-release-v1' and pub['immutable'] and not pub['retirement_authorized']
assert api('releases/'+str(pub['id']))['immutable'] is True
assert subprocess.check_output(['git','ls-remote','origin','refs/heads/gh-pages'],text=True).split()[0]==q['pages']
for status in ('queued','in_progress','waiting','requested','pending'):
    a=api('actions/runs?status='+status+'&per_page=100')
    assert a['total_count']<=100
    for run in a['workflow_runs']:
        if run['id']==int(os.environ['GITHUB_RUN_ID']):continue
        name=run['name'].lower()
        assert not any(x in name for x in ('publish','pages','order 44','order44','order-44')),run
end=0
for r in q['restoration_receipts']:
    assert sha(r['path'])==r['sha256']
    a=read(r['path'])
    assert a['release_id']==pub['id'] and a['manifest_sha256']==pub['manifest_sha256'] and a['first_batch']==end
    run=api('actions/runs/'+str(r['run']))
    assert run['name']=='Independently restore published order 44 recovery archive' and run['status']=='completed' and run['conclusion']=='success'
    end=a['stop_batch']
assert end==28 and a['complete'] and a['pairs']==19567320 and a['shards']==4791
out=Path('release-input');out.mkdir()
def fetch(p,s):
    url=s['browser_download_url']
    assert url.startswith(f'https://github.com/{repo}/releases/download/{pub["tag"]}/')
    subprocess.run(['curl','-fsSL','--retry','3','--max-time','240','-o',str(p),url],check=True)
    assert p.stat().st_size==s['size'] and 'sha256:'+sha(p)==s['digest']
mp=Path('released-manifest.json');fetch(mp,pub['assets']['order44-recovery-manifest.json'])
assert sha(mp)==pub['manifest_sha256']
m=read(mp)
assert m['source_commit']=='bc6f7adde76c8badd649dce6d245014f1f66f6ae' and m['pairs']==19567320
assert len(m['parts'])==28
for b,r in enumerate(m['parts']):
    assert r['batch']==b
    zfile=Path(f'release-part-{b:04d}.zip')
    fetch(zfile,pub['assets'][f'order44-recovery-part-{b:04d}.zip'])
    assert sha(zfile)==r['zip_sha256']
    dest=out/f'part{b:04d}';dest.mkdir()
    with zipfile.ZipFile(zfile) as z:
        names=z.namelist()
        assert len(set(names))==len(names)
        for n in names:
            assert not n.startswith('/') and '..' not in Path(n).parts
            if n.startswith('orbital44/') or n in ('audit44.json','order44-recovery-batch-request.json','recovery44/manifest.json'):
                z.extract(n,dest)
    assert sha(dest/'orbital44/manifest.json')==r['orbital_manifest_sha256']
    assert sha(dest/'recovery44/manifest.json')==r['recovery_manifest_sha256']
    zfile.unlink()
print('ORDER44_COMPLETE_RELEASE_INPUT_VERIFIED',len(m['parts']))
