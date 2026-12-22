#!/usr/bin/env python3
"""Stage only the audited semantic inputs from the immutable exact release."""
import hashlib,json,os,subprocess,zipfile,stat
from pathlib import Path
REPO='janhubicka/EPPA-III'
SOURCE='88f43f90d5e1732a1805324aa2bfd94fc4c94685'
INDEX='5b3bb5a9a5123fe30e302f7b492c4d39587c76cf'
PREFIX='fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582'
PAIR=17166900
SHARDS=4206
def read(p):return json.loads(Path(p).read_bytes())
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def api(p):return json.loads(subprocess.check_output(['gh','api',f'repos/{REPO}/{p}']))
def main():
    assert os.environ['GITHUB_REPOSITORY']==REPO
    q=read('eppa-tester/order46-site-release-request.json')
    pub=read(q['publication_receipt'])
    assert sha(q['publication_receipt'])==q['publication_receipt_sha256']
    assert pub['schema']=='eppa-order46-release-v1' and pub['immutable'] and not pub['retirement_authorized']
    assert pub['id']==492207374 and pub['tag']=='order46-exact-recovery-v1'
    r=api('releases/'+str(pub['id']))
    assert r['immutable'] and not r['draft'] and r['tag_name']==pub['tag']
    assets=api('releases/'+str(pub['id'])+'/assets?per_page=100')
    assert set(a['name'] for a in assets)==set(pub['assets'])
    for a in assets:
        assert all(a[k]==pub['assets'][a['name']][k] for k in ('id','size','digest','browser_download_url'))
    assert subprocess.check_output(['git','ls-remote','origin','refs/heads/gh-pages'],text=True).split()[0]==q['pages']
    for status in ('queued','in_progress','waiting','requested','pending'):
        a=api('actions/runs?status='+status+'&per_page=100');assert a['total_count']<=100
        for run in a['workflow_runs']:
            if run['id']==int(os.environ['GITHUB_RUN_ID']):continue
            name=run['name'].lower()
            assert not any(x in name for x in ('publish','pages','order 46','order46','order-46','order 40','order 42')),run
    assert len(q['restoration_receipts'])==8
    end=pairs=shards=0
    base=Path('eppa-tester/order46-recovery-receipts')
    assert sha(base/'part-0031.json')==q['final_drive_receipt_sha256']
    assert sha(q['drive_recheck'])==q['drive_recheck_sha256']
    drive=read(q['drive_recheck'])
    assert drive['all_sha256_size_parent_match'] and drive['independent_post_transfer_restore_receipts']==32 and drive['release_id']==pub['id']
    actual={x['id']:x for x in drive['files']}
    assert len(actual)==len(drive['files'])==151
    expected={}
    for rr in q['restoration_receipts']:
        assert sha(rr['path'])==rr['sha256']
        a=read(rr['path'])
        assert a['schema']=='eppa-order46-published-independent-restore-v1'
        assert a['release_id']==pub['id'] and a['manifest_sha256']==pub['manifest_sha256'] and a['first_batch']==end
        run=api('actions/runs/'+str(rr['run']))
        assert run['name']=='Independently restore immutable order 46 archive' and run['status']=='completed' and run['conclusion']=='success'
        for part in a['parts']:
            assert part['batch']==end
            p=read(base/f'part-{end:04d}.json')
            assert p['batch']==end and p['source']==SOURCE and p['index']==INDEX and p['first_shard']==shards
            assert p['independent_post_transfer_restore']=='passed' and p['zip_sha256']==p['drive_retrieval_sha256']==part['zip_sha256']
            assert pub['assets'][p['zip_name']]['digest']=='sha256:'+part['zip_sha256']
            assert all(part[k] for k in ('exact_packed','exact_raw','exact_metadata','complements_checked','unique_graph_labels','unique_canonical_labels'))
            assert part['prefix_sha256']==p['prefix_sha256'] and part['state_sha256']==p['state_sha256']
            state=Path(rr['path']).parent/f'state-{end:04d}.txt'
            assert sha(state)==part['state_sha256'] and state.read_bytes()==Path(p['state_path']).read_bytes()
            pairs+=part['pairs'];shards+=part['shards'];end+=1
            assert (pairs,shards)==(p['prefix_pairs'],p['prefix_shards'])
            entries=p.get('drive_segments') or [dict(id=p['drive_file'],sha256=p['zip_sha256'],size=p['zip_bytes'],name=p['zip_name'],retrieved=True)]
            assert sum(x['size'] for x in entries)==p['zip_bytes']
            for x in entries+[p['drive_report']]:
                assert x['retrieved'] and x['id'] not in expected
                expected[x['id']]=x
        assert (end,pairs,shards)==(a['stop_batch'],a['pairs'],a['shards'])
    assert actual==expected and drive['bytes']==sum(x['size'] for x in expected.values())
    assert end==32 and a['complete'] and pairs==PAIR and shards==SHARDS and a['graphs']==2*PAIR
    assert a['prefix_sha256']==PREFIX and a['prefix_bytes']==83279776977
    out=Path('release-input');out.mkdir()
    def fetch(p,s):
        url=s['browser_download_url']
        assert url.startswith(f'https://github.com/{REPO}/releases/download/{pub["tag"]}/')
        subprocess.run(['curl','-fsSL','--retry','3','--max-time','240','-o',str(p),url],check=True)
        assert p.stat().st_size==s['size'] and 'sha256:'+sha(p)==s['digest']
    mp=Path('released-manifest.json');fetch(mp,pub['assets']['order46-recovery-manifest.json'])
    assert sha(mp)==pub['manifest_sha256']
    m=read(mp)
    assert m['source_commit']==SOURCE and m['index_commit']==INDEX and m['pairs']==PAIR and m['shards']==SHARDS
    assert m['source_stream_sha256']==PREFIX and m['source_stream_bytes']==83279776977 and m['graphs']==2*PAIR
    assert len(m['parts'])==32
    for b,r in enumerate(m['parts']):
        assert r['batch']==b
        zfile=Path(f'release-part-{b:04d}.zip')
        fetch(zfile,pub['assets'][f'order46-recovery-part-{b:04d}.zip'])
        assert sha(zfile)==r['zip_sha256']
        dest=out/f'part{b:04d}';dest.mkdir()
        with zipfile.ZipFile(zfile) as z:
            names=z.namelist();assert len(set(names))==len(names)
            for info in z.infolist():
                n=info.filename
                assert not n.startswith('/') and '..' not in Path(n).parts and not stat.S_ISLNK(info.external_attr>>16)
                if n.startswith('orbital46/') or n in ('audit46.json','order46-recovery-batch-request.json','recovery46/manifest.json'):
                    z.extract(info,dest)
        assert sha(dest/'orbital46/manifest.json')==r['orbital_manifest_sha256']
        assert sha(dest/'recovery46/manifest.json')==r['recovery_manifest_sha256']
        zfile.unlink()
    print('ORDER46_COMPLETE_RELEASE_INPUT_VERIFIED',len(m['parts']))
if __name__=='__main__':main()
