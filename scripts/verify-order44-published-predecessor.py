#!/usr/bin/env python3
"""Verify the completed order-44 predecessor without relying on raw Git refs."""
import hashlib, json, os, subprocess
from pathlib import Path

REPO = 'janhubicka/EPPA-III'
SOURCE = 'bc6f7adde76c8badd649dce6d245014f1f66f6ae'
INDEX = '222d0c06ddd63cd6739de99887a7811b4b752815'
PREFIX = '61b50b99340446cc031056fbcab195bdf6087c6cecdfcd5b68e16c1f9fb49f8d'
MANIFEST = '8f869950fe7a2837185be4257d05db527aa250205880bff695289d6998604e68'
def api(p):
    return json.loads(subprocess.check_output(['gh','api',f'repos/{REPO}/{p}']))
def read(p):
    return json.loads(Path(p).read_bytes())
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def verify():
    assert os.environ['GITHUB_REPOSITORY']==REPO
    # The summary is the original exact Git blob independently recovered from
    # the archive, also verified against the live original tree before removal.
    summary=Path('eppa-tester/order44-published-audits/original-summary.json')
    assert sha(summary)=='b58a496e3e58fa6b6e3edeb32ab3c8f600a41eecf4976b7c165871b6ede413f8'
    s=read(summary)
    assert s['complete'] and s['complete_graphs']==s['source_graphs']==39134640
    assert s['complete_pairs']==s['source_pairs']==19567320 and s['pass']==63
    assert s['archive_md5']=='445f8b5f4bb19b01733a000917d0a913'
    assert s['source_archive_sha256']=='68df5068656130c9fec27837a43f8acb9c25bb6c34e468bfb639ba11b442b18a'
    assert len(s['strata'])==22 and all(st['complete'] and st['complete_shards']==list(range(st['source_shards'])) for st in s['strata'])
    assert sum(st['source_shards'] for st in s['strata'])==4791
    q=read('eppa-tester/order44-site-release-request.json')
    assert sha(q['publication_receipt'])==q['publication_receipt_sha256']=='b37b1ad5bd348ca055fbf209977a9501775aa2669b3a4dd10d372809758fcb15'
    pub=read(q['publication_receipt'])
    assert pub['id']==485487170 and pub['immutable'] and pub['manifest_sha256']==MANIFEST
    release=api('releases/485487170')
    assert release['immutable'] is True and not release['draft'] and release['tag_name']=='order44-exact-recovery-v1'
    assets=api('releases/485487170/assets?per_page=100')
    assert len(assets)==len(pub['assets'])
    for a in assets:
        assert all(a[k]==pub['assets'][a['name']][k] for k in ('id','size','digest','browser_download_url'))
    end=pairs=shards=0
    assert len(q['restoration_receipts'])==7
    for r in q['restoration_receipts']:
        assert sha(r['path'])==r['sha256']
        a=read(r['path'])
        assert a['schema']=='eppa-order44-published-independent-restore-v1'
        assert a['release_id']==pub['id'] and a['manifest_sha256']==MANIFEST and a['first_batch']==end
        run=api('actions/runs/'+str(r['run']))
        assert run['name']=='Independently restore published order 44 recovery archive' and run['status']=='completed' and run['conclusion']=='success'
        for part in a['parts']:
            assert part['batch']==end
            assert pub['assets'][f'order44-recovery-part-{end:04d}.zip']['digest']=='sha256:'+part['zip_sha256']
            end+=1; pairs+=part['pairs']; shards+=part['shards']
        assert (end,pairs,shards)==(a['stop_batch'],a['pairs'],a['shards'])
    assert end==28 and a['complete'] and pairs==19567320 and shards==4791 and a['prefix_sha256']==PREFIX
    # Require the verified deployment and the current site registry to agree.
    for rid,name in ((50486179447,'Publish independently verified order 44 orbital catalogue'),(50486458150,'Publish EPPA explorer to GitHub Pages')):
        r=api('actions/runs/'+str(rid))
        assert r['name']==name and r['status']=='completed' and r['conclusion']=='success'
    registry=json.loads(subprocess.check_output(['gh','api',f'repos/{REPO}/contents/compact-catalogue/index.json?ref=gh-pages','-H','Accept: application/vnd.github.raw+json']))['orders']
    row=registry['44']
    assert row['records']==39134640 and row['source_commit']==SOURCE and row['source_sha256']==PREFIX
    assert row['exactLookup']=='wasm-v1' and row['scope']=='ordinary-eppa-complete'
    print('ORDER44_IMMUTABLE_PREDECESSOR_VERIFIED',SOURCE,INDEX,PREFIX)
if __name__=='__main__': verify()
