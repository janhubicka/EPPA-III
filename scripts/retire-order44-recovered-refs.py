#!/usr/bin/env python3
"""Fail-closed, exclusively retire two fully recoverable orphaned order-44 refs.
No force push, no rewrite, no deletion of unrelated or active data refs.
"""
import hashlib,json,os,subprocess
from pathlib import Path
from importlib import import_module

repo=os.environ['GITHUB_REPOSITORY']
assert repo=='janhubicka/EPPA-III'
me=int(os.environ['GITHUB_RUN_ID'])
q=json.load(open('eppa-tester/order44-retirement-request.json'))
assert q['schema']=='eppa-order44-retirement-request-v1' and q['order']==44
targets={'refs/heads/eppa-order44-data':'bc6f7adde76c8badd649dce6d245014f1f66f6ae','refs/heads/eppa-order44-index-data':'222d0c06ddd63cd6739de99887a7811b4b752815'}
assert q['only_delete']==list(targets) and q['source']==targets[list(targets)[0]] and q['index']==targets[list(targets)[1]]
assert q['release_id']==485487170
def api(p=''):
    return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}'+('/'+p if p else '')]))
def git(*a,**kw):
    return subprocess.check_output(['git',*a],**kw)
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def refs():
    return dict((name,h) for h,name in (r.split('\t') for r in git('ls-remote','--refs','origin',text=True).splitlines()))
def idle():
    for state in ('queued','in_progress','waiting','requested','pending'):
        data=api(f'actions/runs?status={state}&per_page=100')
        assert data['total_count']<=100
        assert not any(x['id']!=me for x in data['workflow_runs']),'Other repository job active; defer retirement'
def success(id,name,head=None):
    r=api('actions/runs/'+str(id));assert r['name']==name and r['status']=='completed' and r['conclusion']=='success'
    if head:assert r['head_sha']==head
    return r
idle()
# The migration passed its actual index job and its bounded pass must finish
# before retirement begins. No active order46 job is interrupted.
assert q['migration_test_run']==50492937352
success(q['migration_test_run'],'Bounded indexed order-46 exact census','135297e1d56eb1a07169016a3acc92b5a8d70ece')
subprocess.run(['python3','scripts/verify-order44-published-predecessor.py'],check=True)
success(q['publication_run'],'Publish independently verified order 44 orbital catalogue')
success(q['deployment_run'],'Publish EPPA explorer to GitHub Pages')
assert q['publication_run']==50486179447 and q['deployment_run']==50486458150
# Check the independently retrieved historical package's receipt and actual audit.
r=json.load(open(q['historical_drive_receipt']))
assert r['schema']=='eppa-order44-history-delta-durable-retrieval-v1' and r['run']==q['historical_audit_run']==50493737785
assert r['artifact']==q['historical_audit_artifact']==17312151864
assert r['artifact_sha256']==r['verified_retrieval_sha256']=='4fc27e86bac80d4dbdfc4509005df6f6850aa2752aa076add6b67bf3f778ffd3'
assert r['artifact_bytes']==140218127 and r['verified_objects']==555 and r['verified_git_object_ids'] and r['verified_all_bytes']
assert len(r['parts'])==3 and sum(x['bytes'] for x in r['parts'])==r['artifact_bytes']
assert len(set(x['id'] for x in r['parts']))==3
assert sha(r['audit_path'])==r['audit_sha256']==q['historical_audit_sha256']
a=json.load(open(r['audit_path']))
assert a['source']==q['source'] and a['index']==q['index'] and a['commits']==75 and a['trees']==256 and a['delta_blobs']==224
assert a['delta_bytes']==147847958 and a['history_objects']==555 and a['ref_snapshot_stable'] and not a['reachable_history_commits']
assert a['final_inventory_sha256']=='16eeaf6bbbd6a13a0e518e26ecf3bc735e57872ab6a2133fd45acd74b1a3b93a'
success(r['run'],'Audit and preserve historical order 44 checkpoints before retirement')
art=api('actions/artifacts/'+str(r['artifact']))
assert art['workflow_run']['id']==r['run'] and art['digest']=='sha256:'+r['artifact_sha256'] and art['size_in_bytes']==r['artifact_bytes']
# Verify all 28 independently restored off-repository backups still correspond
# to their immutable release assets; the readback evidence is preserved.
pub=json.load(open('eppa-tester/order44-published-release-receipt.json'))
shards=pairs=bytes0=0;drive=set()
for b in range(28):
    x=json.load(open(f'eppa-tester/order44-recovery-receipts/part-{b:04d}.json'))
    assert x['batch']==b and x['first_shard']==shards
    assert (x['source'],x['index'])==(q['source'],q['index'])
    assert x['independent_post_transfer_restore']=='passed' and x['zip_sha256']==x['drive_retrieval_sha256']
    spec=pub['assets'][f'order44-recovery-part-{b:04d}.zip']
    assert spec['digest']=='sha256:'+x['zip_sha256'] and spec['size']==x['zip_bytes']
    shards+=x['shards'];pairs+=x['pairs'];bytes0+=x['zip_bytes'];drive.add(x['drive_file'])
assert (shards,pairs,bytes0,len(drive))==(4791,19567320,1681391910,28)
# Check all exact currently advertised refs, including pull and tag refs.
r0=refs()
assert all(r0.get(n)==h for n,h in targets.items())
assert r0['refs/heads/gh-pages']==q['pages']
assert r0['refs/heads/eppa-order-expansion']==os.environ['GITHUB_SHA']
assert q['pages']=='566e96f133c89fd98ea32ff452d9f16fde464f31'
# Verify current live catalogue and its immutable-release binding.
for name in ('compact-catalogue/index.json','compact-catalogue/order44/manifest.json'):
    committed=subprocess.check_output(['gh','api',f'repos/{repo}/contents/{name}?ref={q["pages"]}','-H','Accept: application/vnd.github.raw+json'])
    live=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','90',f'https://janhubicka.github.io/EPPA-III/{name}?retirement={me}'])
    assert live==committed,name
    m=json.loads(live)
    if name.endswith('index.json'):
        assert set(m['orders'])=={str(n) for n in range(1,48) if n!=46}
        assert m['orders']['44']['records']==39134640
    else:
        assert m['records']==39134640 and m['groups']==19567320 and m['source_commit']==q['source']
        assert m['source_sha256']=='61b50b99340446cc031056fbcab195bdf6087c6cecdfcd5b68e16c1f9fb49f8d'
        assert m['exact_recovery_release']==pub['url'] and m['exact_recovery_manifest_sha256']==pub['manifest_sha256']
# Audit both complete final trees against the digest-pinned public inventory.
R=import_module('restore-order44-batch')
source=R.tree(repo,q['source']);index=R.tree(repo,q['index'])
inventory=''.join(f'{kind}\t{p}\t{oid}\t{n}\n' for kind,t in [('source',source),('index',index)] for p,(oid,n) in sorted(t.items()))
assert hashlib.sha256(inventory.encode()).hexdigest()==a['final_inventory_sha256']
assert len(source)==4814 and len(index)==4813
assert sum(n for oid,n in source.values())==q['verified_source_bytes']==12862287398
assert sum(n for oid,n in index.values())==q['verified_index_bytes']==4609076081
history=json.load(open('eppa-tester/order44-history-delta-request.json'))
historical=set(x['commit'] for kind in ('source','index') for x in history[kind+'_history'])
assert len(historical)==75
retained={k:v for k,v in r0.items() if k not in targets}
rdir=Path('/tmp/order44-retirement-refs.git')
git('init','--bare',str(rdir))
url=git('remote','get-url','origin',text=True).strip()
def rg(*a,**kw):return git('-C',str(rdir),*a,**kw)
rg('remote','add','origin',url)
rg('fetch','--no-tags','--no-recurse-submodules','--filter=tree:0','origin','--stdin',input='\n'.join(sorted(set(retained.values())))+'\n',text=True,timeout=600)
commits=set(rg('rev-parse',v+'^{commit}',text=True).strip() for v in set(retained.values()))
reachable=set(rg('rev-list','--stdin',input='\n'.join(sorted(commits))+'\n',text=True,timeout=180).splitlines())
assert not historical&reachable,'historical data commit is reachable from retained ref'
before=api()['size']
out=Path('retirement-receipt.json')
receipt=dict(schema='eppa-order44-retirement-receipt-v1',order=44,release_id=485487170,publication_run=q['publication_run'],deployment_run=q['deployment_run'],migration_test_run=q['migration_test_run'],historical_audit_run=q['historical_audit_run'],historical_drive_receipt_sha256=sha(q['historical_drive_receipt']),final_inventory_sha256=a['final_inventory_sha256'],source=q['source'],index=q['index'],pages=q['pages'],retained_ref_count=len(retained),reachable_history_commits=[],repo_size_before_kb=before,deleted=[],retirement_performed=False)
out.write_text(json.dumps(receipt,indent=2)+'\n')
# Dry run and immediately re-check exact heads, complete ref snapshot and
# exclusive job slot. Delete only the two named branches, atomically, no force.
spec=[':'+x for x in targets]
git('push','--dry-run','--atomic','origin',*spec)
idle()
assert refs()==r0,'reference change since audit; defer'
git('push','--atomic','origin',*spec,timeout=180)
r1=refs()
assert all(n not in r1 for n in targets)
assert r1==retained,'Other refs changed concurrently; report, do not modify any additional refs'
receipt.update(retirement_performed=True,deleted=list(targets),repo_size_after_kb=api()['size'])
out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
