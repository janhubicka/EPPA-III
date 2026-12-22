#!/usr/bin/env python3
"""Retire only the two independently recoverable isolated order46 refs.
No force push, no rewrite, no modification of Pages or other refs.
"""
import hashlib,json,os,subprocess
from pathlib import Path
from importlib import import_module

repo=os.environ['GITHUB_REPOSITORY']
assert repo=='janhubicka/EPPA-III'
me=int(os.environ['GITHUB_RUN_ID'])
q=json.load(open('eppa-tester/order46-retirement-request.json'))
assert q['schema']=='eppa-order46-retirement-request-v1' and q['order']==46
targets={'refs/heads/eppa-order46-data':'88f43f90d5e1732a1805324aa2bfd94fc4c94685','refs/heads/eppa-order46-index-data':'5b3bb5a9a5123fe30e302f7b492c4d39587c76cf'}
assert q['only_delete']==list(targets) and q['source']==targets[list(targets)[0]] and q['index']==targets[list(targets)[1]]
assert q['release_id']==492207374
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
    r=api('actions/runs/'+str(id))
    assert r['name']==name and r['status']=='completed' and r['conclusion']=='success'
    if head:assert r['head_sha']==head
    return r
idle()
r0=refs()
assert all(r0.get(n)==h for n,h in targets.items())
assert r0['refs/heads/gh-pages']==q['pages']=='35f829f9ab6df823d0fa8260fbe172b1c23f5e12'
assert r0['refs/heads/main']==q['main']=='1a6f864c1642e5881a71f48481da6fa5571917b0'
assert r0['refs/heads/eppa-order-expansion']==os.environ['GITHUB_SHA']
assert q['migration_test_run']==51082358101
success(q['migration_test_run'],'Verify order 46 archive-only migration before retirement','283ed3b02514f01e99dbb1c095fb95bf3929c9d6')
# The exact migrated predecessor and published verification code must still match.
for path,digest in q['migration_git_blobs'].items():
    assert git('hash-object',path,text=True).strip()==digest,path
subprocess.run(['python3','scripts/verify-order44-published-predecessor.py'],check=True)
subprocess.run(['python3','scripts/verify-order46-published-predecessor.py'],check=True)
base=Path('eppa-tester/order46-published-audits')
rp=base/'historical-drive-receipt.json'
assert sha(rp)==q['historical_drive_receipt_sha256']=='cce2ddfb0dce6e684c6914ab1abeee233d25961a2b30918281d8275f9bda3886'
r=json.loads(rp.read_bytes())
assert r['schema']=='eppa-order46-history-delta-durable-retrieval-v1' and r['run']==51066877871 and r['artifact']==17550687311
assert r['artifact_sha256']==r['verified_retrieval_sha256']=='36063da5056fddf45f99e6bbbc07fb598ce9092844742e5e97b9ca71c6f8ee8f'
assert r['artifact_bytes']==125866452 and r['verified_objects']==533 and r['verified_git_object_ids'] and r['verified_all_bytes'] and r['verified_parent_tree_links_and_final_inventory']
assert (r['source'],r['index'])==(q['source'],q['index'])
assert len(r['parts'])==8 and sum(x['bytes'] for x in r['parts'])==r['artifact_bytes'] and len({x['id'] for x in r['parts']})==8
assert [x['part'] for x in r['parts']]==list(range(8))
a_path=Path(r['audit_path'])
assert sha(a_path)==r['audit_sha256']=='cb1ee552e276c47dbdffa6db21deebd7e1566ce90b8dddea8f1efa8ef7fd7254'
a=json.loads(a_path.read_bytes())
assert (a['source'],a['index'])==(q['source'],q['index']) and a['commits']==72 and a['trees']==249 and a['delta_blobs']==212
assert a['delta_bytes']==132371169 and a['history_objects']==533 and a['ref_snapshot_stable'] and not a['reachable_history_commits']
assert a['objects_manifest_sha256']==r['objects_manifest_sha256'] and a['history_manifest_sha256']==r['history_manifest_sha256']
success(r['run'],'Audit and preserve historical order 46 checkpoints before retirement')
art=api('actions/artifacts/'+str(r['artifact']))
assert art['workflow_run']['id']==r['run'] and art['digest']=='sha256:'+r['artifact_sha256'] and art['size_in_bytes']==r['artifact_bytes']
# Recheck current published site bytes match the precise gh-pages snapshot.
for name,key in (('compact-catalogue/index.json','live_registry_sha256'),('compact-catalogue/order46/manifest.json','live_manifest_sha256')):
    committed=subprocess.check_output(['gh','api',f'repos/{repo}/contents/{name}?ref={q["pages"]}','-H','Accept: application/vnd.github.raw+json'])
    live=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','90',f'https://janhubicka.github.io/EPPA-III/{name}?retirement={me}'])
    assert live==committed and hashlib.sha256(live).hexdigest()==a[key],name
# Audit both complete final trees against the digest-pinned public inventories.
R=import_module('restore-order46-batch')
for kind,root,count,total,digest in (
    ('source','order46/',4230,11171615514,'630c815286ec5767c3867d0a98dd866337a80f17a0732044ca0cf92f59b9c3ad'),
    ('index','order46-index/',4229,4516362449,'83bd881fa19c87e4af70807800557d78d2fa658edd4ef37e1b864121d6bd8ad4'),
):
    inv=R.inv(R.tree(repo,q[kind]),root)
    assert len(inv)==count and sum(n for oid,n in inv.values())==total
    assert hashlib.sha256(R.inventory_bytes(inv)).hexdigest()==a[kind+'_inventory_sha256']==r[kind+'_inventory_sha256']==digest
history_path=Path('eppa-tester/order46-history-delta-request.json')
assert sha(history_path)==a['history_manifest_sha256']
history=json.loads(history_path.read_bytes())
historical=set(x['commit'] for kind in ('source','index') for x in history[kind+'_history'])
assert len(historical)==72
retained={k:v for k,v in r0.items() if k not in targets}
rdir=Path('/tmp/order46-retirement-refs.git')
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
receipt=dict(schema='eppa-order46-retirement-receipt-v1',order=46,release_id=492207374,publication_run=a['site_run'],deployment_run=a['deployment_run'],migration_test_run=q['migration_test_run'],historical_audit_run=r['run'],historical_drive_receipt_sha256=sha(rp),source_inventory_sha256=a['source_inventory_sha256'],index_inventory_sha256=a['index_inventory_sha256'],source=q['source'],index=q['index'],pages=q['pages'],retained_ref_count=len(retained),reachable_history_commits=[],repo_size_before_kb=before,deleted=[],retirement_performed=False)
out.write_text(json.dumps(receipt,indent=2)+'\n')
# Final exclusive fresh snapshot check and atomic deletion only of named refs.
spec=[':'+x for x in targets]
git('push','--dry-run','--atomic','origin',*spec)
idle()
assert refs()==r0,'reference change since audit; defer'
git('push','--atomic','origin',*spec,timeout=180)
r1=refs()
assert all(n not in r1 for n in targets)
receipt.update(retirement_performed=True,deleted=list(targets),repo_size_after_kb=api()['size'],unrelated_refs_unchanged=r1==retained)
out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
assert r1==retained,'Other refs changed concurrently; report, do not modify any additional refs'
