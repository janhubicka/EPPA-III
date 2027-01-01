#!/usr/bin/env python3
"""Retire only four verified redundant refs, without rewriting history or Pages."""
import hashlib,json,os,subprocess
from pathlib import Path
REPO='janhubicka/EPPA-III'
TARGETS={
 'refs/heads/eppa-order40-data':'8ea1e81d62c4e93a1847b9a49b8115498ecbd673',
 'refs/heads/eppa-order40-index-data':'cb47313f842cf9d3007cf18210415df19c2ecc6b',
 'refs/heads/eppa-order42-data':'e244744a5d35af40e29580c8bbe7d93af9291cda',
 'refs/heads/eppa-order42-index-data':'78ac25133a83e2bf063c98ceaa092e742fcb7936b'}
def cmd(*a,**kw):return subprocess.check_output(a,**kw)
def git(*a,**kw):return cmd('git',*a,**kw)
def api(p=''):return json.loads(cmd('gh','api','repos/'+REPO+('/'+p if p else '')))
def refs():return {n:h for h,n in (s.split('\t') for s in git('ls-remote','--refs','origin',text=True).splitlines())}
def idle():
 for state in ('queued','in_progress','waiting','requested','pending'):
  a=api('actions/runs?status='+state+'&per_page=100')
  assert a['total_count']<=100 and not [r['id'] for r in a['workflow_runs'] if r['id']!=int(os.environ['GITHUB_RUN_ID'])], 'Concurrent job; defer'
def success(rid,name,head=None):
 r=api('actions/runs/'+str(rid))
 assert (r['name'],r['status'],r['conclusion'])==(name,'completed','success')
 if head:assert r['head_sha']==head
def artifact(rid,aid,digest):
 a=api('actions/artifacts/'+str(aid))
 assert a['workflow_run']['id']==rid and a['digest']==digest and not a['expired']
def blob(path):return git('hash-object',path,text=True).strip()
def main():
 assert os.environ['GITHUB_REPOSITORY']==REPO
 q=json.loads(Path('eppa-tester/order4042-retirement-request.json').read_bytes())
 assert q['schema']=='eppa-order4042-retirement-v1' and q['only_delete']==list(TARGETS)
 idle();r0=refs()
 assert all(r0.get(n)==h for n,h in TARGETS.items())
 assert r0['refs/heads/main']==q['main'] and r0['refs/heads/gh-pages']==q['pages']
 assert r0['refs/heads/eppa-order-expansion']==os.environ['GITHUB_SHA']
 base=Path('eppa-tester/order4042-recovery-audits')
 pre=base/'retirement-preflight.json'
 assert blob(pre)==q['preflight_blob']
 a=json.loads(pre.read_bytes())
 assert a['main']==q['main'] and a['pages']==q['pages'] and not a['retirement_performed']
 assert a['live']['all_packed_bytes_match_pinned_pages'] and a['live']['files']==3292
 success(q['preflight_run'],'Audit order 40 and 42 retirement prerequisites')
 artifact(q['preflight_run'],q['preflight_artifact'],q['preflight_digest'])
 success(q['migration_run'],'Verify order 40 and 42 immutable recovery migration',q['migration_head'])
 artifact(q['migration_run'],q['migration_artifact'],q['migration_digest'])
 assert blob('eppa-tester/order4042-migration-request.json')==q['migration_request_blob']
 subprocess.run(['python3','scripts/verify-order4042-migration.py'],check=True)
 hist=set()
 for n,rid in ((40,492504609),(42,501090461)):
  o=a['orders'][str(n)]
  assert o['release_id']==rid and o['inventory_verified'] and o['drive_receipts_checked'] and not o['reachable_historical_commits']
  p=json.loads((base/f'order{n}-history-drive-receipt.json').read_bytes())
  assert p['source']==o['source'] and p['index']==o['index'] and p['drive_retrieval_exact_zip'] and p['drive_retrieval_all_git_object_hashes_verified']
  plan=json.loads((base/f'order{n}-history-inventory-plan.json').read_bytes())
  hist.update(x['commit'] for k in ('source_history','index_history') for x in plan[k])
 # Re-evaluate ancestry against every currently advertised retained ref.
 retained={k:v for k,v in r0.items() if k not in TARGETS}
 bare='/tmp/eppa-4042-final-ancestry.git'
 git('init','--bare',bare)
 def bg(*a,**kw):return git('-C',bare,*a,**kw)
 bg('remote','add','origin',git('remote','get-url','origin',text=True).strip())
 bg('fetch','--no-tags','--no-recurse-submodules','--filter=tree:0','origin','--stdin',input='\n'.join(sorted(set(retained.values())))+'\n',text=True,timeout=900)
 roots={bg('rev-parse',h+'^{commit}',text=True).strip() for h in retained.values()}
 reachable=set(bg('rev-list','--stdin',input='\n'.join(sorted(roots))+'\n',text=True,timeout=300).splitlines())
 assert not hist&reachable,'historical checkpoint reachable from retained ref'
 before=api()['size']
 receipt=dict(schema='eppa-order4042-retirement-receipt-v1',preflight_run=q['preflight_run'],migration_run=q['migration_run'],source_index_refs=TARGETS,pages=q['pages'],main=q['main'],retained_ref_count=len(retained),historical_commits_checked=len(hist),reachable_historical_commits=[],repo_size_before_kb=before,retirement_performed=False,deleted=[])
 out=Path('retirement-receipt.json')
 out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
 spec=[':'+n for n in TARGETS]
 git('push','--dry-run','--atomic','origin',*spec)
 idle()
 assert refs()==r0,'Refs changed; defer'
 git('push','--atomic','origin',*spec,timeout=180)
 r1=refs()
 receipt.update(retirement_performed=True,deleted=list(TARGETS),repo_size_after_kb=api()['size'],unrelated_refs_unchanged=r1==retained)
 out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
 print(json.dumps(receipt,indent=2))
 assert all(n not in r1 for n in TARGETS),'Deletion incomplete'
 assert r1==retained,'Other refs changed concurrently; do not modify any additional refs'
if __name__=='__main__':main()
