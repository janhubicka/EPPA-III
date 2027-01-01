#!/usr/bin/env python3
"""Read-only pre-retirement audit for orders 40 and 42. Never writes refs."""
import concurrent.futures, hashlib, importlib, json, os, re, subprocess, urllib.parse, urllib.request
from pathlib import Path
REPO='janhubicka/EPPA-III'
TARGETS={
 40:('8ea1e81d62c4e93a1847b9a49b8115498ecbd673','cb47313f842cf9d3007cf18210415df19c2ecc6b',13104170,6552085,1614,1635,1634,'b76521c881c0b823526ebc87b6e8c1f04fb286b1426ca43504a652d196ccb318',492504609),
 42:('e244744a5d35af40e29580c8bbe7d93af9291cda','78ac25133a83e2bf063c98ceaa092e742fcb7936',9462226,4731113,1250,1272,1157,'22fb285bc158b09a2736a7188a1e1c27f68ef9aaa134532cc71bdf36f3b0f0fd',501090461)}
def cmd(*a,**kw): return subprocess.check_output(a,**kw)
def api(p): return json.loads(cmd('gh','api','repos/'+REPO+('/'+p if p else '')))
def git(*a,**kw): return cmd('git',*a,**kw)
def sha(b): return hashlib.sha256(b).hexdigest()
def refs(): return {n:h for h,n in (s.split('\t') for s in git('ls-remote','--refs','origin',text=True).splitlines())}
def idle():
 for state in ('queued','in_progress','waiting','requested','pending'):
  r=api('actions/runs?status='+state+'&per_page=100')
  assert r['total_count']<=100
  assert not [x['id'] for x in r['workflow_runs'] if x['id']!=int(os.environ['GITHUB_RUN_ID'])], 'Concurrent job; defer'
def inventory(tree):
 return ''.join(f'{p}\t{h}\t{n}\n' for p,(h,n) in sorted(tree.items())).encode()
def tree(commit,prefix):
 root=api('git/commits/'+commit)['tree']['sha']
 t=api('git/trees/'+root+'?recursive=1')
 assert not t['truncated'] and t['sha']==root
 d={}
 for x in t['tree']:
  if x['type']=='tree':continue
  assert x['type']=='blob' and x['mode'] in ('100644','100755')
  if x['path'].startswith(prefix):d[x['path'][len(prefix):]]=(x['sha'],x['size'])
 return d
def success(rid,name):
 r=api('actions/runs/'+str(rid))
 assert (r['name'],r['status'],r['conclusion'])==(name,'completed','success')
def main():
 assert os.environ['GITHUB_REPOSITORY']==REPO
 idle(); r0=refs()
 targets={f'refs/heads/eppa-order{n}{suffix}-data':v[k] for n,v in TARGETS.items() for suffix,k in (('',0),('-index',1))}
 assert all(r0.get(n)==h for n,h in targets.items())
 pages=r0['refs/heads/gh-pages']; main=r0['refs/heads/main']
 assert pages=='fd7c93c701f0a20cdef2924d988211491aa4a1b8' and main=='6dcbe257abf18b5d4a6cb45255884dc8b7098d96'
 out={'schema':'eppa-order4042-pre-retirement-audit-v1','pages':pages,'main':main,'orders':{},'retirement_performed':False,'repo_size_kb':api('')['size']}
 R=importlib.import_module('restore-order46-batch')
 base=Path('eppa-tester/order4042-recovery-audits')
 for n,(source,index,graphs,pairs,shards,ns,ni,stream,rid) in TARGETS.items():
  pub=json.loads((base/f'order{n}-publication-receipt.json').read_bytes())
  rel=api('releases/'+str(rid)); assets=api(f'releases/{rid}/assets?per_page=100')
  assert pub['id']==rid and rel['immutable'] and not rel['draft'] and pub['published'] and pub['immutable']
  assert (pub['source'],pub['index'])==(source,index)
  assert len(assets)==len(pub['assets'])
  assert all(all(a[k]==pub['assets'][a['name']][k] for k in ('id','size','digest')) for a in assets)
  src=R.inv(R.tree(REPO,source),f'order{n}/')
  idx=R.inv(R.tree(REPO,index),f'order{n}-index/')
  # Order 42 has 103 genuine legacy source shards with no index counterpart.
  assert len(src)==ns and len(idx)==ni
  assert sha(inventory(src))==('b0d9490828ea44d6a2dbe7a6b6bd583ec9e7b5e18d63f507fc734b2f1b6d37d2' if n==40 else '60d5d4faf0527d3c97f719c0b6f916f100ae3f96bfadd2d5ae225620b7dd647b')
  assert sha(inventory(idx))==('03b7f4e8e6697ecf5f0ed23ce3189acb842667233161fd33a23f7d74f551cb8f' if n==40 else '908e9e1c9dffc70e90142f5b528b81b31faf50f8a45e51d07b0048d5e66d3743')
  assert sum(p.endswith('.jsonl.gz') for p in src)==shards
  assert sum(p.endswith('.jsonl.gz') for p in idx)==(1614 if n==40 else 1147)
  end=total=0
  for i,part in enumerate(pub['parts']):
   assert part['batch']==i and part['first_shard']==end
   end=part['stop_shard'];total+=part['pairs']
   spec=pub['assets'][f'order{n}-recovery-part-{i:04d}.zip']
   assert spec['digest']=='sha256:'+part['sha256']
   a=json.loads((base/f'order{n}-published-batch-{i:04d}.json').read_bytes())
   assert a['release_id']==rid and a['zip_sha256']==part['sha256'] and a['pairs']==part['pairs']
   assert all(a['audit'][k] for k in ('exact_packed','exact_raw','exact_metadata','complements_checked'))
   tr=json.loads((base/f'order{n}-batch-{i:04d}-transfer.json').read_bytes())
   cp=tr.get('independent_copy',{})
   if cp:
    assert cp['retrieved_after_transfer'] and cp['byte_equal_to_github_artifact'] and cp['internal_sha256s_checked']
    assert re.fullmatch('[0-9a-f]{64}',cp['sha256'])
   elif tr.get('drive_retrieval_exact_zip'):
    assert tr['drive_retrieval_all_internal_hashes']
    expected=tr.get('artifact_zip_sha256') or tr.get('local_zip_sha256') or (tr.get('github_artifact') or {}).get('sha256') or tr.get('drive_sha256')
    assert re.fullmatch('[0-9a-f]{64}',expected) and tr['drive_sha256']==expected
   else:
    assert tr['drive_retrieved'] and tr['byte_exact'] and tr['zip_integrity_checked']
    assert re.fullmatch('[0-9a-f]{64}',tr['artifact_zip_sha256'])

   assert tr['independent_restore']['packed_and_raw_verified'] if n==40 and 'packed_and_raw_verified' in tr.get('independent_restore',{}) else True
  assert (end,total)==(shards,pairs)
  if n==40:
   drive=json.loads((base/'order40-complete-drive-audit.json').read_bytes())
   assert drive['drive_complete'] and drive['all_original_packed_and_raw_verified'] and drive['exact_metadata_coverage']
   assert drive['source_stream_sha256']==stream and drive['graphs']==graphs
  else:
   drive=json.loads((base/'order42-restored-prefix-aggregate.json').read_bytes())
   assert drive['prefix_chain_contiguous'] and drive['all_batch_packed_raw_metadata_complement_receipts']
   assert drive['source_stream_sha256']==stream and drive['graphs']==graphs and drive['legacy_shards']==103 and drive['legacy_index_rows_created']==0
  hist=json.loads((base/f'order{n}-history-drive-receipt.json').read_bytes())
  assert hist['source']==source and hist['index']==index and hist['drive_retrieval_exact_zip'] and hist['drive_retrieval_all_git_object_hashes_verified']
  hp=json.loads((base/f'order{n}-history-inventory-plan.json').read_bytes())
  commits={v['commit'] for k in ('source_history','index_history') for v in hp[k]}
  assert len(commits)==hist['commits']
  out['orders'][str(n)]={'source':source,'index':index,'release_id':rid,'parts':len(pub['parts']),'history_commits':sorted(commits),'source_stream_sha256':stream,'drive_receipts_checked':True,'inventory_verified':True}
 # Fetch only retained commit/tree history (no blob transfer). Include tags.
 retained={k:v for k,v in r0.items() if k not in targets}
 bare='/tmp/eppa-4042-ancestry.git'
 git('init','--bare',bare)
 def bg(*a,**kw):return git('-C',bare,*a,**kw)
 bg('remote','add','origin',git('remote','get-url','origin',text=True).strip())
 bg('fetch','--no-tags','--no-recurse-submodules','--filter=tree:0','origin','--stdin',input='\n'.join(sorted(set(retained.values())))+'\n',text=True,timeout=900)
 roots={bg('rev-parse',h+'^{commit}',text=True).strip() for h in retained.values()}
 reachable=set(bg('rev-list','--stdin',input='\n'.join(sorted(roots))+'\n',text=True,timeout=300).splitlines())
 for n in TARGETS:
  rec=out['orders'][str(n)]
  common=sorted(set(rec.pop('history_commits')) & reachable)
  rec['reachable_historical_commits']=common
 # Audit public bytes for every order-specific orbital file and shared registry.
 root=api('git/commits/'+pages)['tree']['sha']
 tr=api('git/trees/'+root+'?recursive=1')
 assert not tr['truncated']
 selected=[x for x in tr['tree'] if x['type']=='blob' and (re.match(r'^compact-catalogue/order(?:40|42)/',x['path']) or x['path'] in ('compact-catalogue/index.json','compact-catalogue/report.json','large-ordinary.json','site-meta.json','whole-orbital-report.json'))]
 assert len(selected)>100
 git('-c','fetch.negotiationAlgorithm=noop','fetch','--no-tags','--no-write-fetch-head','--filter=blob:none','origin','--stdin',input='\n'.join(sorted({x['sha'] for x in selected}))+'\n',text=True,timeout=600)
 env=dict(os.environ,GIT_NO_LAZY_FETCH='1')
 def check_live(x):
  b=git('cat-file','blob',x['sha'],env=env)
  assert len(b)==x['size']
  url='https://janhubicka.github.io/EPPA-III/'+urllib.parse.quote(x['path'],safe='/')+'?audit='+os.environ['GITHUB_RUN_ID']
  for attempt in range(3):
   try:
    with urllib.request.urlopen(url,timeout=45) as f:live=f.read()
    assert live==b,x['path']
    return len(b)
   except Exception:
    if attempt==2:raise
 with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
  sizes=list(pool.map(check_live,selected))
 registry=json.loads(git('cat-file','blob',next(x['sha'] for x in selected if x['path']=='compact-catalogue/index.json'),env=env))
 for n,(source,index,graphs,pairs,*_) in TARGETS.items():
  row=registry['orders'][str(n)]
  assert row['source_commit']==source and row['records']==graphs and row['source_sha256']==TARGETS[n][7] and row['format']=='orbital-v1' and row['exactLookup']=='wasm-v1'
 out['live']={'files':len(selected),'bytes':sum(sizes),'all_packed_bytes_match_pinned_pages':True}
 # Identify all literal dependencies in the current development tree. Historical
 # workflows are not silently rewritten; review triggers before retirement.
 needles=[f'eppa-order{n}{s}-data' for n in TARGETS for s in ('','-index')]+[v[k] for v in TARGETS.values() for k in (0,1)]
 files=git('ls-files','-z').decode().split('\0')
 hits={}
 for p in files:
  if not p or not Path(p).is_file() or Path(p).stat().st_size>2_000_000:continue
  try:lines=Path(p).read_text().splitlines()
  except (UnicodeDecodeError,OSError):continue
  found=[i for i,line in enumerate(lines,1) if any(s in line for s in needles)]
  if found:hits[p]=found
 out['literal_dependency_locations']=hits
 idle(); assert refs()==r0,'Refs changed during audit; repeat only after review'
 out['retained_ref_count']=len(retained)
 Path('order4042-pre-retirement-audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
 print('READ_ONLY_AUDIT',len(selected),'live files;',len(hits),'dependency files;',len(reachable),'retained commits')
if __name__=='__main__':main()
