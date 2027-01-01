#!/usr/bin/env python3
"""Verify migration to immutable recovery; no remote writes."""
import hashlib,json,os,subprocess
from pathlib import Path
REPO='janhubicka/EPPA-III'
def api(p):return json.loads(subprocess.check_output(['gh','api','repos/'+REPO+'/'+p]))
def raw(p):return subprocess.check_output(['gh','api','repos/'+REPO+'/contents/'+p,'-H','Accept: application/vnd.github.raw+json'])
def sha(b):return hashlib.sha256(b).hexdigest()
q=json.loads(Path('eppa-tester/order4042-migration-request.json').read_bytes())
assert q['schema']=='eppa-order4042-migration-v1'
out={}
for n,rid,src,idx in [(40,492504609,'8ea1e81d62c4e93a1847b9a49b8115498ecbd673','cb47313f842cf9d3007cf18210415df19c2ecc6b'),(42,501090461,'e244744a5d35af40e29580c8bbe7d93af9291cda','78ac25133a83e2bf063c98ceaa092e742fcb7936')]:
 p=json.loads(Path(f'eppa-tester/order4042-recovery-audits/order{n}-publication-receipt.json').read_bytes())
 r=api('releases/'+str(rid))
 assert p['id']==rid and p['source']==src and p['index']==idx and p['immutable'] and r['immutable'] and not r['draft'] and r['tag_name']==p['tag']
 assets=api(f'releases/{rid}/assets?per_page=100')
 assert len(assets)==len(p['assets']) and all(all(a[k]==p['assets'][a['name']][k] for k in ('id','size','digest')) for a in assets)
 audit=json.loads(Path(f'eppa-tester/order4042-recovery-audits/order{n}-published-batch-{46 if n==40 else 30:04d}.json').read_bytes())
 assert audit['release_id']==rid and (audit.get('complete') or audit.get('stop_shard')==1614)
 import urllib.request
 for path in ('compact-catalogue/index.json',f'compact-catalogue/order{n}/manifest.json'):
  committed=raw(path+'?ref=gh-pages')
  with urllib.request.urlopen('https://janhubicka.github.io/EPPA-III/'+path+'?migration='+os.environ['GITHUB_RUN_ID'],timeout=60) as f:live=f.read()
  assert live==committed,path
  obj=json.loads(live)
  if path.endswith('index.json'):assert obj['orders'][str(n)]['source_commit']==src and obj['orders'][str(n)]['format']=='orbital-v1'
  else:assert obj['source_commit']==src
 out[str(n)]={'release':rid,'source':src,'index':idx,'assets':len(assets),'restored_parts':audit['restored_parts']}
for path in q['disabled_legacy_workflows']:
 s=Path(path).read_text().split('jobs:\n',1)[1]
 import re
 jobs=re.findall(r'^  [\w-]+:\s*$',s,re.M)
 assert jobs and s.count('if: ${{ false }} # Completed; immutable recovery replaces this legacy writer')==len(jobs),path
Path('order4042-migration-audit.json').write_text(json.dumps({'schema':'eppa-order4042-migration-audit-v1','orders':out,'disabled_legacy_workflows':q['disabled_legacy_workflows'],'run':int(os.environ['GITHUB_RUN_ID']),'no_refs_modified':True},indent=2,sort_keys=True)+'\n')
print('MIGRATION_VERIFIED',out)
