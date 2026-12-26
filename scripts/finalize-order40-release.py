#!/usr/bin/env python3
"""Finalize only the fully staged order40 recovery release. No retirement."""
import hashlib,json,os,subprocess
from pathlib import Path
repo='janhubicka/EPPA-III'
assert os.environ['GITHUB_REPOSITORY']==repo
def api(p): return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
q=json.load(open('eppa-tester/order40-finalize-request.json'))
p=Path(q['receipt'])
assert hashlib.sha256(p.read_bytes()).hexdigest()==q['sha256']
d=json.loads(p.read_text())
assert d['schema']=='eppa-order40-draft-batch-v1' and d['draft'] and not d['published'] and not d['retirement_authorized']
assert d['source']=='8ea1e81d62c4e93a1847b9a49b8115498ecbd673' and d['index']=='cb47313f842cf9d3007cf18210415df19c2ecc6b'
assert d['stop_batch']==len(d['parts'])==47 and sum(x['pairs'] for x in d['parts'])==6552085
end=0
for i,x in enumerate(d['parts']):
    assert x['batch']==i and x['first_shard']==end
    end=x['stop_shard']
    assert d['assets'][f'order40-recovery-part-{i:04d}.zip']['digest']=='sha256:'+x['sha256']
assert end==1614 and len(d['assets'])==50
rid=d['id']; tag=d['tag']
def verify():
    r=api(f'releases/{rid}')
    assert r['tag_name']==tag=='order40-exact-recovery-v1' and r['target_commitish']==d['target_commit']
    assets=api(f'releases/{rid}/assets?per_page=100')
    assert len(assets)==50 and {a['name'] for a in assets}==set(d['assets'])
    for a in assets:
        assert a['state']=='uploaded' and all(a[k]==d['assets'][a['name']][k] for k in ('id','size','digest'))
    return r
r=verify()
if r['draft']:
    subprocess.run(['gh','api','--method','PATCH',f'repos/{repo}/releases/{rid}','-F','draft=false','--silent'],check=True)
r=verify()
assert not r['draft'] and r.get('immutable') is True, 'Publication is not immutable; no retirement'
assert subprocess.check_output(['git','ls-remote','origin',f'refs/tags/{tag}'],text=True).split()[0]==d['target_commit']
d.update(schema='eppa-order40-public-release-v1',draft=False,published=True,immutable=True,url=r['html_url'])
Path('order40-publication-receipt.json').write_text(json.dumps(d,sort_keys=True,indent=2)+'\n')
print('ORDER40_IMMUTABLE_PUBLICATION',rid)
