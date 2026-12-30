#!/usr/bin/env python3
"""Publish only the complete verified order42 draft; never retire refs."""
import hashlib,json,os,subprocess
from pathlib import Path
repo='janhubicka/EPPA-III'
assert os.environ['GITHUB_REPOSITORY']==repo
def api(p): return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
q=json.load(open('eppa-tester/order42-finalize-request.json'))
p=Path(q['receipt'])
assert hashlib.sha256(p.read_bytes()).hexdigest()==q['sha256']
d=json.loads(p.read_text())
assert d['schema']=='eppa-order42-draft-batch-v1' and d['draft'] and not d['published'] and not d['retirement_authorized']
assert d['source']=='e244744a5d35af40e29580c8bbe7d93af9291cda' and d['index']=='78ac25133a83e2bf063c98ceaa092e742fcb7936'
assert d['id']==501090461 and d['target_commit']=='128cc16469a002763e84091258ccbbd2f7d3268b'
assert d['stop_batch']==len(d['parts'])==30 and sum(x['pairs'] for x in d['parts'])==4731113
end=0
for i,x in enumerate(d['parts']):
    assert x['batch']==i and x['first_shard']==end
    end=x['stop_shard']
    assert d['assets'][f'order42-recovery-part-{i:04d}.zip']['digest']=='sha256:'+x['sha256']
assert end==1250 and len(d['assets'])==30
rid=d['id']; tag=d['tag']
def verify():
    r=api(f'releases/{rid}')
    assert r['tag_name']==tag=='order42-exact-recovery-v1' and r['target_commitish']==d['target_commit']
    assets=api(f'releases/{rid}/assets?per_page=100')
    assert len(assets)==30 and {a['name'] for a in assets}==set(d['assets'])
    for a in assets:
        assert a['state']=='uploaded' and all(a[k]==d['assets'][a['name']][k] for k in ('id','size','digest'))
    return r
r=verify()
assert r['draft'] and not r['immutable']
subprocess.run(['gh','api','--method','PATCH',f'repos/{repo}/releases/{rid}','-F','draft=false','--silent'],check=True)
r=verify()
assert not r['draft'] and r.get('immutable') is True, 'Publication is not immutable; no retirement'
assert subprocess.check_output(['git','ls-remote','origin',f'refs/tags/{tag}'],text=True).split()[0]==d['target_commit']
d.update(schema='eppa-order42-public-release-v1',draft=False,published=True,immutable=True,url=r['html_url'])
Path('order42-publication-receipt.json').write_text(json.dumps(d,sort_keys=True,indent=2)+'\n')
print('ORDER42_IMMUTABLE_PUBLICATION',rid)
