#!/usr/bin/env python3
"""Finalize an exact verified release draft; never modify repository settings."""
import hashlib,json,os,subprocess
from pathlib import Path
repo=os.environ['GITHUB_REPOSITORY']
assert repo=='janhubicka/EPPA-III'
def api(p):
    return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
q=json.loads(Path('eppa-tester/order46-publish-recovery-request.json').read_bytes())
assert q['publication_only'] is True and q['retirement_authorized'] is False
assert q['publish_after_verified_draft'] is True
assert api('releases/tags/order44-exact-recovery-v1')['immutable'] is True
d=json.loads(Path('draft-receipt.json').read_bytes())
assert d['schema']=='eppa-order46-draft-release-v1' and d['tag']=='order46-exact-recovery-v1'
assert d['draft'] and d['retirement_authorized'] is False
tag=d['tag']
assert d['tag_commit']==q['release_target_commit']
assert len(d['assets'])==37
def verify():
    r=api('releases/'+str(d['id']))
    assert r['tag_name']==tag and r['target_commitish']==d['tag_commit']
    a=api(f"releases/{d['id']}/assets?per_page=100")
    assert len(a)==len(d['assets'])==37 and {v['name'] for v in a}==set(d['assets'])
    for v in a:
        assert v['state']=='uploaded' and all(v[k]==d['assets'][v['name']][k] for k in ('id','size','digest'))
    return r
r=verify()
if r['draft']:
    subprocess.run(['gh','api','--method','PATCH',f"repos/{repo}/releases/{d['id']}",'-F','draft=false','--silent'],check=True)
r=verify()
assert r['draft'] is False and r.get('immutable') is True, 'Release not immutable; do not retire anything'
assert subprocess.check_output(['git','ls-remote','origin',f'refs/tags/{tag}'],text=True).split()[0]==d['tag_commit']
out=dict(d);out.pop('draft');out.update(schema='eppa-order46-release-v1',immutable=True,url=r['html_url'])
a=api(f"releases/{d['id']}/assets?per_page=100")
for v in a:
    assert v['browser_download_url']==f"https://github.com/{repo}/releases/download/{tag}/{v['name']}"
    out['assets'][v['name']]['browser_download_url']=v['browser_download_url']
Path('publication-receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
print('ORDER46_IMMUTABLE_RELEASE_PUBLISHED',r['id'],len(d['assets']))
