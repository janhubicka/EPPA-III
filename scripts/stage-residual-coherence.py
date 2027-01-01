#!/usr/bin/env python3
"""Stage only immutable, independently audited residual coherence changes."""
import gzip,hashlib,json,shutil,sys
from pathlib import Path
site,candidate=map(Path,sys.argv[1:])
read=lambda p:json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
regp=site/'compact-catalogue/index.json';auxp=site/'auxiliary/index.json'
reg=read(regp);aux=read(auxp);reports=read(candidate/'report.json')
orders={x['order']:x for x in aux['orders']}
assert {r['order'] for r in reports}=={20,21,24,25,27,28,30,32,33,34,35,36,38,39,42,45} and len(reports)==16
for r in reports:
    n=r['order'];o=orders[n];spec=reg['orders'][str(n)];old=o['shared_profiles']
    assert spec['auxiliary']==o and spec['source_sha256']==o['source_sha256']
    assert sha((site/'compact-catalogue'/spec['file']).read_bytes())==o['archive_manifest_sha256']
    src=candidate/f'order{n:02d}';dst=site/'auxiliary'/f'order{n:02d}';new=read(src/'manifest.json')
    assert old['payload']['sha256']==r['base_payload'] and new['payload']['sha256']==r['new_payload']
    allowed={'payload','coherence_payload','coherenceHosts','coherenceComplete','maximalYes','maximalNo','maximalUnknown','positiveYes','positiveNo','positiveUnknown'}
    assert {k:v for k,v in old.items() if k not in allowed}=={k:v for k,v in new.items() if k not in allowed}
    for k in ('coherenceHosts','maximalYes','maximalNo','maximalUnknown','positiveYes','positiveNo','positiveUnknown'):
        assert old[k]==r['before'].get(k,0) and new[k]==r['after'].get(k,0),(n,k)
    assert new['coherenceComplete']==(new['coherenceHosts']==new['records'])
    assert new['coherenceHosts']>=old['coherenceHosts']
    for prefix in ('maximal','positive'):
        assert new[prefix+'Yes']>=old[prefix+'Yes'] and new[prefix+'No']>=old[prefix+'No'] and new[prefix+'Unknown']<=old[prefix+'Unknown']
        assert sum(new[prefix+s] for s in ('Yes','No','Unknown'))==sum(old[prefix+s] for s in ('Yes','No','Unknown'))
    for key,name in [('payload','profiles.json.gz'),('coherence_payload','coherence-statuses.json.gz')]:
        d=new[key];assert d['file']==name
        packed=(src/name).read_bytes();raw=gzip.decompress(packed)
        assert len(packed)==d['packedBytes'] and len(raw)==d['bytes'] and sha(raw)==d['sha256']
        del raw,packed
        shutil.copyfile(src/name,dst/name)
    o['shared_profiles']=new;spec['auxiliary']=o
    print('PUBLISH_COHERENCE',n,old['maximalUnknown'],new['maximalUnknown'],old['positiveUnknown'],new['positiveUnknown'],flush=True)
write(regp,reg);write(auxp,aux)
reportp=site/'whole-orbital-report.json';report=read(reportp)
report['auxiliaryBytes']=sum(p.stat().st_size for p in (site/'auxiliary').rglob('*') if p.is_file())
report['siteBytes']=sum(p.stat().st_size for p in site.rglob('*') if p.is_file() and p.name!='.git')
assert report['siteBytes']<800_000_000
write(reportp,report)
