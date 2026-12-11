#!/usr/bin/env python3
"""Publish the verified 41/42/45 residual census without overwriting obstacles."""
import gzip,hashlib,json,shutil,struct,sys
from collections import Counter
from pathlib import Path
site,merged=map(Path,sys.argv[1:])
read=lambda p:json.loads(p.read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
regp=site/'compact-catalogue/index.json';auxp=site/'auxiliary/index.json'
reg=read(regp);aux=read(auxp);orders={x['order']:x for x in aux['orders']}
ms=read(merged/'index.json')
assert ms['schema']=='eppa-shared-auxiliary-index-v1' and {m['order'] for m in ms['orders']}=={41,42,45}
for m in ms['orders']:
    n=m['order'];o=orders[n];spec=reg['orders'][str(n)]
    assert o==spec['auxiliary'] and 'shared_profiles' not in o and 'coherence_certificate' not in o
    assert m['coherenceOnly'] and not m['positiveCountsAvailable'] and not m['obstaclesComplete'] and m['obstacleHosts']==0
    for k in ('order','records','source_sha256','archive_manifest_sha256','format'):assert m[k]==o[k]
    assert sha((site/'compact-catalogue'/spec['file']).read_bytes())==o['archive_manifest_sha256']
    src=merged/f'order{n:02d}';dst=site/'auxiliary'/f'order{n:02d}'
    assert read(src/'manifest.json')==m
    raw={}
    for k in ('payload','locators','transport'):
        if k not in m:continue
        d=m[k];assert d['file']=={'payload':'profiles.json.gz','locators':'profile-ids.bin.gz','transport':'transports.bin.gz'}[k]
        z=(src/d['file']).read_bytes();b=gzip.decompress(z)
        assert len(z)==d['packedBytes'] and len(b)==d['bytes'] and sha(b)==d['sha256']
        raw[k]=b;shutil.copyfile(src/d['file'],dst/d['file'])
    data=json.loads(raw['payload']);assert data['coherenceOnly'] and data['order']==n and data['source_sha256']==o['source_sha256']
    assert len(data['profiles'])==m['profiles'] and len(data['actions'])==m['actions']
    w=2 if data['semantic'] else 1;assert len(raw['locators'])*w==4*m['records']
    assert data['semantic']==('transport' not in raw)
    if 'transport' in raw:assert len(raw['transport'])==n*m['records']
    freq=Counter(x[0] for x in struct.iter_unpack('<I',raw['locators']))
    assert len(freq)==m['profiles']
    c=Counter();complete=0
    for i,p in enumerate(data['profiles']):
        assert p['id']==i and p['hosts']==w*freq[i] and p['hosts']>0
        assert len(p['maxima'])==len(p['maximal_statuses']) and not p['obstaclesComplete']
        for s in p['maximal_statuses']:
            assert s in ('yes','no','unknown');c[s]+=p['hosts']
        if p['coherenceComplete']:
            assert 'unknown' not in p['maximal_statuses'];complete+=p['hosts']
    assert (c['yes'],c['no'],c['unknown'],complete)==(m['maximalYes'],m['maximalNo'],m['maximalUnknown'],m['coherenceHosts'])
    assert sum(c.values())==o['maximal_orbits']
    projection={k:data[k] for k in ('schema','order','source_sha256','archive_manifest_sha256','semantic')}
    projection['actions']=[{k:a[k] for k in ('n','gs','mode')} for a in data['actions']]
    projection['profiles']=[{k:p[k] for k in ('id','action','maxima','maximal_statuses')} for p in data['profiles']]
    b=json.dumps(projection,separators=(',',':')).encode()+b'\n';z=gzip.compress(b,compresslevel=9,mtime=0);name='coherence-statuses.json.gz';(dst/name).write_bytes(z)
    o['shared_profiles']={**m,'coherence_payload':{'file':name,'bytes':len(b),'packedBytes':len(z),'sha256':sha(b)}}
    spec['auxiliary']=o
    print('STAGED_COHERENCE_ONLY',n,complete,c,flush=True)
write(regp,reg);write(auxp,aux)
reportp=site/'whole-orbital-report.json'
report=read(reportp);report['auxiliaryBytes']=sum(p.stat().st_size for p in (site/'auxiliary').rglob('*') if p.is_file())
report['siteBytes']=sum(p.stat().st_size for p in site.rglob('*') if p.is_file() and p.name!='.git')
assert report['siteBytes']<800_000_000;write(reportp,report)
