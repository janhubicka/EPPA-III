#!/usr/bin/env python3
"""Publish only complete, source-identified per-order profile checkpoints.

An order can have unresolved mathematical tests even though its profile
checkpoint is complete. Preserve these unknowns in the manifest.
"""
import gzip,hashlib,json,shutil,struct,sys
from collections import Counter
from pathlib import Path
site,*artifacts=map(Path,sys.argv[1:])
read=lambda p:json.loads(p.read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
registry_path=site/'compact-catalogue/index.json'
aux_path=site/'auxiliary/index.json'
registry=read(registry_path);aux=read(aux_path)
orders={x['order']:x for x in aux['orders']}
seen=set()
for artifact in artifacts:
    lane=read(artifact/'lane-report.json')
    assert lane['schema']=='eppa-full-auxiliary-lane-v1'
    assert lane['source_pages']=='9a19daae40398262e94351571e767f78536da2e0'
    for m in lane['orders']:
        n=m['order'];assert n not in seen;seen.add(n)
        old=orders[n];spec=registry['orders'][str(n)]
        # Verify the index and current public immutable archive first.
        for k in ('order','records','source_sha256','archive_manifest_sha256','format'):
            assert m[k]==old[k],(n,k)
        assert spec['auxiliary']==old
        assert sha((site/'compact-catalogue'/spec['file']).read_bytes())==m['archive_manifest_sha256']
        parent=artifact/f'order{n}'/f'order{n:02d}'
        assert read(parent/'manifest.json')==m
        raw={}
        for key in ('payload','locators','transport'):
            if key not in m:continue
            desc=m[key];name=desc['file']
            assert name=={'payload':'profiles.json.gz','locators':'profile-ids.bin.gz','transport':'transports.bin.gz'}[key]
            packed=(parent/name).read_bytes();b=gzip.decompress(packed)
            assert len(packed)==desc['packedBytes'] and len(b)==desc['bytes'] and sha(b)==desc['sha256']
            raw[key]=b
        data=json.loads(raw['payload']);ps=data['profiles']
        assert data['schema']=='eppa-shared-obstacles-coherence-v1' and data['order']==n
        assert data['source_sha256']==m['source_sha256'] and data['archive_manifest_sha256']==m['archive_manifest_sha256']
        assert len(ps)==m['profiles'] and len(data['actions'])==m['actions']
        sem=data['semantic'];assert sem==(m['format']=='orbital-v1');weight=2 if sem else 1
        assert len(raw['locators'])*weight==4*m['records']
        assert sem==('transport' not in raw)
        if not sem:assert len(raw['transport'])==n*m['records']
        freq=Counter(x[0] for x in struct.iter_unpack('<I',raw['locators']))
        assert set(freq)==set(range(len(ps)))
        counts=Counter()
        for i,p in enumerate(ps):
            w=p['hosts'];assert p['id']==i and w==weight*freq[i] and 0<=p['action']<m['actions']
            ms=p['maximal_statuses'];assert len(ms)==len(p['maxima'])
            assert all(s in ('yes','no','unknown') for s in ms)
            for s,c in Counter(ms).items():counts['maximal'+s.title()]+=w*c
            if p['coherenceComplete']:
                assert 'unknown' not in ms and 'unknown' not in p.get('coherence',[])
                counts['coherenceHosts']+=w
            if p['obstaclesComplete']:
                counts['obstacleHosts']+=w;counts['obstacleOrbits']+=w*len(p['obstacles'])
            for s,c in Counter(p.get('coherence',[])).items():
                assert s in ('yes','no','unknown')
                counts['positive'+s.title()]+=w*c
            if 'coherence' in p:assert len(p['coherence'])==len(p['positive'])
        for key in ('obstacleHosts','obstacleOrbits','coherenceHosts','maximalYes','maximalNo','maximalUnknown','positiveYes','positiveNo','positiveUnknown'):
            assert counts[key]==m[key],(n,key,counts[key],m[key])
        assert m['maximalYes']+m['maximalNo']+m['maximalUnknown']==old['maximal_orbits']
        assert m['coherenceComplete']==(m['coherenceHosts']==m['records'])
        assert m['obstaclesComplete']==(m['obstacleHosts']==m['records'])
        dest=site/'auxiliary'/f'order{n:02d}'
        for key in raw:
            name=m[key]['file'];shutil.copyfile(parent/name,dest/name)
        old['shared_profiles']=m;spec['auxiliary']=old
assert seen==set(range(1,28)),seen
write(registry_path,registry);write(aux_path,aux)
for f in ('shared-profile-reader.mjs','auxiliary-reader.mjs','coverage-auxiliary.mjs'):
    shutil.copyfile(Path('webapp')/f,site/f)
def patch(name,before,after):
    p=site/name;s=p.read_text();assert s.count(before)==1,(name,before);p.write_text(s.replace(before,after))
patch('compact-browse.mjs','auxiliary-reader.mjs?v=auxiliary-1','auxiliary-reader.mjs?v=shared-profiles-1')
patch('worker.mjs',"import {openCompactOrder} from './compact-browse.mjs?v=auxiliary-2';","import {openCompactOrder} from './compact-browse.mjs?v=shared-profiles-1';\nimport {savedCoherence} from './shared-profile-reader.mjs';")
patch('worker.mjs',"  if(!reader)throw Error('Missing compact order');","  if(!reader)throw Error('Missing compact order');\n  if(d.coherence!=='all'&&reader.enableSharedCoherence)await reader.enableSharedCoherence();")
patch('worker.mjs',"        const status=certificate?'yes':coherent(","        const saved=savedCoherence(r,w,item.maximalCoherence);\n        const status=certificate?'yes':saved!=='unknown'?saved:coherent(")
patch('app.mjs','compact-browse.mjs?v=auxiliary-2','compact-browse.mjs?v=shared-profiles-1')
patch('app.mjs','worker.mjs?v=auxiliary-2','worker.mjs?v=shared-profiles-1')
patch('index.html','app.mjs?v=auxiliary-2','app.mjs?v=shared-profiles-1')
patch('coverage.mjs','coverage-auxiliary.mjs?v=auxiliary-1','coverage-auxiliary.mjs?v=shared-profiles-1')
patch('coverage.html','coverage.mjs?v=auxiliary-2','coverage.mjs?v=shared-profiles-1')
report=read(site/'whole-orbital-report.json')
report['auxiliaryBytes']=sum(p.stat().st_size for p in (site/'auxiliary').rglob('*') if p.is_file())
report['siteBytes']=sum(p.stat().st_size for p in site.rglob('*') if p.is_file() and p.name!='.git')
assert report['siteBytes']<800_000_000
write(site/'whole-orbital-report.json',report)
print('STAGED_SHARED_PROFILES',len(seen),sum(orders[n]['shared_profiles']['records'] for n in seen),sum(orders[n]['shared_profiles']['coherenceHosts'] for n in seen))
