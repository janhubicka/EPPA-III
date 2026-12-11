#!/usr/bin/env python3
"""Publish only complete, source-identified per-order profile checkpoints.

An order can have unresolved mathematical tests even though its profile
checkpoint is complete. Preserve these unknowns in the manifest.
"""
import gzip,hashlib,json,shutil,struct,sys
from collections import Counter
from pathlib import Path
site,certificate,*artifacts=map(Path,sys.argv[1:])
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
        assert 'shared_profiles' not in old and 'coherence_certificate' not in old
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
        # Coherence lookups should not decompress hundreds of MB of obstacle
        # pattern JSON. Retain the complete payload for reproducible analysis
        # and separately project the exact marked maximal status table.
        projection={k:data[k] for k in ('schema','order','source_sha256','archive_manifest_sha256','semantic')}
        projection['actions']=[{k:a[k] for k in ('n','gs','mode')} for a in data['actions']]
        projection['profiles']=[{k:p[k] for k in ('id','action','maxima','maximal_statuses')} for p in ps]
        b=json.dumps(projection,separators=(',',':')).encode()+b'\n'
        packed=gzip.compress(b,compresslevel=9,mtime=0);name='coherence-statuses.json.gz'
        (dest/name).write_bytes(packed)
        old['shared_profiles']={**m,'coherence_payload':{'file':name,'bytes':len(b),'packedBytes':len(packed),'sha256':sha(b)}}
        spec['auxiliary']=old
        print('STAGED_PROFILE',n,m['records'],m['coherenceHosts'],len(b),len(packed),flush=True)

assert seen=={28,29,30,31,33,35,37,39},seen
certs=read(certificate)
assert {c['order'] for c in certs}=={43,47}
for c in certs:
    n=c['order'];old=orders[n];spec=registry['orders'][str(n)]
    assert spec['auxiliary']==old and 'shared_profiles' not in old and 'coherence_certificate' not in old
    for k in ('order','records','source_sha256','archive_manifest_sha256'):
        assert c[k]==old[k]
    assert sha((site/'compact-catalogue'/spec['file']).read_bytes())==c['archive_manifest_sha256']
    assert c['maximalYes']==old['maximal_orbits'] and c['maximalNo']==c['maximalUnknown']==0 and c['coherenceComplete'] and c['allPositiveCoherent']
    assert sum(a['hosts'] for a in c['actions'])==c['records']
    old['coherence_certificate']=c;spec['auxiliary']=old
write(registry_path,registry);write(aux_path,aux)
for f in ('shared-profile-reader.mjs','auxiliary-reader.mjs','coverage-auxiliary.mjs','coherence-action-certificate.mjs'):
    shutil.copyfile(Path('webapp')/f,site/f)
def patch(name,before,after):
    p=site/name;s=p.read_text();assert s.count(before)==1,(name,before);p.write_text(s.replace(before,after))
# Keep the production UI unchanged apart from the verified coherence filters.
src=Path('webapp/compact-browse.mjs').read_text()
assert src.count('auxiliary-reader.mjs?v=auxiliary-1')==1
(site/'compact-browse.mjs').write_text(src.replace('auxiliary-reader.mjs?v=auxiliary-1','auxiliary-reader.mjs?v=shared-profiles-2'))
patch('worker.mjs',"  if(d.coherence!=='all'&&reader.enableSharedCoherence)await reader.enableSharedCoherence();","""  if(d.coherence==='no'&&reader.allSelectionsCoherent){
    const count=reader.manifest.records;
    yield {items:[],part:1,total:1,skipped:count,counts:{negative:count,excluded:0,unknown:0}};return;
  }
  if(d.coherence!=='all'&&reader.enableSharedCoherence)await reader.enableSharedCoherence();""")
for name in ('worker.mjs','app.mjs','index.html','coverage.mjs','coverage.html'):
    p=site/name;s=p.read_text();assert 'shared-profiles-1' in s;p.write_text(s.replace('shared-profiles-1','shared-profiles-2'))
report=read(site/'whole-orbital-report.json')
report['auxiliaryBytes']=sum(p.stat().st_size for p in (site/'auxiliary').rglob('*') if p.is_file())
report['siteBytes']=sum(p.stat().st_size for p in site.rglob('*') if p.is_file() and p.name!='.git')
assert report['siteBytes']<800_000_000
write(site/'whole-orbital-report.json',report)
print('STAGED_COHERENCE_EXPANSION',sorted(seen),[c['order'] for c in certs])
