#!/usr/bin/env python3
"""Stage only the independently audited semantic view; never replace old orders."""
import json,shutil,gzip,hashlib,sys
from pathlib import Path
site,src,base=Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3]
assert len(base)==40
def read(p):return json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
def size(p):return sum(f.stat().st_size for f in p.rglob('*') if f.is_file() and '.git' not in f.parts)
root=site/'compact-catalogue'
reg=read(root/'index.json');report=read(root/'report.json');ext=read(site/'large-ordinary.json')
meta=read(site/'site-meta.json');whole=read(site/'whole-orbital-report.json')
m=read(src/'manifest.json');a=read(src/'independent-audit.json');n=49
assert m['schema']=='eppa-orbital-recipes-v2' and m['scope']=='complete-semantic' and m['order']==n
assert (m['groups'],m['records'],m['singletons'])==(408410,816730,90)
assert a['groups']==m['groups'] and a['records']==m['records'] and a['singletons']==90
assert all(a[k] is True for k in ('allSourceOrdinalsUnique','allLabelsAndSelectionsVerified','allComplementOrientationsVerified','allBrowseCoreFactsVerified'))
assert hashlib.sha256((src/'manifest.json').read_bytes()).hexdigest()==a['manifestSha256']
assert m['source_release']==507395189 and m['source_sha256']=='f9a76a2e0b98f65391c84fc4560fccff08e7abbbae6bfa21ed930bc829c509d5'
assert str(n) not in reg['orders'] and not (root/'order49').exists()
assert not any(x['order']==n for x in ext['orders']+report['orders'])
for spec in [m['dictionary'],m['browse'],m['groupKinds'],m['sourceOrdinals'],*m['chunks']]:
 f=src/spec['file'];assert f.resolve().is_relative_to(src.resolve()) and f.is_file()
 z=f.read_bytes();raw=gzip.decompress(z)
 assert len(z)==spec['packedBytes'] and hashlib.sha256(z).hexdigest()==spec['packedSha256']
 assert len(raw)==spec['bytes'] and hashlib.sha256(raw).hexdigest()==spec['sha256']
browse=gzip.decompress((src/m['browse']['file']).read_bytes())
assert len(browse)==5*m['records']
both=sum(bool(browse[i+2]&2) and bool(browse[i+2]&4) for i in range(0,len(browse),5))
dest=root/'order49';shutil.copytree(src,dest)
# The independently audited original manifest is preserved verbatim. Add only
# source provenance to the public wrapper required by the existing registry.
source_commit='9af72b1e7bd18dc608475c0f2aa0ddf68bef0131'
shutil.copyfile(dest/'manifest.json',dest/'audited-manifest.json')
m['source_commit']=source_commit
(dest/'manifest.json').write_text(json.dumps(m,separators=(',',':'))+'\n')
reg['orders']['49']={'order':49,'records':m['records'],'source_sha256':m['source_sha256'],'source_commit':m['source_commit'],'file':'order49/manifest.json','scope':'ordinary-eppa-complete','format':'orbital-v1','exactLookup':'wasm-v1'}
ext['orders'].append(dict(order=49,hosts=m['records'],complete=True,scope='ordinary-eppa-complete',sha256=m['source_sha256'],source_commit=m['source_commit'],both_connected=both,classification='unavailable',obstacles='unavailable'))
report['orders'].append(dict(order=49,graphs=m['records'],scope='ordinary-eppa-complete',source_commit=m['source_commit'],format='orbital-v1',archiveBytes=size(dest)))
assert whole['records']==sum(x['records'] for x in reg['orders'].values())-m['records']
whole['records']+=m['records'];whole['orders']+=1;whole['newArchiveBytes']+=size(dest)
whole['changes'].append(dict(order=49,format='orbital-v1',before=0,after=size(dest),graphs=m['records'],audit=a))
meta['orbital_orders']=sorted(meta['orbital_orders']+[49]);meta['order49_commit']=m['source_commit'];meta['order49_archive_release']=m['source_release'];meta['order49_orbital_audit']=a['manifestSha256'];meta['order49_previous_pages']=base
write(root/'index.json',reg);write(root/'report.json',report);write(site/'large-ordinary.json',ext);write(site/'site-meta.json',meta)
whole['siteBytes']=size(site);assert whole['siteBytes']<800_000_000
write(site/'whole-orbital-report.json',whole)
print('STAGED_ORDER49',m['records'],both,size(dest),whole['siteBytes'])
