#!/usr/bin/env python3
"""Archive every historical Git object not already recovered in order44's final release.
Read-only; never delete refs. The independent durable copy must be verified before retirement.
"""
import hashlib,json,os,subprocess
from pathlib import Path
from collections import Counter

def git(*a, **kw):
    return subprocess.check_output(['git',*a],**kw)
def sha(b):return hashlib.sha256(b).hexdigest()
def oid(kind,b):return hashlib.sha1(f'{kind} {len(b)}\0'.encode()+b).hexdigest()
def check(x,m):
    if not x:raise ValueError(m)
repo=os.environ['GITHUB_REPOSITORY']
check(repo=='janhubicka/EPPA-III','wrong repo')
q=json.load(open('eppa-tester/order44-history-delta-request.json'))
source=q['source'];index=q['index']
check(source=='bc6f7adde76c8badd649dce6d245014f1f66f6ae' and index=='222d0c06ddd63cd6739de99887a7811b4b752815','wrong target')
def refs():
    return dict((name,sha0) for sha0,name in (r.split('\t') for r in git('ls-remote','--refs','origin',text=True).splitlines()))
r0=refs()
check(r0['refs/heads/eppa-order44-data']==source and r0['refs/heads/eppa-order44-index-data']==index,'raw reference changed')
# Obtain the exact published inventory anonymously, not dependent on the final refs.
pub=json.load(open('eppa-tester/order44-published-release-receipt.json'))
check(pub['immutable'] and pub['id']==485487170,'release provenance')
out=Path('order44-history-delta');out.mkdir()
inv=out/'original-git-inventory.tsv'
a=pub['assets'][inv.name]
subprocess.run(['curl','-fsSL','--retry','3','--max-time','120','-o',str(inv),a['browser_download_url']],check=True)
check(inv.stat().st_size==a['size'] and sha(inv.read_bytes())==q['final_inventory_sha256']==pub['inventory_sha256'],'inventory changed')
final={}
for line in inv.read_text().splitlines():
    kind,p,h,n=line.split('\t');final[(kind,p)]=(h,int(n))
check(len(final)==9627,'inventory count')
# Fetch orphaned commit and tree history without transferring current result blobs.
git('fetch','--no-tags','--no-recurse-submodules','--filter=blob:none','origin',source,index,timeout=600)
env=dict(os.environ,GIT_NO_LAZY_FETCH='1')
hist=[]; alltrees=set(); old={}; finals=set(h for h,n in final.values())
for kind,head in [('source',source),('index',index)]:
    rows=git('rev-list','--parents',head,env=env,text=True).splitlines()
    expected=q[kind+'_history']
    check([row.split()[0] for row in rows]==[x['commit'] for x in expected],'commit order changed')
    for row,e in zip(rows,expected):
        c,*parents=row.split()
        check(parents==e['parents'] and git('show','-s','--format=%T',c,env=env,text=True).strip()==e['tree'],'history provenance changed')
        hist.append(c);alltrees.add(e['tree'])
        seen={}
        for item in git('ls-tree','-r','-t','-z',c,env=env).split(b'\0'):
            if not item:continue
            meta,p=item.split(b'\t',1);mode,typ,h=meta.decode().split();p=p.decode()
            if typ=='tree':alltrees.add(h)
            else:
                check(typ=='blob' and mode in ('100644','100755'),'unexpected tree entry')
                seen[p]=h
                if h not in finals:old[h]=p
        if c==head:
            check(seen=={p:h for (k,p),(h,n) in final.items() if k==kind},'final tree mismatch')
check(len(hist)==75,'history count')
delta={x['sha']:x for x in q['delta_blobs']}
check(set(delta)==set(old) and len(delta)==224,'historical delta changed')
git('fetch','--no-tags','--no-write-fetch-head','--no-recurse-submodules','--filter=blob:none','origin','--stdin',input='\n'.join(sorted(delta))+'\n',text=True,timeout=600)
# Store exact raw object payloads; final blobs are represented by the existing immutable inventory.
objects=out/'objects';objects.mkdir();meta=[]
for kind,ids in [('commit',set(hist)),('tree',alltrees),('blob',set(delta))]:
    for h in sorted(ids):
        b=git('cat-file',kind,h,env=env)
        check(oid(kind,b)==h,'object hash '+h)
        if kind=='blob':check(len(b)==delta[h]['size'],'blob size '+h)
        p=objects/h;p.write_bytes(b)
        meta.append(dict(oid=h,kind=kind,bytes=len(b),sha256=sha(b)))
check(sum(x['bytes'] for x in meta if x['kind']=='blob')==q['delta_bytes'],'historical byte count')
(out/'history.json').write_text(json.dumps(q,indent=2)+'\n')
(out/'objects.json').write_text(json.dumps(meta,indent=2)+'\n')
# Check even objects and parent links independently after package assembly.
for m in meta:
    b=(objects/m['oid']).read_bytes()
    check(len(b)==m['bytes'] and sha(b)==m['sha256'] and oid(m['kind'],b)==m['oid'],'package object validation')
# Read-only ancestry audit of all advertised refs, excluding the two exact
# retiring branches. A tree:0 fetch transfers commit objects, not data blobs.
# A separate repository ensures no shallow boundary from the runner checkout.
targets={'refs/heads/eppa-order44-data','refs/heads/eppa-order44-index-data'}
retained={k:v for k,v in r0.items() if k not in targets}
rdir=Path('/tmp/order44-ref-audit.git')
git('init','--bare',str(rdir))
url=git('remote','get-url','origin',text=True).strip()
def rg(*a,**kw):return git('-C',str(rdir),*a,**kw)
# Fetch distinct advertised object ids with no ref created in the remote repository.
rg('remote','add','origin',url)
rg('fetch','--no-tags','--no-recurse-submodules','--filter=tree:0','origin','--stdin',input='\n'.join(sorted(set(retained.values())))+'\n',text=True,timeout=600)
commits=set()
for v in sorted(set(retained.values())):
    commits.add(rg('rev-parse',v+'^{commit}',text=True).strip())
reachable=set(rg('rev-list','--stdin',input='\n'.join(sorted(commits))+'\n',text=True,timeout=180).splitlines())
intersect=sorted(set(hist)&reachable)
# A newly created ref must be rechecked at the actual retirement step.
r1=refs()
receipt=dict(schema='eppa-order44-historical-delta-audit-v1',source=source,index=index,history_objects=len(meta),commits=len(hist),trees=len(alltrees),delta_blobs=len(delta),delta_bytes=q['delta_bytes'],final_inventory_sha256=sha(inv.read_bytes()),objects_manifest_sha256=sha((out/'objects.json').read_bytes()),history_manifest_sha256=sha((out/'history.json').read_bytes()),retained_ref_count=len(retained),retained_ref_tips=len(set(retained.values())),reachable_history_commits=intersect,ref_snapshot_stable=r0==r1,retained_refs=retained,retirement_performed=False)
(out/'audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('ORDER44_HISTORY_DELTA_AUDITED',len(meta),len(delta),q['delta_bytes'],'reachable historical commits',len(intersect),'refs stable',r0==r1,flush=True)
