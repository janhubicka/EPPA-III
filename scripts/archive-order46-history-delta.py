#!/usr/bin/env python3
"""Archive every historical Git object not already recovered in order46's final release.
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
q=json.load(open('eppa-tester/order46-history-delta-request.json'))
source=q['source'];index=q['index']
check(source=='88f43f90d5e1732a1805324aa2bfd94fc4c94685' and index=='5b3bb5a9a5123fe30e302f7b492c4d39587c76cf','wrong target')
def refs():
    return dict((name,sha0) for sha0,name in (r.split('\t') for r in git('ls-remote','--refs','origin',text=True).splitlines()))
r0=refs()
check(r0['refs/heads/eppa-order46-data']==source and r0['refs/heads/eppa-order46-index-data']==index,'raw reference changed')
# Require the completed publication/restoration and independent backup chain.
# The historical workflow does not modify any refs, including Pages.
check(q["schema"]=="eppa-order46-history-delta-v1" and q["retirement_authorized"] is False,"request schema")
pubpath=Path("eppa-tester/order46-published-audits/publication-receipt.json")
pub=json.loads(pubpath.read_bytes())
check(sha(pubpath.read_bytes())=="cea68876aeff0899102331aae04b353ced87ac879b8180d29272ca73d3c6ecb5","publication receipt digest")
check(pub['immutable'] and pub['id']==492207374,"release provenance")
def api(p):
    return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
for status in ('queued','in_progress','waiting','requested','pending'):
    a=api('actions/runs?status='+status+'&per_page=100')
    check(a['total_count']<=100 and not any(x['id']!=int(os.environ['GITHUB_RUN_ID']) for x in a['workflow_runs']),'Other job active; defer history archive')
rel=api('releases/492207374')
check(rel['immutable'] and not rel['draft'] and rel['tag_name']=='order46-exact-recovery-v1','immutable release')
assets=api('releases/492207374/assets?per_page=100')
check(len(assets)==37==len(pub['assets']),"asset count")
check(all(all(x[k]==pub['assets'][x['name']][k] for k in ('id','size','digest','browser_download_url')) for x in assets),'release assets changed')
siteq=json.load(open('eppa-tester/order46-site-release-request.json'))
drive_recheck=Path(siteq['drive_recheck'])
check(sha(drive_recheck.read_bytes())==siteq['drive_recheck_sha256']=='fb042c550fc1dc11da80b7d156d02e078f7e357be09853ea1be17e24047d99a3','Drive storage recheck digest')
dr=json.loads(drive_recheck.read_bytes())
check(dr['release_id']==492207374 and dr['all_sha256_size_parent_match'] and dr['independent_post_transfer_restore_receipts']==32 and len(dr['files'])==151 and all(x['retrieved'] for x in dr['files']) and sum(x['size'] for x in dr['files'])==dr['bytes']==1582804420,'Drive checked storage')
check(len(siteq['restoration_receipts'])==8,'receipt chain count')
end=pairs=shards=0
for r in siteq['restoration_receipts']:
    p=Path(r['path']);check(sha(p.read_bytes())==r['sha256'],'restore receipt digest')
    a=json.loads(p.read_bytes())
    check(a['release_id']==492207374 and a['manifest_sha256']==pub['manifest_sha256'] and a['first_batch']==end,'restore chain')
    run=api('actions/runs/'+str(r['run']))
    check(run['name']=='Independently restore immutable order 46 archive' and run['status']=='completed' and run['conclusion']=='success','restore run')
    for part in a['parts']:
        check(part['batch']==end and pub['assets'][f'order46-recovery-part-{end:04d}.zip']['digest']=='sha256:'+part['zip_sha256'],'restore batch')
        check(all(part[k] is True for k in ('exact_packed','exact_raw','exact_metadata','complements_checked','unique_graph_labels','unique_canonical_labels')),'restore batch flags')
        state=Path(f'eppa-tester/order46-published-audits/state-{end:04d}.txt')
        check(sha(state.read_bytes())==part['state_sha256'],'restore state')
        end+=1; pairs+=part['pairs']; shards+=part['shards']
    check((end,pairs,shards)==(a['stop_batch'],a['pairs'],a['shards']),'restore counts')
check(end==32 and a['complete'] and pairs==17166900 and shards==4206 and a['prefix_bytes']==83279776977 and a['prefix_sha256']=='fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582','incomplete published restore')
# Require the exact final Drive receipt and all independently verified transfers.
prev=None
for i in range(32):
    f=Path(f'eppa-tester/order46-recovery-receipts/part-{i:04d}.json')
    r=json.loads(f.read_bytes())
    spec=pub['assets'][f'order46-recovery-part-{i:04d}.zip']
    check(r['batch']==i and r['source']==source and r['index']==index,'Drive checkpoint')
    check(r['independent_post_transfer_restore']=='passed' and r['zip_sha256']==r['drive_retrieval_sha256']==spec['digest'].removeprefix('sha256:') and r['zip_bytes']==spec['size'],'Drive retrieval')
    check(r['independent_restore']['original_git_objects_verified'],'Drive restoration')
    if prev:
        check(r['previous_receipt_sha256']==prev[0] and r['previous_state_sha256']==prev[1] and r['independent_restore']['unique_canonical_labels_across_verified_prefix'],'Drive chain')
    prev=(sha(f.read_bytes()),r['state_sha256'])
check(r['complete_prepared_backup'] and prev[0]==siteq['final_drive_receipt_sha256']=='498a7f22125ad1fc64e33ddf7de4489a6417aa4c14c9dcb1f9c8054610e055ed','Drive complete')
# Exact live deployment must also have succeeded.
site_run=api('actions/runs/'+str(q['site_run']))
deploy_run=api('actions/runs/'+str(q['deployment_run']))
check(site_run['name']=='Publish independently verified order 46 orbital catalogue' and site_run['status']=='completed' and site_run['conclusion']=='success','site run')
check(deploy_run['name']=='Publish EPPA explorer to GitHub Pages' and deploy_run['status']=='completed' and deploy_run['conclusion']=='success','deployment run')
check(r0['refs/heads/gh-pages']==q['pages'],'Pages head changed')
registry=json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/contents/compact-catalogue/index.json?ref={q["pages"]}','-H','Accept: application/vnd.github.raw+json']))
live=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','90','https://janhubicka.github.io/EPPA-III/compact-catalogue/index.json'])
check(sha(live)==q['live_registry_sha256'] and json.loads(live)==registry and set(registry['orders'])=={str(n) for n in range(1,48)},'live registry mismatch')
manifest=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','90','https://janhubicka.github.io/EPPA-III/compact-catalogue/order46/manifest.json'])
check(sha(manifest)==q['live_manifest_sha256'],'live manifest bytes')
m=json.loads(manifest)
check(m['source_commit']==source and m['source_sha256']=='fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582' and m['records']==34333800 and m['groups']==17166900 and m['exact_recovery_manifest_sha256']==pub['manifest_sha256'],'live manifest provenance')
check(registry['orders']['46']['source_commit']==source and registry['orders']['46']['records']==34333800,'live order46 mismatch')
out=Path('order46-history-delta');out.mkdir()
final={}
for kind,root,count in (('source','order46',4230),('index','order46-index',4229)):
    inv=out/(kind+'-inventory.tsv');asset=pub['assets'][inv.name]
    subprocess.run(['curl','-fsSL','--retry','3','--max-time','120','-o',str(inv),asset['browser_download_url']],check=True)
    check(inv.stat().st_size==asset['size'] and sha(inv.read_bytes())==q[kind+'_inventory_sha256']==asset['digest'].removeprefix('sha256:'),'inventory changed')
    rows=inv.read_text().splitlines();check(len(rows)==count,'inventory count')
    for line in rows:
        p,h,n=line.split('\t');final[(kind,root+'/'+p)]=(h,int(n))
check(len(final)==8459,'inventory count')
check(sum(n for (k,_),(h,n) in final.items() if k=='source')==11171615514,'source size')
check(sum(n for (k,_),(h,n) in final.items() if k=='index')==4516362449,'index size')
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
check(len(hist)==72 and len(set(hist))==72 and len(alltrees)==249,'history/tree count')
delta={x['sha']:x for x in q['delta_blobs']}
check(set(delta)==set(old) and len(delta)==212 and q['delta_bytes']==132371169,'historical delta changed')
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
check(sum(x['bytes'] for x in meta if x['kind']=='blob')==q['delta_bytes'] and len(meta)==533,'historical byte/object count')
(out/'history.json').write_text(json.dumps(q,indent=2)+'\n')
(out/'objects.json').write_text(json.dumps(meta,indent=2)+'\n')
# Check even objects and parent links independently after package assembly.
for m in meta:
    b=(objects/m['oid']).read_bytes()
    check(len(b)==m['bytes'] and sha(b)==m['sha256'] and oid(m['kind'],b)==m['oid'],'package object validation')
# Read-only ancestry audit of all advertised refs, excluding the two exact
# retiring branches. A tree:0 fetch transfers commit objects, not data blobs.
# A separate repository ensures no shallow boundary from the runner checkout.
targets={'refs/heads/eppa-order46-data','refs/heads/eppa-order46-index-data'}
retained={k:v for k,v in r0.items() if k not in targets}
rdir=Path('/tmp/order46-ref-audit.git')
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
receipt=dict(schema='eppa-order46-historical-delta-audit-v1',source=source,index=index,history_objects=len(meta),commits=len(hist),trees=len(alltrees),delta_blobs=len(delta),delta_bytes=q['delta_bytes'],source_inventory_sha256=q['source_inventory_sha256'],index_inventory_sha256=q['index_inventory_sha256'],site_run=q['site_run'],deployment_run=q['deployment_run'],objects_manifest_sha256=sha((out/'objects.json').read_bytes()),history_manifest_sha256=sha((out/'history.json').read_bytes()),retained_ref_count=len(retained),retained_ref_tips=len(set(retained.values())),reachable_history_commits=intersect,ref_snapshot_stable=r0==r1,retained_refs=retained,retirement_performed=False,live_registry_sha256=q['live_registry_sha256'],live_manifest_sha256=q['live_manifest_sha256'],pages=q['pages'],repository_reported_kb_before_retirement=q['repository_reported_kb_before_retirement'])
(out/'audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('ORDER46_HISTORY_DELTA_AUDITED',len(meta),len(delta),q['delta_bytes'],'reachable historical commits',len(intersect),'refs stable',r0==r1,flush=True)
