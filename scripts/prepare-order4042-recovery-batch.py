#!/usr/bin/env python3
"""Prepare one bounded, lossless order-40/42 recovery package.
Read-only with respect to source/index/Pages refs. Never publishes or retires refs.
"""
import gzip,hashlib,importlib,json,os,re,shutil,subprocess,sys,zipfile
from pathlib import Path
R=importlib.import_module('restore-order44-pilot')

def check(x,m):
    if not x: raise ValueError(m)
def sha(b): return hashlib.sha256(b).hexdigest()
def oid(b): return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def load(p): return json.loads(Path(p).read_text())
def dump(p,x): Path(p).write_text(json.dumps(x,indent=2)+'\n')
def run(*a,timeout=1500): subprocess.run(a,check=True,timeout=timeout)
def ref(name):
    out=subprocess.check_output(['git','ls-remote','--heads','origin','refs/heads/'+name],text=True).strip()
    return out.split()[0] if out else None
def inventory(path):
    rows={}
    for line in Path(path).read_text().splitlines():
        p,h,n=line.split('\t');check(p not in rows,'duplicate inventory path');rows[p]=(h,int(n))
    return rows

def preflight(q):
    check(os.environ['GITHUB_REPOSITORY']=='janhubicka/EPPA-III','wrong repository')
    check(q['schema']=='eppa-order4042-recovery-batch-v1' and q['order'] in (40,42),'wrong request')
    n=q['order']; check(q['batch']>=0 and q['first_shard']>=0 and q['retirement_authorized'] is False,'unsafe request')
    check(q['source']==ref(f'eppa-order{n}-data') and q['index']==ref(f'eppa-order{n}-index-data'),'checkpoint changed')
    check(q['pages']==ref('gh-pages'),'Pages changed')
    active=[];current=int(os.environ['GITHUB_RUN_ID']);repo=os.environ['GITHUB_REPOSITORY']
    for status in ('queued','in_progress','waiting','requested','pending'):
        data=R.api(repo,'actions/runs?status='+status+'&per_page=100');check(data['total_count']<=100,'active runs truncated')
        for r in data['workflow_runs']:
            if r['id']==current: continue
            name=(r.get('name') or '').lower()
            if any(s in name for s in ('order 40','order-40','order40','order 42','order-42','order42','order 46','order-46','order46','publish','pages','retire','recovery')):
                active.append([r['id'],r['name'],status])
    check(not active,active)
    check(shutil.disk_usage('.').free>8_000_000_000,'insufficient disk')

def materialize(q,root):
    n=q['order'];base=Path(q['inventory_root'])
    src=inventory(base/'source-inventory.tsv');idx=inventory(base/'index-inventory.tsv')
    check(sha((base/'source-inventory.tsv').read_bytes())==q['source_inventory_sha256'],'source inventory changed')
    check(sha((base/'index-inventory.tsv').read_bytes())==q['index_inventory_sha256'],'index inventory changed')
    srct=R.tree(os.environ['GITHUB_REPOSITORY'],q['source']); idxt=R.tree(os.environ['GITHUB_REPOSITORY'],q['index'])
    check({p.removeprefix(f'order{n}/'):v for p,v in srct.items()}==src,'source tree/inventory mismatch')
    check({p.removeprefix(f'order{n}-index/'):v for p,v in idxt.items()}==idx,'index tree/inventory mismatch')
    raw=sorted(p for p in src if p.endswith('.jsonl.gz'));indexed=set(p for p in idx if p.endswith('.jsonl.gz'))
    selected=q['selected_shards'];check(selected==raw[q['first_shard']:q['first_shard']+len(selected)],'noncontiguous source partition')
    check(len(selected)==len(set(selected)) and len(selected)<=128,'bad bounded shard set')
    indexed_selected=[p for p in selected if p in indexed];legacy=[p for p in selected if p not in indexed]
    check(legacy==q['legacy_shards'],'legacy classification changed')
    needed_src=set(selected)|{'summary.json'}|{p.split('/')[0]+'/summary.json' for p in selected}
    needed_idx=set(indexed_selected)|{p.split('/')[0]+'/manifest.json' for p in indexed_selected}
    files=[]
    for p in sorted(needed_src): files.append((root/'source'/p,*src[p]))
    for p in sorted(needed_idx): files.append((root/'index'/p,*idx[p]))
    check(sum(z for _,_,z in files)<=400_000_000,'batch transfer cap')
    R.restore(files)
    s=load(root/'source/summary.json')
    check(s['order']==n and s['complete'] and s['source_graphs']==s['complete_graphs']==q['source_graphs'],'source summary')
    check(s['source_pairs']==s['complete_pairs']==q['source_pairs'],'source coverage')
    check(s['source_archive_sha256']==q['source_archive_sha256'] and s['archive_md5']==q['source_archive_md5'],'source certificate')
    check(all(x['complete'] and x['complete_pairs']==x['source_pairs'] for x in s['strata']),'incomplete stratum')
    return src,idx,indexed_selected,legacy

def legacy_package(q,root,src,legacy):
    report=[];out=root/'legacy-original'
    for p in legacy:
        b=(root/'source'/p).read_bytes();raw=gzip.decompress(b);rows=[json.loads(x) for x in raw.splitlines()]
        check(rows and len(rows)%2==0 and raw.endswith(b'\n'),'legacy JSONL')
        by={x['host_graph6']:x for x in rows};check(len(by)==len(rows),'duplicate legacy labels')
        for x in rows:
            y=by.get(x['complement_graph6']);check(y and y['complement_graph6']==x['host_graph6'],'legacy complement')
            check(x['computed_from']==y['computed_from'] and x['edges']+y['edges']==q['order']*(q['order']-1)//2,'legacy transport')
        target=out/p;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
        report.append(dict(path=p,pairs=len(rows)//2,packed_bytes=len(b),packed_sha256=sha(b),raw_bytes=len(raw),raw_sha256=sha(raw),git_oid=oid(b)))
    metadata=[]
    for p in sorted(({'summary.json'}|{x.split('/')[0]+'/summary.json' for x in legacy}) if legacy else set()):
        b=(root/'source'/p).read_bytes();target=out/p;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
        metadata.append(dict(path=p,bytes=len(b),sha256=sha(b),git_oid=oid(b)))
    dump(root/'legacy-report.json',dict(shards=report,metadata=metadata))
    return dict(shards=report,metadata=metadata)

def indexed_package(q,root,indexed):
    if not indexed:
        dump(root/'indexed-report.json',dict(shards=0,pairs=0));return 0
    # Pair builder must see only indexed selected degrees.
    src=root/'indexed-source';idx=root/'indexed-index';src.mkdir();idx.mkdir()
    shutil.copy2(root/'source/summary.json',src/'summary.json')
    for p in indexed:
        for a,b in [(root/'source'/p,src/p),(root/'index'/p,idx/p)]:b.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(a,b)
        d=p.split('/')[0]
        for a,b in [(root/'source'/d/'summary.json',src/d/'summary.json'),(root/'index'/d/'manifest.json',idx/d/'manifest.json')]:
            if not b.exists(): shutil.copy2(a,b)
    native=str(Path('eppa-tester/graph-index').resolve());action=str(Path('eppa-tester/action-index').resolve())
    frozen='/tmp/eppa4042-frozen/eppa-tester/graph-index';node=['node','--max-old-space-size=6144']
    run(*node,'scripts/build_pair_archive.mjs','build',str(src),str(root/'pair'),native,q['source'],'sample')
    run(*node,'scripts/build_pair_archive.mjs','restore',str(root/'pair'),str(root/'pair-restored'))
    for p in indexed:check(gzip.decompress((src/p).read_bytes())==gzip.decompress((root/'pair-restored'/p).read_bytes()),'pair restore '+p)
    run(*node,'scripts/build_orbital_archive.mjs',str(root/'pair'),str(root/'orbital'),action,'sample')
    run(*node,'scripts/audit-orbital-migration.mjs',str(root/'pair'),str(root/'orbital'),action,str(root/'orbital-audit.json'),'/tmp/graph-set-index')
    rq=dict(q);rq['selected_shards']=indexed;dump(root/'codec-request.json',rq)
    run(*node,'scripts/order4042-recovery-codec.mjs','build',str(root/'orbital'),str(src),str(idx),str(root/'recovery'),frozen,action,str(root/'codec-request.json'))
    run(*node,'scripts/order4042-recovery-codec.mjs','restore',str(root/'orbital'),str(root/'recovery'),str(root/'restored'),frozen)
    m=load(root/'recovery/manifest.json');a=load(root/'orbital-audit.json')
    check(m['source']==q['source'] and m['index']==q['index'] and len(m['specs'])==len(indexed),'codec binding')
    check(a['verifiedBothOrientations'] and a['allFiveIndexBytesEqual'] and a['allSourceOrdinalsUnique'],'orbital audit')
    for p in indexed:
        for old,part in [(src,'results'),(idx,'index')]:
            x=(old/p).read_bytes();y=(root/'restored'/part/p).read_bytes();check(x==y and gzip.decompress(x)==gzip.decompress(y),'exact restore '+p)
    for rel,v in m['metadata'].items():
        part,p=rel.split('/',1);old=src if part=='results' else idx
        b=(root/'restored'/rel).read_bytes();check(b==(old/p).read_bytes() and sha(b)==v['sha256'],'metadata '+rel)
    dump(root/'indexed-report.json',dict(shards=len(indexed),pairs=m['pairs'],byte_exact_raw=True,byte_exact_packed=True,byte_exact_metadata=True,orbital_audit=a))
    return m['pairs']

def package(q,root,src,idx,indexed,legacy,legacy_report,pairs):
    pkg=Path('recovery-package');pkg.mkdir()
    for name in ('orbital','recovery','legacy-original'):
        p=root/name
        if p.exists():shutil.copytree(p,pkg/name)
    for name in ('legacy-report.json','indexed-report.json','orbital-audit.json','codec-request.json'):
        p=root/name
        if p.exists():shutil.copy2(p,pkg/name)
    shutil.copy2('eppa-tester/order4042-recovery-batch-request.json',pkg/'request.json')
    (pkg/'scripts').mkdir();(pkg/'webapp').mkdir()
    for p in ('scripts/order4042-recovery-codec.mjs','scripts/orbital-normalizer.mjs'):
        shutil.copy2(p,pkg/'scripts'/Path(p).name)
    for p in ('orbital-recipes.mjs','compact-catalogue-reader.mjs','compact-catalogue.mjs','compact-primitive.mjs','compact-pairs.mjs','orbital-labelled.mjs','core.mjs'):
        shutil.copy2('webapp/'+p,pkg/'webapp'/p)
    shutil.copy2('/tmp/eppa4042-frozen/eppa-tester/graph-index',pkg/'graph-index')
    # Include the exact runtime dependencies of the frozen restorer, as in
    # order44. Never silently omit a missing transitive native library.
    dep=subprocess.check_output(['ldd',str(pkg/'graph-index')],text=True)
    check('not found' not in dep,'unresolved restorer library')
    (pkg/'native-dependencies.txt').write_text(dep)
    libdir=pkg/'native-lib';libdir.mkdir()
    for line in dep.splitlines():
        fields=line.split()
        if fields and fields[0].startswith(('libnauty','libcliquer')):
            check(len(fields)>=3 and fields[1]=='=>' and Path(fields[2]).is_file(),'native dependency path')
            shutil.copy2(fields[2],libdir/fields[0])
    check(any(p.name.startswith('libnauty') for p in libdir.iterdir()),'missing nauty runtime')
    check(any(p.name.startswith('libcliquer') for p in libdir.iterdir()),'missing cliquer runtime')
    with (pkg/'runtime.txt').open('w') as f:
        subprocess.run(['python3','-c','import sys,zlib; print(sys.version,zlib.ZLIB_VERSION,zlib.ZLIB_RUNTIME_VERSION)'],stdout=f,check=True)
        subprocess.run(['node','--version'],stdout=f,check=True)
    with open(pkg/'frozen-source.tar.gz','wb') as f:subprocess.run("git archive 1d2b46c74aae8343dac3fc66bebd38a9e78d2cba eppa-tester | gzip -n",shell=True,stdout=f,check=True)
    (pkg/'RESTORE.txt').write_text('Verify SHA256SUMS and frozen-source.tar.gz against frozen solver commit. Restore indexed shards on matching Ubuntu 24.04 / Node 22 / Python zlib 1.3: chmod +x graph-index; LD_LIBRARY_PATH=$PWD/native-lib node scripts/order4042-recovery-codec.mjs restore orbital recovery OUTPUT ./graph-index. Verify the embedded raw and packed digests and every original Git object. Legacy-original files are exact packed Git blobs; verify Git OID, packed SHA256, raw SHA256, labels, complement transport and metadata from the manifest.\n')
    sums=[]
    for p in sorted(x for x in pkg.rglob('*') if x.is_file()):sums.append(f"{sha(p.read_bytes())}  {p.relative_to(pkg)}\n")
    (pkg/'SHA256SUMS').write_text(''.join(sums))
    report=dict(schema='eppa-order4042-recovery-batch-receipt-v1',order=q['order'],batch=q['batch'],first_shard=q['first_shard'],shards=len(q['selected_shards']),indexed_shards=len(indexed),legacy_shards=len(legacy),pairs=pairs+sum(x['pairs'] for x in legacy_report['shards']),source=q['source'],index=q['index'],source_inventory_sha256=q['source_inventory_sha256'],index_inventory_sha256=q['index_inventory_sha256'],package_manifest_sha256=sha((pkg/'SHA256SUMS').read_bytes()),exact_raw=True,exact_packed=True,exact_metadata=True,complements_checked=True,published=False,retirement_authorized=False)
    dump('batch-receipt.json',report);print('ORDER4042_RECOVERY_BATCH_READY',json.dumps(report,sort_keys=True),flush=True)

q=load('eppa-tester/order4042-recovery-batch-request.json');preflight(q);root=Path('order4042-batch');root.mkdir()
src,idx,indexed,legacy=materialize(q,root);lr=legacy_package(q,root,src,legacy);pairs=indexed_package(q,root,indexed);package(q,root,src,idx,indexed,legacy,lr,pairs)
