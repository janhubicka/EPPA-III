#!/usr/bin/env python3
"""Independent, pinned inventory audit for one retrieved 40/42 recovery part.

Run the exact packaged restorer into an empty output directory first for
indexed shards. Pass the original trusted inventories, not a package-created
inventory. The original blob hashes validate even the compressed framing.
No source/index refs are accessed and no Git or Pages writes are performed.
"""
import argparse, gzip, hashlib, json, re
from pathlib import Path

def check(ok, msg):
    if not ok: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def oid(b): return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def read(p): return json.loads(p.read_bytes())
def inventory(p):
    rows={}
    for l in p.read_text().splitlines():
        path,h,n=l.split('\t')
        check(path not in rows and re.fullmatch('[a-f0-9]{40}',h) and int(n)>=0,'invalid inventory')
        rows[path]=(h,int(n))
    return rows
def audit(package, restored, receipt, source_inventory, index_inventory):
    q=read(package/'request.json')
    r=read(receipt)
    n=q['order']
    check(n in (40,42) and r['order']==n and r['batch']==q['batch'] and r['first_shard']==q['first_shard'],'request/receipt')
    check(q['source']==r['source'] and q['index']==r['index'],'checkpoint')
    check(q['source_inventory_sha256']==r['source_inventory_sha256']==sha(source_inventory.read_bytes()),'source inventory digest')
    check(q['index_inventory_sha256']==r['index_inventory_sha256']==sha(index_inventory.read_bytes()),'index inventory digest')
    sums=package/'SHA256SUMS'
    check(sha(sums.read_bytes())==r['package_manifest_sha256'],'package manifest digest')
    listed=set()
    for l in sums.read_text().splitlines():
        h,rel=l.split('  ',1)
        p=Path(rel)
        check(not p.is_absolute() and '..' not in p.parts and rel not in listed,'unsafe manifest path')
        f=package/p
        check(f.is_file() and not f.is_symlink() and sha(f.read_bytes())==h,'package hash '+rel)
        listed.add(rel)
    check(listed=={p.relative_to(package).as_posix() for p in package.rglob('*') if p.is_file() and p!=sums},'incomplete manifest')
    src,idx=inventory(source_inventory),inventory(index_inventory)
    all_shards=sorted(p for p in src if p.endswith('.jsonl.gz'))
    selected=q['selected_shards']
    check(bool(selected) and len(selected)==r['shards'] and selected==all_shards[q['first_shard']:q['first_shard']+r['shards']],'noncontiguous selected shards')
    indexed=[p for p in selected if p in idx];legacy=[p for p in selected if p not in idx]
    check(legacy==q['legacy_shards'] and len(legacy)==r['legacy_shards'] and len(indexed)==r['indexed_shards'],'index eligibility')
    expected={}
    for p in indexed:
        expected['results/'+p]=src[p]
        expected['index/'+p]=idx[p]
    if indexed:
        for p in ['summary.json']+sorted(set(p.split('/')[0]+'/summary.json' for p in indexed)):
            expected['results/'+p]=src[p]
        for p in sorted(set(p.split('/')[0]+'/manifest.json' for p in indexed)):
            expected['index/'+p]=idx[p]
    actual={p.relative_to(restored).as_posix():p for p in restored.rglob('*') if p.is_file()}
    check(set(actual)==set(expected),'restorer file set')
    for p,(h,nbytes) in expected.items():
        b=actual[p].read_bytes()
        check((oid(b),len(b))==(h,nbytes),'original Git blob '+p)
    pairs=0; raw_digests={}
    if indexed:
        m=read(package/'recovery/manifest.json')
        check(m['source']==q['source'] and m['index']==q['index'] and m['source_archive_sha256']==q['source_archive_sha256'],'codec bindings')
        check([s['path'] for s in m['specs']]==indexed,'indexed specs')
        check(m['graph_index_sha256']==sha((package/'graph-index').read_bytes()),'frozen restorer binary')
        for s in m['specs']:
            p=s['path']
            rb,ib=(actual[k+'/'+p].read_bytes() for k in ('results','index'))
            raw,lab=gzip.decompress(rb),gzip.decompress(ib)
            check(sha(rb)==s['original_result_packed_sha256'] and sha(ib)==s['original_index_packed_sha256'],'packed digest '+p)
            check(sha(raw)==s['raw_sha256'] and len(raw)==s['raw_bytes'] and sha(lab)==s['index_sha256'] and len(lab)==s['index_bytes'],'uncompressed digest '+p)
            check(raw.count(b'\n')==2*s['pairs'] and lab.count(b'\n')==s['pairs'],'indexed record count')
            pairs+=s['pairs'];raw_digests[p]=sha(raw)
        check(pairs==m['pairs'],'indexed pair coverage')
        check(set(m['metadata'])==set(p for p in expected if not p.endswith('.gz')),'indexed metadata inventory')
        for p,v in m['metadata'].items():check(sha(actual[p].read_bytes())==v['sha256'],'metadata digest '+p)
        a=read(package/'orbital-audit.json')
        check(a['verifiedBothOrientations'] and a['allFiveIndexBytesEqual'] and a['allSourceOrdinalsUnique'] and a['graphs']==2*pairs,'orbital audit')
    legacy_inventory={}
    lr=read(package/'legacy-report.json')
    check([s['path'] for s in lr['shards']]==legacy,'legacy specs')
    for s in lr['shards']:
        p=s['path'];b=(package/'legacy-original'/p).read_bytes();raw=gzip.decompress(b)
        check((oid(b),len(b))==src[p] and oid(b)==s['git_oid'] and sha(b)==s['packed_sha256'] and len(b)==s['packed_bytes'],'legacy packed '+p)
        check(sha(raw)==s['raw_sha256'] and len(raw)==s['raw_bytes'] and raw.endswith(b'\n'),'legacy raw '+p)
        rows=[json.loads(line) for line in raw.splitlines()];by={x['host_graph6']:x for x in rows}
        check(len(by)==len(rows)==2*s['pairs'],'legacy labels')
        for x in rows:
            y=by.get(x['complement_graph6'])
            check(x['order']==n and x['status']=='complete' and y and y['complement_graph6']==x['host_graph6'] and x['computed_from']==y['computed_from'] and x['edges']+y['edges']==n*(n-1)//2,'legacy pair')
        pairs+=s['pairs'];raw_digests[p]=sha(raw);legacy_inventory[p]=src[p]
    expected_legacy_meta=({'summary.json'}|{p.split('/')[0]+'/summary.json' for p in legacy}) if legacy else set()
    check({m['path'] for m in lr['metadata']}==expected_legacy_meta,'legacy metadata coverage')
    for m in lr['metadata']:
        p=m['path'];b=(package/'legacy-original'/p).read_bytes()
        check((oid(b),len(b))==src[p] and oid(b)==m['git_oid'] and sha(b)==m['sha256'] and len(b)==m['bytes'],'legacy metadata '+p)
        legacy_inventory[p]=src[p]
    check(set(legacy_inventory)=={p.relative_to(package/'legacy-original').as_posix() for p in (package/'legacy-original').rglob('*') if p.is_file()},'legacy file set')
    check(pairs==r['pairs'] and sorted(raw_digests)==selected,'pair/shard coverage')
    return dict(order=n,batch=q['batch'],source=q['source'],index=q['index'],source_inventory_sha256=q['source_inventory_sha256'],index_inventory_sha256=q['index_inventory_sha256'],pairs=pairs,shards=len(selected),indexed_shards=len(indexed),legacy_shards=len(legacy),original_objects=len(expected)+len(legacy_inventory),manifest_sha256=sha(sums.read_bytes()),raw_digests=raw_digests,original_git_objects_verified=True,packed_and_raw_verified=True,published=False,retirement_authorized=False)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('package','restored','receipt','source_inventory','index_inventory'):p.add_argument(name,type=Path)
    a=p.parse_args()
    print(json.dumps(audit(a.package,a.restored,a.receipt,a.source_inventory,a.index_inventory),sort_keys=True))
