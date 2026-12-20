#!/usr/bin/env python3
import hashlib, json, pathlib, sys
root=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).parent
doc=json.loads((root/'metadata.json').read_text());q=doc['plan']
def digest(b):return hashlib.sha256(b).hexdigest()
def oid(kind,b):return hashlib.sha1(f'{kind} {len(b)}\0'.encode()+b).hexdigest()
expected={}
for k in doc['commits']: expected[k]='commit'
for k in doc['trees']: expected[k]='tree'
for k in q['delta_blobs']:expected[k['sha']]='blob'
assert set(expected)==set(p.name for p in (root/'objects').iterdir())
obj={}; tree_bytes={}
for h,kind in sorted(expected.items()):
    b=(root/'objects'/h).read_bytes()
    assert oid(kind,b)==h,(kind,h)
    obj[h]={'kind':kind,'bytes':len(b),'sha256':digest(b)}
    if kind=='tree':
        tree_bytes[h]=b
def walk(h,prefix=''):
    b=tree_bytes[h]; i=0
    while i<len(b):
        j=b.index(b' ',i); k=b.index(b'\0',j)
        m=b[i:j]; p=prefix+b[j+1:k].decode(); sha=b[k+1:k+21].hex();i=k+21
        if m==b'40000':yield from walk(sha,p+'/')
        else:
            assert m in (b'100644',b'100755')
            yield p,sha
    assert i==len(b)
inventory={}
for part in ['source','index']:
    h=q[part]; c=doc['commits'][h]
    inv=(root/f'{part}-inventory.tsv').read_bytes()
    required={'source':'60d5d4faf0527d3c97f719c0b6f916f100ae3f96bfadd2d5ae225620b7dd647b','index':'908e9e1c9dffc70e90142f5b528b81b31faf50f8a45e51d07b0048d5e66d3743'}[part]
    assert digest(inv)==required
    base='order42/' if part=='source' else 'order42-index/'
    rows={base+p:(sha,int(n)) for p,sha,n in (ln.split('\t') for ln in inv.decode().splitlines())}
    assert dict(walk(c['tree']['sha']))=={p:v[0] for p,v in rows.items()}
    inventory.update({v[0]:v[1] for v in rows.values()})
assert len(inventory)==q['final_unique_blobs']
all_hist={}
visited=set()
for side in ('source','index'):
    history=q[side+'_history']
    assert history[0]['commit']==q[side]
    for h in history:
        b=(root/'objects'/h['commit']).read_bytes()
        header=b.split(b'\n\n',1)[0].decode().splitlines()
        assert header[0]=='tree '+h['tree']
        assert [x[7:] for x in header if x.startswith('parent ')]==h['parents']
        assert all(p in doc['commits'] for p in h['parents'])
        visited.add(h['commit'])
        all_hist.update({sha:p for p,sha in walk(h['tree'])})
assert visited==set(doc['commits'])
delta={x['sha']:x for x in q['delta_blobs']}
assert set(all_hist)-set(inventory)==set(delta)
assert sum(obj[k]['bytes'] for k in delta)==q['delta_bytes']
assert all(obj[k]['bytes']==delta[k]['size'] for k in delta)
receipt={'schema':'eppa-order42-historical-delta-verified-v1','source':q['source'],'index':q['index'],'commits':len(doc['commits']),'trees':len(doc['trees']),'delta_blobs':len(delta),'delta_bytes':q['delta_bytes'],'final_unique_blobs':len(inventory),'all_git_object_ids_verified':True,'all_parent_tree_links_verified':True,'exact_final_tree_inventory_verified':True,'objects':obj,'retirement_authorized':False}
print(json.dumps(receipt,sort_keys=True,indent=2))
