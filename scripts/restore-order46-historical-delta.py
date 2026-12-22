#!/usr/bin/env python3
"""Verify the independently retrieved historical delta and optionally reconstruct
the two original orphan histories in a NEW local bare Git repository.

First concatenate the eight Drive parts in ascending part order; verify their
SHA256 values and the complete ZIP using historical-drive-receipt.json.
For a full reconstruction, restore all 32 immutable release parts using the
published recovery codec and assemble their exact original packed files into
two directory trees matching source-inventory.tsv and index-inventory.tsv (including their order directory prefixes). Then supply both roots
and an unused output path. Never writes to a remote repository.
"""
import argparse,hashlib,json,subprocess,zipfile
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('archive',type=Path)
p.add_argument('--source-root',type=Path)
p.add_argument('--index-root',type=Path)
p.add_argument('--output',type=Path)
args=p.parse_args()
assert bool(args.source_root)==bool(args.index_root)==bool(args.output)
def sha(b):return hashlib.sha256(b).hexdigest()
def oid(kind,b):return hashlib.sha1(f'{kind} {len(b)}\0'.encode()+b).hexdigest()
with args.archive.open('rb') as f:
    assert hashlib.file_digest(f,'sha256').hexdigest()=='36063da5056fddf45f99e6bbbc07fb598ce9092844742e5e97b9ca71c6f8ee8f'
with zipfile.ZipFile(args.archive) as z:
    a=json.loads(z.read('audit.json'));m=json.loads(z.read('objects.json'));h=json.loads(z.read('history.json'))
    assert sha(z.read('audit.json'))=='cb1ee552e276c47dbdffa6db21deebd7e1566ce90b8dddea8f1efa8ef7fd7254'
    assert sha(z.read('objects.json'))==a['objects_manifest_sha256']
    assert sha(z.read('history.json'))==a['history_manifest_sha256']
    final={}
    for k,root,count,digest in (
        ('source','order46',4230,'630c815286ec5767c3867d0a98dd866337a80f17a0732044ca0cf92f59b9c3ad'),
        ('index','order46-index',4229,'83bd881fa19c87e4af70807800557d78d2fa658edd4ef37e1b864121d6bd8ad4'),
    ):
        inv=z.read(k+'-inventory.tsv')
        assert sha(inv)==a[k+'_inventory_sha256']==h[k+'_inventory_sha256']==digest
        assert len(inv.decode().splitlines())==count
        for line in inv.decode().splitlines():
            path,ob,n=line.split('\t')
            path=root+'/'+path
            assert (k,path) not in final
            final[(k,path)]=(ob,int(n))
    all_final={ob for ob,n in final.values()}
    assert len(final)==8459
    meta={x['oid']:x for x in m};assert len(meta)==len(m)==533
    assert len(z.namelist())==len(set(z.namelist()))
    def git(*x,**kw):return subprocess.check_output(['git','-C',str(args.output),*x],**kw)
    if args.output:
        assert not args.output.exists()
        subprocess.run(['git','init','--bare',str(args.output)],check=True)
    for x in m:
        raw=z.read('objects/'+x['oid'])
        assert len(raw)==x['bytes'] and sha(raw)==x['sha256'] and oid(x['kind'],raw)==x['oid']
        if args.output:
            assert git('hash-object','-t',x['kind'],'-w','--stdin',input=raw).decode().strip()==x['oid']
    if args.output:
        for (k,path),(ob,n) in final.items():
            src=(args.source_root if k=='source' else args.index_root)/path
            assert src.is_file() and src.stat().st_size==n
            assert git('hash-object','-w','--no-filters',str(src.resolve())).decode().strip()==ob
    seen=set()
    def obj(ob,kind):
        assert meta[ob]['kind']==kind;seen.add(ob)
        return z.read('objects/'+ob)
    def walk(ob,prefix=''):
        b=obj(ob,'tree');d={}
        while b:
            entry,b=b.split(b'\0',1)
            mode,name=entry.split(b' ',1);name=name.decode()
            child,b=b[:20].hex(),b[20:]
            path=prefix+name
            if mode==b'40000':d.update(walk(child,path+'/'))
            else:
                assert mode in (b'100644',b'100755')
                if child in meta:assert meta[child]['kind']=='blob';seen.add(child)
                else:assert child in all_final
                d[path]=child
        return d
    for kind in ('source','index'):
        rows=h[kind+'_history']
        for c in rows:
            text=obj(c['commit'],'commit').split(b'\n\n',1)[0].decode()
            lines=text.splitlines()
            assert lines[0]=='tree '+c['tree']
            assert [x[7:] for x in lines if x.startswith('parent ')]==c['parents']
            tree=walk(c['tree'])
            if c==rows[0]:assert tree=={path:ob for (k,path),(ob,n) in final.items() if k==kind}
    assert seen==set(meta)
    if args.output:
        git('update-ref','refs/heads/eppa-order46-data',h['source'])
        git('update-ref','refs/heads/eppa-order46-index-data',h['index'])
        git('fsck','--full','--no-reflogs')
        print('Reconstructed both exact histories in',args.output)
    else:
        print('Verified all historical objects and their original refs to immutable final inventory; 72 commits, 249 tree objects, 212 delta blobs.')
