#!/usr/bin/env python3
"""Independent anonymous immutable-release retrieval; no raw/index/Pages writes."""
import hashlib, gzip, json, os, re, shutil, subprocess, sys, tempfile, zipfile, stat
from pathlib import Path
from importlib import import_module
R=import_module('restore-order46-batch')
REPO='janhubicka/EPPA-III'
SOURCE='88f43f90d5e1732a1805324aa2bfd94fc4c94685'
INDEX='5b3bb5a9a5123fe30e302f7b492c4d39587c76cf'
TAG='order46-exact-recovery-v1'
BASE=Path('eppa-tester/order46-recovery-receipts')
def read(p):return json.loads(p.read_bytes())
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def digest(b):return hashlib.sha256(b).hexdigest()
def api(p):return json.loads(subprocess.check_output(['gh','api',f'repos/{REPO}/{p}']))
def download(name,p,pub):
    x=pub['assets'][name]
    assert x['browser_download_url']==f'https://github.com/{REPO}/releases/download/{TAG}/{name}'
    subprocess.run(['curl','-fsSL','--retry','3','--max-time','240','-o',str(p),x['browser_download_url']],check=True)
    assert p.stat().st_size==x['size'] and 'sha256:'+sha(p)==x['digest']
def extract(src,d):
    d.mkdir()
    with zipfile.ZipFile(src) as z:
        ns=z.infolist();assert len({x.filename for x in ns})==len(ns)
        assert all(not x.filename.startswith('/') and '..' not in Path(x.filename).parts and not stat.S_ISLNK(x.external_attr>>16) for x in ns)
        z.extractall(d)
def check_sums(pkg):
    entries={}
    for l in (pkg/'SHA256SUMS').read_text().splitlines():
        h,n=l.split('  ',1);p=Path(n);assert not p.is_absolute() and '..' not in p.parts
        k=p.as_posix();assert k not in entries;entries[k]=h
    assert set(entries)=={p.relative_to(pkg).as_posix() for p in pkg.rglob('*') if p.is_file() and p!=pkg/'SHA256SUMS'}
    for n,h in entries.items(): assert sha(pkg/n)==h,n
def inv(p):
    out={}
    for l in p.read_text().splitlines():
        n,h,s=l.split('\t');assert n not in out and re.fullmatch('[a-f0-9]{40}',h) and int(s)>=0
        out[n]=(h,int(s))
    return out
def blob(path,expected):
    b=path.read_bytes();assert (hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),len(b))==expected,path
    return b
def public(r):return {k:v for k,v in r.items() if not k.startswith('drive_')}
def verify_original_inventories(d,q,m):
    base=Path('eppa-tester/order46-published-audits')
    a=base/'historical-audit.json'; r=base/'historical-drive-receipt.json'
    assert sha(a)=='cb1ee552e276c47dbdffa6db21deebd7e1566ce90b8dddea8f1efa8ef7fd7254'
    assert sha(r)=='cce2ddfb0dce6e684c6914ab1abeee233d25961a2b30918281d8275f9bda3886'
    audit,receipt=read(a),read(r)
    assert (audit['source'],audit['index'])==(SOURCE,INDEX)==(receipt['source'],receipt['index'])
    assert audit['history_objects']==533 and audit['ref_snapshot_stable'] and not audit['reachable_history_commits']
    assert receipt['verified_all_bytes'] and receipt['verified_git_object_ids'] and receipt['verified_parent_tree_links_and_final_inventory']
    assert receipt['audit_sha256']==sha(a) and receipt['verified_retrieval_sha256']==receipt['artifact_sha256']
    for k,n,digest in (
        ('source',4230,'630c815286ec5767c3867d0a98dd866337a80f17a0732044ca0cf92f59b9c3ad'),
        ('index',4229,'83bd881fa19c87e4af70807800557d78d2fa658edd4ef37e1b864121d6bd8ad4'),
    ):
        p=d/(k+'-inventory.tsv')
        key=k+'_inventory_sha256'
        assert sha(p)==q[key]==m[key]==audit[key]==receipt[key]==digest
        assert len(inv(p))==n
def main():
    q=read(Path(sys.argv[1]));pubpath=Path(q['publication_receipt']);pub=read(pubpath)
    assert os.environ['GITHUB_REPOSITORY']==REPO and sha(pubpath)==q['publication_receipt_sha256']
    assert pub['id']==492207374 and pub['tag']==TAG and pub['immutable'] and not pub['retirement_authorized']
    assert q['source']==SOURCE and q['index']==INDEX and not q['retirement_authorized']
    first,stop=q['first_batch'],q['stop_batch'];assert 0<=first<stop<=32 and stop-first<=4
    release=api('releases/tags/'+TAG)
    assert release['id']==pub['id'] and release['immutable'] and not release['draft'] and release['target_commitish']==pub['tag_commit']
    a=api(f"releases/{release['id']}/assets?per_page=100");assert len(a)==len(pub['assets'])==37 and {v['name'] for v in a}==set(pub['assets'])
    for x in a:assert x['state']=='uploaded' and all(x[k]==pub['assets'][x['name']][k] for k in ('id','size','digest','browser_download_url'))
    out=Path('published-audit');out.mkdir()
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        for n in ('order46-recovery-manifest.json','source-inventory.tsv','index-inventory.tsv','restore-provenance.zip','SHA256SUMS'):
            download(n,d/n,pub)
        mp=d/'order46-recovery-manifest.json';m=read(mp)
        assert sha(mp)==pub['manifest_sha256'] and m['source_commit']==SOURCE and m['index_commit']==INDEX
        assert m['source_archive_sha256']==R.SOURCE_SHA and m['source_archive_md5']==R.SOURCE_MD5 and m['frozen_solver']=='1d2b46c74aae8343dac3fc66bebd38a9e78d2cba'
        assert (m['graphs'],m['pairs'],m['shards'])==(R.GRAPHS,R.PAIRS,R.SHARDS) and len(m['parts'])==32
        assert m['source_stream_sha256']=='fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582'
        assert m['source_stream_bytes']==83279776977
        sums=dict((n,h) for h,n in (l.split('  ',1) for l in (d/'SHA256SUMS').read_text().splitlines()))
        assert sums=={n:x['digest'].removeprefix('sha256:') for n,x in pub['assets'].items() if n!='SHA256SUMS'}
        s,i=inv(d/'source-inventory.tsv'),inv(d/'index-inventory.tsv')
        for k,t in [('source',s),('index',i)]:
            assert sha(d/f'{k}-inventory.tsv')==m[k+'_inventory_sha256']==q[k+'_inventory_sha256']
        paths=sorted(p for p in s if p.endswith('.jsonl.gz'));assert len(paths)==4206 and paths==sorted(p for p in i if p.endswith('.jsonl.gz'))
        assert set(s)-set(paths)=={'summary.json'}|{f'degree{x:02d}/summary.json' for x in range(23)}
        assert set(i)-set(paths)=={f'degree{x:02d}/manifest.json' for x in range(23)}
        # The independent historical archive audit verified both original final
        # trees before retirement. The exact inventories are immutable assets,
        # pinned independently of the release by that audit and Drive readback.
        verify_original_inventories(d, q, m)
        rs=[];next_shard=total=0
        with zipfile.ZipFile(d/'restore-provenance.zip') as z:
            seen=set()
            for b in range(32):
                p=BASE/f'part-{b:04d}.json';r=read(p);rs.append(r)
                assert r['batch']==b and r['first_shard']==next_shard and r['source']==SOURCE and r['index']==INDEX
                assert m['parts'][b]==public(r) and r['independent_post_transfer_restore']=='passed' and r['zip_sha256']==r['drive_retrieval_sha256']
                if b:
                    assert r['previous_receipt_sha256']==sha(BASE/f'part-{b-1:04d}.json') and r['previous_state_sha256']==rs[-2]['state_sha256']
                    assert r['independent_restore']['unique_canonical_labels_across_verified_prefix'] is True
                total+=r['pairs'];next_shard+=r['shards'];assert total==r['prefix_pairs'] and next_shard==r['prefix_shards']
                for field in ('independent_audit','pilot_report','recovery_report','orbital_audit','state'):
                    p=Path(r[field+'_path']);assert p.parent==BASE and p.name not in seen;seen.add(p.name)
                    v=z.read(p.name);assert v==p.read_bytes() and digest(v)==r[field+'_sha256']
            assert len(z.namelist())==len(seen)==160 and set(z.namelist())==seen
        assert (total,next_shard)==(R.PAIRS,R.SHARDS) and rs[-1]['prefix_sha256']==m['source_stream_sha256'] and sha(BASE/'part-0031.json')==q['final_drive_receipt_sha256']
        assert rs[-1]['complete_prepared_backup']
        prev='-';prefix_bytes=pairs=shards=0
        if first:
            prpath=Path(q['previous_audit']);pr=read(prpath);state=Path(q['previous_state'])
            assert sha(prpath)==q['previous_audit_sha256'] and pr['stop_batch']==first and pr['release_id']==pub['id'] and pr['manifest_sha256']==sha(mp)
            old=rs[first-1];assert (pr['pairs'],pr['shards'],pr['prefix_bytes'],pr['prefix_sha256'])==(old['prefix_pairs'],old['prefix_shards'],old['prefix_bytes'],old['prefix_sha256'])
            assert sha(state)==pr['state_sha256']==old['state_sha256'] and state.read_bytes()==Path(old['state_path']).read_bytes()
            prev=str(state);prefix_bytes,pairs,shards=pr['prefix_bytes'],pr['pairs'],pr['shards']
        subprocess.run(['cc','-O2','-Wno-deprecated-declarations','scripts/sha256-resumable.c','-lcrypto','-o',str(d/'sha256-resumable')],check=True)
        detail=[]
        frozen=subprocess.check_output(['git','archive',m['frozen_solver'],'eppa-tester'])
        for b in range(first,stop):
            r=rs[b];name=r['zip_name'];part=d/name;download(name,part,pub);assert sha(part)==r['zip_sha256'] and part.stat().st_size==r['zip_bytes']
            pkg=d/'package';extract(part,pkg)
            assert sha(pkg/'SHA256SUMS')==r['package_manifest_sha256'];check_sums(pkg)
            for k in ('source','index'):assert (pkg/f'{k}-inventory.tsv').read_bytes()==(d/f'{k}-inventory.tsv').read_bytes()
            assert gzip.decompress((pkg/'frozen-source.tar.gz').read_bytes())==frozen
            rec=pkg/'recovery46/manifest.json';orb=pkg/'orbital46/manifest.json'
            assert sha(rec)==r['recovery_manifest_sha256'] and sha(orb)==r['orbital_manifest_sha256']
            x=read(rec);o=read(orb);req=read(pkg/'order46-recovery-batch-request.json')
            selected=paths[shards:shards+r['shards']];assert req['order']==46 and req['batch']==b and req['first_shard']==r['first_shard']==shards
            assert req['selected_shards']==selected==[v['path'] for v in x['specs']]
            assert req['source']==x['source']==SOURCE and req['index']==x['index']==INDEX and x['source_archive_sha256']==R.SOURCE_SHA
            assert x['pairs']==req['expected_pairs']==r['pairs'] and o['records']==r['graphs']
            assert o['source_commit']==SOURCE and o['order']==46 and o['groups']==r['pairs']
            assert req['source_inventory_sha256']==m['source_inventory_sha256'] and req['index_inventory_sha256']==m['index_inventory_sha256']
            assert sha(pkg/'graph-index')==x['graph_index_sha256'];(pkg/'graph-index').chmod(0o755)
            restored=d/'restored';env=dict(os.environ,LD_LIBRARY_PATH=str(pkg/'native-lib'))
            subprocess.run(['node','--max-old-space-size=6144','scripts/order46-recovery-codec.mjs','restore','orbital46','recovery46',str(restored),'./graph-index'],cwd=pkg,env=env,check=True,timeout=1400)
            degrees={p.split('/')[0] for p in selected}
            metadata={'results/summary.json'}|{f'results/{k}/summary.json' for k in degrees}|{f'index/{k}/manifest.json' for k in degrees}
            assert set(x['metadata'])==metadata
            expected=metadata|{f'{k}/{p}' for k in ('results','index') for p in selected}
            assert {p.relative_to(restored).as_posix() for p in restored.rglob('*') if p.is_file()}==expected
            for rel,v in x['metadata'].items():
                kind,p=rel.split('/',1);data=blob(restored/rel,(s if kind=='results' else i)[p]);assert digest(data)==v['sha256']
            summary=read(restored/'results/summary.json')
            assert summary['complete'] and summary['source_pairs']==summary['complete_pairs']==R.PAIRS and summary['source_graphs']==summary['complete_graphs']==R.GRAPHS
            assert summary['pass']==m['source_pass']==60 and summary['source_archive_sha256']==R.SOURCE_SHA
            assert digest((json.dumps(summary['source_certificate'],indent=2)+'\n').encode())==m['source_certificate_sha256']
            # Full labels, complement transport and exact original packed/raw
            # identity. Cross-part uniqueness follows from exact identity to
            # the independently label-unique Drive corpus and state chain.
            state=out/f'state-{b:04d}.txt';h=subprocess.Popen([str(d/'sha256-resumable'),prev,str(state)],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
            local=hashlib.sha256();size=count=0;labels=set();canonical=set()
            for spec in x['specs']:
                p=spec['path'];degree=int(p[6:8])
                rb=blob(restored/'results'/p,s[p]);ib=blob(restored/'index'/p,i[p]);raw=gzip.decompress(rb);ix=gzip.decompress(ib)
                assert digest(rb)==spec['original_result_packed_sha256'] and digest(ib)==spec['original_index_packed_sha256']
                assert digest(raw)==spec['raw_sha256'] and len(raw)==spec['raw_bytes'] and digest(ix)==spec['index_sha256'] and len(ix)==spec['index_bytes']
                rr=raw.splitlines();ii=ix.splitlines();assert len(rr)==2*len(ii)==2*spec['pairs']
                for j,z in enumerate(ii):
                    a,c=map(json.loads,rr[2*j:2*j+2]);u,v=json.loads(z)
                    assert a['host_graph6']==u and c['host_graph6']==v and a['complement_graph6']==v and c['complement_graph6']==u
                    assert a['computed_from']==c['computed_from']==u and not a['complement_transport'] and c['complement_transport']
                    assert a['edges']==degree*23 and c['edges']==(45-degree)*23 and a['order']==c['order']==46 and a['status']==c['status']=='complete'
                    for record in (a,c):
                        label=record['host_graph6'];can=record['canonical_graph6'];assert label not in labels and can not in canonical
                        labels.add(label);canonical.add(can)
                local.update(raw);h.stdin.write(raw);size+=len(raw);count+=spec['pairs']
            h.stdin.close();got=h.stdout.read().decode().split();assert h.wait()==0
            pairs+=count;shards+=len(selected);prefix_bytes+=size
            audit=r['independent_restore']
            assert count==r['pairs'] and len(labels)==len(canonical)==r['graphs'] and local.hexdigest()==audit['raw_sha256']==o['source_sha256'] and size==audit['raw_bytes']
            assert len(expected)==audit['original_git_objects'] and len(metadata)==audit['metadata_files']
            assert (pairs,shards,prefix_bytes,got[0],int(got[1]))==(r['prefix_pairs'],r['prefix_shards'],r['prefix_bytes'],r['prefix_sha256'],r['prefix_bytes'])
            assert state.read_bytes()==Path(r['state_path']).read_bytes() and sha(state)==r['state_sha256']
            detail.append(dict(batch=b,pairs=count,shards=len(selected),graphs=2*count,original_git_objects=len(expected),metadata_files=len(metadata),zip_sha256=sha(part),source_raw_sha256=local.hexdigest(),prefix_sha256=got[0],prefix_bytes=prefix_bytes,state_sha256=sha(state),exact_packed=True,exact_raw=True,exact_metadata=True,complements_checked=True,unique_graph_labels=True,unique_canonical_labels=True))
            prev=str(state);shutil.rmtree(pkg);shutil.rmtree(restored);part.unlink()
            print('ORDER46_PUBLISHED_RESTORE',b,pairs,shards,got[0],flush=True)
        if stop==32:assert (pairs,shards,prefix_bytes,got[0])==(R.PAIRS,R.SHARDS,m['source_stream_bytes'],m['source_stream_sha256'])
        result=dict(schema='eppa-order46-published-independent-restore-v1',release_id=pub['id'],manifest_sha256=sha(mp),first_batch=first,stop_batch=stop,pairs=pairs,shards=shards,graphs=2*pairs,prefix_bytes=prefix_bytes,prefix_sha256=got[0],state_sha256=sha(Path(prev)),parts=detail,complete=stop==32,retirement_authorized=False)
        (out/'audit.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
