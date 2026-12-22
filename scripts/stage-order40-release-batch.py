#!/usr/bin/env python3
"""Stage ONE bounded order40 part; preserve prior draft assets, never publish or retire."""
from pathlib import Path
import hashlib, importlib, json, os, shutil, subprocess, tempfile, zipfile
from urllib.parse import quote

E=importlib.import_module('stage-order40-release-early')
R=E.R
REPO,SOURCE,INDEX,TAG,BASE=E.REPO,E.SOURCE,E.INDEX,E.TAG,E.BASE
api,sha,digest,load,write,ref,assets=E.api,E.sha,E.digest,E.load,E.write,E.ref,E.assets
def need(test,msg):
    if not test: raise RuntimeError(msg)

def check_previous(q,old):
    assert old['id']==q['draft_id']==492504609 and old['tag']==TAG and old['draft'] and not old['published']
    for k in ('source','index','target_commit','drive_audit_sha256'): assert q[k]==old[k]
    assert old['first_batch']==0 and old['stop_batch']==q['batch'] and len(old['parts'])==q['batch']
    assert [p['batch'] for p in old['parts']]==list(range(q['batch']))
    assert len(old['assets'])==q['batch']+3
    rel=api(f"releases/{q['draft_id']}")
    assert rel['draft'] and not rel['immutable'] and rel['tag_name']==TAG and rel['target_commitish']==q['target_commit'] and rel['name']==E.NAME
    live=assets(rel)
    assert set(live)==set(old['assets']),'Draft asset set changed; inspect actual prior success first'
    for n,v in old['assets'].items():
        assert live[n]['state']=='uploaded' and all(live[n][k]==v[k] for k in ('id','size','digest')),n
    return rel

def runtime(pkg,old,tmp):
    a=old['assets']['order40-recovery-part-0002.zip']
    assert a['id']==920556260 and a['size']==1415499 and a['digest']=='sha256:5fa74d3acb798c7e99fee7a8203b878147221a93226d3bd956466b1c00bed574'
    zfile=tmp/'early-native.zip'
    with zfile.open('xb') as f:
        subprocess.run(['gh','api','-H','Accept: application/octet-stream',f'repos/{REPO}/releases/assets/{a["id"]}'],stdout=f,check=True,timeout=180)
    assert zfile.stat().st_size==a['size'] and 'sha256:'+digest(zfile)==a['digest']
    with zipfile.ZipFile(zfile) as z:
        prefix='recovery-package/'
        files=[n for n in z.namelist() if n.startswith(prefix) and (n.removeprefix(prefix) in ('graph-index','frozen-source.tar.gz','native-dependencies.txt') or n.startswith(tuple(prefix+x+'/' for x in ('native-lib','scripts','webapp')))) and not n.endswith('/')]
        sums=dict((n.removeprefix('./'),h) for h,n in (line.split('  ',1) for line in z.read(prefix+'SHA256SUMS').decode().splitlines()))
        for f in files:
            n=f.removeprefix(prefix); p=pkg/n
            assert not p.exists() and not Path(n).is_absolute() and '..' not in Path(n).parts
            b=z.read(f);assert sha(b)==sums[n]
            p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    for n,h in [('graph-index','2f2da34b812d551f3bb54d63377e3031df4766b35f8f0ec384d70624dbf390bb'),('frozen-source.tar.gz','0cf3851958c727286d5cd34fddb38e0fd74dfd8eb6d9fa69b6a0816819dab22f'),('native-lib/libnauty-2.8.8.so','007946d13023dcad7e78e9c5142e792fe31198590da29d595a883b537c54753a'),('native-lib/libcliquer.so.1','b1ccfac9465a0fc084b505d7415a8322da285705aaeb4f8f33f32cf926249c4e')]:
        assert digest(pkg/n)==h,n
    (pkg/'graph-index').chmod(0o755)
    shutil.copyfile('scripts/order40-public-index-seeded-codec.mjs',pkg/'index-seeded-codec.mjs')
    (pkg/'runtime.txt').write_bytes(subprocess.check_output(['python3','-c','import sys,zlib; print(sys.version,zlib.ZLIB_VERSION,zlib.ZLIB_RUNTIME_VERSION)'])+subprocess.check_output(['node','--version']))

def bounded_batch(batch, shards, pairs, packed_bytes, raw_bytes):
    # The validated Drive part 8 is larger than the normal cap.
    # Limit the exception to that exact part; retain all other limits.
    max_shards, max_pairs = (49, 200000) if batch == 8 else (40, 180000)
    return (0 < shards <= max_shards and 0 < pairs <= max_pairs
            and 0 < packed_bytes < 180_000_000 and 0 < raw_bytes <= 900_000_000)

def prepare(q,old,d,src,idx,shards,tmp):
    i=q['batch']; spec=d['parts'][i]
    stem=BASE/f'order40-batch-{i:04d}'
    get=lambda suffix:Path(str(stem)+'-'+suffix)
    receipt,transfer,prefix=(get(s) for s in ('receipt.json','transfer.json','drive-prefix.json'))
    for p,k in ((receipt,'receipt_sha256'),(transfer,'transfer_sha256'),(prefix,'prefix_receipt_sha256')):
        assert digest(p)==spec[k],p
    t,pre=map(load,(transfer,prefix))
    assert t['drive_sha256']==spec['drive_sha256'] and t['drive_size']==spec['drive_size']
    mp=Path(q['drive_manifest']);assert digest(mp)==t['index_seeded_manifest_sha256']==q['drive_manifest_sha256']
    m=load(mp);sel=shards[spec['first_shard']:spec['stop_shard']]
    assert m['order']==40 and m['source']==SOURCE and m['index']==INDEX and [s['path'] for s in m['specs']]==sel
    assert sum(s['pairs'] for s in m['specs'])==spec['pairs']==pre['local_pairs']
    assert sum(s['raw_bytes'] for s in m['specs'])==pre['local_bytes']
    required={'results/summary.json'}|{f'results/{p.split("/")[0]}/summary.json' for p in sel}|{f'index/{p.split("/")[0]}/manifest.json' for p in sel}
    assert {v['type']+'/'+v['path'] for v in m['metadata']}==required
    for v in m['metadata']:
        assert (v['git_oid'],v['bytes'])==(src if v['type']=='results' else idx)[v['path']]
        assert v['sha256']==d['metadata_sha256'][v['type']+'/'+v['path']]
    for s in m['specs']:
        assert (s['git_oid'],s['packed_bytes'])==src[s['path']] and (s['index_git_oid'],s['index_packed_bytes'])==idx[s['path']]
    paths=sorted({'results/'+p for p in sel}|{'index/'+p for p in sel}|required)
    orig=tmp/'original';files=[]
    for p in paths:
        kind,n=p.split('/',1);files.append((orig/p,*(src if kind=='results' else idx)[n]))
    assert bounded_batch(i,len(sel),spec['pairs'],sum(n for _,_,n in files),pre['local_bytes']), 'bounded batch resource gate'
    R.restore(files)
    pkg=tmp/'recovery-package';pkg.mkdir();runtime(pkg,old,tmp)
    for n,b in [('source-inventory.tsv',E.inventory_bytes(src)),('index-inventory.tsv',E.inventory_bytes(idx))]: (pkg/n).write_bytes(b)
    write(pkg/'request.json',dict(schema='eppa-order4042-recovery-batch-v1',order=40,batch=i,first_shard=spec['first_shard'],selected_shards=sel,legacy_shards=[],source=SOURCE,index=INDEX,source_graphs=13104170,source_pairs=6552085,source_archive_sha256='f257f84d3bea7f0d74a0748a33d9e159a57748269d0b575fb77d2c6fc42f1224',source_stream_sha256=d['source_stream_sha256'],source_inventory_sha256=d['source_inventory_sha256'],index_inventory_sha256=d['index_inventory_sha256'],retirement_authorized=False))
    for f,n in [(mp,'drive-verified-index-seeded-manifest.json'),(prefix,'drive-verified-prefix.json')]: shutil.copyfile(f,pkg/n)
    # No private Drive locators or transfer receipt in the public package.
    write(pkg/'provenance.json',dict(source=SOURCE,index=INDEX,order=40,batch=i,original_drive_zip_sha256=spec['drive_sha256'],original_drive_zip_size=spec['drive_size'],original_drive_manifest_sha256=digest(mp),complete_drive_audit_sha256=q['drive_audit_sha256'],original_receipt_sha256=spec['receipt_sha256'],source_certificate_md5='9202667b13397f2739cab722da88d0f6',frozen_solver='1d2b46c74aae8343dac3fc66bebd38a9e78d2cba',run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA']))
    cmd=['node','--max-old-space-size=6144',str(pkg/'index-seeded-codec.mjs')]
    subprocess.run(cmd+['build',str(orig)],check=True,timeout=550)
    new=load(pkg/'index-seeded/manifest.json')
    assert new['source']==m['source'] and new['index']==m['index'] and new['graph_index_sha256']==m['graph_index_sha256']
    assert new['metadata']==m['metadata']
    summary=load(orig/'results/summary.json')
    assert summary['complete'] and summary['source_pairs']==summary['complete_pairs']==6552085 and summary['source_graphs']==13104170 and summary['source_archive_sha256']=='f257f84d3bea7f0d74a0748a33d9e159a57748269d0b575fb77d2c6fc42f1224' and summary['archive_md5']=='9202667b13397f2739cab722da88d0f6'
    assert all(x['complete'] and x['complete_pairs']==x['source_pairs'] for x in summary['strata'])
    # Node's gzip sidecar representation may differ; original raw sidecar digest and every original result/index hash MUST match.
    keys=('path','pairs','raw_bytes','raw_sha256','packed_bytes','packed_sha256','git_oid','index_bytes','index_sha256','index_packed_bytes','index_packed_sha256','index_git_oid','sidecar_raw_sha256')
    assert len(new['specs'])==len(m['specs'])
    for a,b in zip(new['specs'],m['specs']):
        assert all(a[k]==b[k] for k in keys),a['path']
    out=tmp/'restored'
    audit=json.loads(subprocess.check_output(cmd+['restore',str(out)],timeout=550))
    for k in ('exact_packed','exact_raw','exact_metadata','complements_checked'): assert audit[k] is True
    assert audit['pairs']==pre['local_pairs'] and audit['graphs']==2*audit['pairs'] and audit['raw_bytes']==pre['local_bytes'] and audit['local_sha256']==pre['local_sha256']
    assert audit['original_git_objects']==len(paths) and audit['shards']==len(sel)
    for p in paths: assert (orig/p).read_bytes()==(out/p).read_bytes(),p
    assert {str(x.relative_to(out)) for x in out.rglob('*') if x.is_file()}==set(paths)
    write(pkg/'restore-audit.json',audit)
    (pkg/'RESTORE.txt').write_text('Verify SHA256SUMS before restoring. Use the included frozen graph-index and native libraries. Use the Python/zlib and Node runtime recorded in runtime.txt. chmod +x graph-index; node index-seeded-codec.mjs restore OUTPUT. This regenerates each exact raw stream and verifies each pinned Git object. Any exact packed fallback is explicitly marked in the manifest and must inflate byte-for-byte to the independently reconstructed raw stream. Compare all original hashes, counts and metadata to the included Drive-verified manifest and prefix. This is a public-safe equivalent archive, not the original Drive ZIP.\n')
    sums=[]
    for p in sorted(x for x in pkg.rglob('*') if x.is_file()):
        if p.suffix in ('.json','.txt','.mjs','.py'):
            b=p.read_bytes()
            assert not any(s in b for s in (b'drive.google.com',b'"drive_file"',b'"drive_folder"',b'"drive_segments"',b'Authorization: Bearer')),p
        sums.append(f'{digest(p)}  {p.relative_to(pkg)}\n')
    (pkg/'SHA256SUMS').write_text(''.join(sums))
    target=tmp/f'order40-recovery-part-{i:04d}.zip'
    with zipfile.ZipFile(target,'x',compression=zipfile.ZIP_STORED) as z:
        for p in sorted(x for x in pkg.rglob('*') if x.is_file()): z.write(p,p.relative_to(tmp))
    with zipfile.ZipFile(target) as z:
        assert set(z.namelist())=={str(p.relative_to(tmp)) for p in pkg.rglob('*') if p.is_file()}
        for p in z.namelist(): assert sha(z.read(p))==digest(tmp/p),p
    return target,dict(batch=i,format='index-seeded-public-recovery-v1',first_shard=spec['first_shard'],stop_shard=spec['stop_shard'],pairs=spec['pairs'],raw_bytes=pre['local_bytes'],local_sha256=pre['local_sha256'],drive_sha256=spec['drive_sha256'],drive_manifest_sha256=digest(mp),package_manifest_sha256=digest(pkg/'SHA256SUMS'),public_manifest_sha256=digest(pkg/'index-seeded/manifest.json'),restore_audit_sha256=digest(pkg/'restore-audit.json'),packed_fallbacks=audit['packed_fallbacks'],sha256=digest(target),size=target.stat().st_size,run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA'])

def main():
    q=load(Path('eppa-tester/order40-release-batch-request.json'))
    assert q['source']==SOURCE and q['index']==INDEX and q['draft_only'] is True and q['retirement_authorized'] is False
    assert q['tool_sha256']==digest(Path(__file__)) and q['codec_sha256']==digest(Path('scripts/order40-public-index-seeded-codec.mjs'))
    E.active_check()
    assert ref('refs/heads/eppa-order40-data')==SOURCE and ref('refs/heads/eppa-order40-index-data')==INDEX
    oldpath=Path(q['previous_receipt']);assert digest(oldpath)==q['previous_receipt_sha256'];old=load(oldpath)
    rel=check_previous(q,old)
    assert 6<=q['batch']<47
    dpath=BASE/'order40-complete-drive-audit.json';assert digest(dpath)==q['drive_audit_sha256'];d=load(dpath)
    assert d['drive_complete'] and d['all_parts_independent_semantic_restore'] and d['all_original_packed_and_raw_verified'] and d['exact_metadata_coverage']
    assert d['source']==SOURCE and d['index']==INDEX and d['pairs']==6552085 and d['graphs']==13104170 and d['shards']==1614
    src=E.restore_inventory(SOURCE,'order40/');idx=E.restore_inventory(INDEX,'order40-index/')
    assert sha(E.inventory_bytes(src))==d['source_inventory_sha256'] and sha(E.inventory_bytes(idx))==d['index_inventory_sha256']
    shards=sorted(p for p in src if p.endswith('.jsonl.gz'));assert len(shards)==1614 and shards==sorted(p for p in idx if p.endswith('.jsonl.gz'))
    assert shutil.disk_usage('.').free>8_000_000_000
    with tempfile.TemporaryDirectory(prefix='order40-public-') as td:
        target,part=prepare(q,old,d,src,idx,shards,Path(td))
        E.active_check();check_previous(q,old)
        assert ref('refs/heads/eppa-order40-data')==SOURCE and ref('refs/heads/eppa-order40-index-data')==INDEX
        name=target.name;assert name not in old['assets']
        write(Path('order40-draft-candidate-receipt.json'),dict(draft_id=q['draft_id'],name=name,previous_receipt_sha256=q['previous_receipt_sha256'],part=part,uploaded=False))
        url=f'https://uploads.github.com/repos/{REPO}/releases/{q["draft_id"]}/assets?name='+quote(name,safe='')
        a=json.loads(E.run('curl','--fail-with-body','--silent','--show-error','--max-time','180','--request','POST','--header','Authorization: Bearer '+os.environ['GH_TOKEN'],'--header','Content-Type: application/octet-stream','--data-binary','@'+str(target),url,timeout=190))
        assert a['name']==name and a['state']=='uploaded' and a['size']==part['size'] and a['digest']=='sha256:'+part['sha256']
        final=assets(rel);assert set(final)==set(old['assets'])|{name}
        for n,v in old['assets'].items(): assert all(final[n][k]==v[k] for k in ('id','size','digest'))
        assert final[name]['id']==a['id'] and final[name]['digest']==a['digest'] and final[name]['size']==a['size']
        assert api(f'releases/{q["draft_id"]}')['draft']
        receipt=dict(old);receipt.update(schema='eppa-order40-draft-batch-v1',stop_batch=q['batch']+1,previous_receipt_sha256=q['previous_receipt_sha256'],run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA'],parts=old['parts']+[part],assets={n:{k:a[k] for k in ('id','size','digest','browser_download_url')} for n,a in final.items()})
        write(Path('order40-draft-batch-receipt.json'),receipt)
        print('ORDER40_DRAFT_BATCH_READY',json.dumps(part),flush=True)
if __name__=='__main__':main()
