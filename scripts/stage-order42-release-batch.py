#!/usr/bin/env python3
"""Stage one exact order 42 recovery part. Never retire refs or publish a release."""
import hashlib, importlib, json, os, shutil, subprocess, tempfile, zipfile, gzip
from pathlib import Path
from urllib.parse import quote
R=importlib.import_module('restore-order44-pilot')
E=importlib.import_module('stage-order40-release-early')
REPO='janhubicka/EPPA-III'
SOURCE='e244744a5d35af40e29580c8bbe7d93af9291cda'
INDEX='78ac25133a83e2bf063c98ceaa092e742fcb7936'
TAG='order42-exact-recovery-v1'
NAME='EPPA-III order 42: exact census recovery archive'
BASE=Path('eppa-tester/order4042-recovery-audits')
def sha(b): return hashlib.sha256(b).hexdigest()
def digest(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def load(p): return json.loads(Path(p).read_bytes())
def write(p,x): Path(p).write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
def api(p): return R.api(REPO,p)
def run(*a,timeout=600,**kw): return subprocess.run(a,check=True,timeout=timeout,**kw)
def ref(name): return E.ref(name)
def assets(r): return E.assets(r)
def inv(commit,prefix):
    t=R.tree(REPO,commit)
    assert all(p.startswith(prefix) for p in t)
    return {p.removeprefix(prefix):v for p,v in t.items()}
def runtime(pkg,td):
    rel=api('releases/tags/order40-exact-recovery-v1')
    assert rel['immutable'] and not rel['draft'] and rel['id']==492504609
    a=assets(rel)['order40-recovery-part-0002.zip']
    assert a['id']==920556260 and a['size']==1415499 and a['digest']=='sha256:5fa74d3acb798c7e99fee7a8203b878147221a93226d3bd956466b1c00bed574'
    zf=td/'runtime.zip'
    with zf.open('xb') as f: run('gh','api','-H','Accept: application/octet-stream',f'repos/{REPO}/releases/assets/{a["id"]}',stdout=f)
    assert digest(zf)==a['digest'].split(':')[1] and zf.stat().st_size==a['size']
    with zipfile.ZipFile(zf) as z:
        prefix='recovery-package/'
        sums={n.removeprefix('./'):h for h,n in (line.split('  ',1) for line in z.read(prefix+'SHA256SUMS').decode().splitlines())}
        files=[n for n in z.namelist() if n.startswith(prefix) and (n.removeprefix(prefix) in ('graph-index','frozen-source.tar.gz','native-dependencies.txt') or n.startswith(tuple(prefix+x+'/' for x in ('native-lib','scripts','webapp')))) and not n.endswith('/')]
        for name in files:
            rel=name.removeprefix(prefix); p=pkg/rel
            assert not p.exists() and not Path(rel).is_absolute() and '..' not in Path(rel).parts
            b=z.read(name); assert sha(b)==sums[rel];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    for n,h in [('graph-index','2f2da34b812d551f3bb54d63377e3031df4766b35f8f0ec384d70624dbf390bb'),('frozen-source.tar.gz','0cf3851958c727286d5cd34fddb38e0fd74dfd8eb6d9fa69b6a0816819dab22f'),('native-lib/libnauty-2.8.8.so','007946d13023dcad7e78e9c5142e792fe31198590da29d595a883b537c54753a'),('native-lib/libcliquer.so.1','b1ccfac9465a0fc084b505d7415a8322da285705aaeb4f8f33f32cf926249c4e')]:
        assert digest(pkg/n)==h,n
    (pkg/'graph-index').chmod(0o755)
    shutil.copyfile('scripts/order40-public-index-seeded-codec.mjs',pkg/'index-seeded-codec.mjs')
    shutil.copyfile('scripts/order42-legacy-recovery-verify-legacy.mjs',pkg/'verify-legacy.mjs')
    (pkg/'runtime.txt').write_bytes(subprocess.check_output(['python3','-c','import sys,zlib; print(sys.version,zlib.ZLIB_VERSION,zlib.ZLIB_RUNTIME_VERSION)'])+subprocess.check_output(['node','--version']))
def main():
    q=load('eppa-tester/order42-release-batch-request.json')
    assert os.environ['GITHUB_REPOSITORY']==REPO and q['source']==SOURCE and q['index']==INDEX
    assert q['draft_only'] is True and q['retirement_authorized'] is False
    assert q['tool_sha256']==digest(Path(__file__)) and q['codec_sha256']==digest(Path('scripts/order40-public-index-seeded-codec.mjs'))
    E.active_check()
    assert ref('refs/heads/eppa-order42-data')==SOURCE and ref('refs/heads/eppa-order42-index-data')==INDEX
    assert ref('refs/heads/gh-pages')==q['pages']
    assert shutil.disk_usage('.').free>8_000_000_000
    aggregate=BASE/'order42-restored-prefix-aggregate.json'
    assert digest(aggregate)==q['aggregate_sha256']; ag=load(aggregate)
    assert ag['prefix_chain_contiguous'] and ag['source_stream_sha256']=='22fb285bc158b09a2736a7188a1e1c27f68ef9aaa134532cc71bdf36f3b0f0fd'
    assert ag['pairs']==4731113 and ag['shards']==1250 and ag['legacy_shards']==103
    src=inv(SOURCE,'order42/');idx=inv(INDEX,'order42-index/')
    assert len(src)==1272 and len(idx)==1157
    assert sha(E.inventory_bytes(src))==ag['source_inventory_sha256'] and sha(E.inventory_bytes(idx))==ag['index_inventory_sha256']
    shards=sorted(p for p in src if p.endswith('.jsonl.gz')); indexed=set(p for p in idx if p.endswith('.jsonl.gz'))
    assert len(shards)==1250 and len(indexed)==1147 and set(shards)-indexed==set(shards[:103])
    i=q['batch']; assert 0<=i<30
    stem=BASE/f'order42-batch-{i:04d}'
    prefix=Path(str(stem)+'-drive-prefix.json');pre=load(prefix)
    assert pre['batch']==i and pre['source']==SOURCE and pre['index']==INDEX
    assert pre['source_inventory_sha256']==ag['source_inventory_sha256'] and pre['index_inventory_sha256']==ag['index_inventory_sha256']
    selected=shards[pre['first_shard']:pre['stop_shard']]
    assert 0<len(selected)<=103 and pre['local_pairs']>0
    receipt=Path(str(stem)+'-receipt.json')
    if 'receipt_sha256' in pre: assert digest(receipt)==pre['receipt_sha256']
    else:
        assert digest(receipt)==q['batch_receipt_sha256'] and digest(prefix)==q['batch_prefix_sha256']
    r=load(receipt);assert r['batch']==i and r['pairs']==pre['local_pairs'] and r['shards']==len(selected)
    assert all(r[k] is True for k in ('exact_raw','exact_packed','exact_metadata','complements_checked'))
    if i:
        oldpath=Path(q['previous_receipt']); assert digest(oldpath)==q['previous_receipt_sha256']; old=load(oldpath)
        assert old['id']==q['draft_id'] and old['draft'] and not old['published'] and len(old['parts'])==i
        assert old['parts'][-1]['stop_shard']==pre['first_shard']
        rel=api(f"releases/{q['draft_id']}")
        assert rel['draft'] and not rel['immutable'] and rel['tag_name']==TAG and rel['target_commitish']==q['target_commit']
        live=assets(rel);assert set(live)==set(old['assets'])
        for n,v in old['assets'].items(): assert all(live[n][k]==v[k] for k in ('id','size','digest'))
    else:
        assert pre['first_shard']==0 and q['draft_id'] is None
        old=None
    with tempfile.TemporaryDirectory(prefix='order42-public-') as name:
        td=Path(name);pkg=td/'recovery-package';pkg.mkdir();runtime(pkg,td)
        for n,b in [('source-inventory.tsv',E.inventory_bytes(src)),('index-inventory.tsv',E.inventory_bytes(idx))]: (pkg/n).write_bytes(b)
        legacy=[p for p in selected if p not in indexed];ix=[p for p in selected if p in indexed]
        request=dict(schema='eppa-order4042-recovery-batch-v1',order=42,batch=i,first_shard=pre['first_shard'],selected_shards=selected,legacy_shards=legacy,source=SOURCE,index=INDEX,source_graphs=9462226,source_pairs=4731113,source_archive_sha256='f0f54218fcca44ef521072c8e7173e28ecce91dfbbe632f648c0c2952dfae36e',source_stream_sha256=ag['source_stream_sha256'],source_inventory_sha256=ag['source_inventory_sha256'],index_inventory_sha256=ag['index_inventory_sha256'],retirement_authorized=False)
        write(pkg/'request.json',request)
        orig=td/'original'; paths={'results/'+p for p in selected}|{'index/'+p for p in ix}
        paths|={'results/summary.json'}|{'results/'+p.split('/')[0]+'/summary.json' for p in selected}|{'index/'+p.split('/')[0]+'/manifest.json' for p in ix}
        files=[]
        for p in sorted(paths):
            k,rel=p.split('/',1);files.append((orig/p,*(src if k=='results' else idx)[rel]))
        assert sum(z for _,_,z in files)<400_000_000
        R.restore(files)
        summary=load(orig/'results/summary.json')
        assert summary['complete'] and summary['complete_pairs']==4731113 and summary['complete_graphs']==9462226
        assert summary['source_archive_sha256']==request['source_archive_sha256'] and summary['archive_md5']=='29d55f2cb65895f68561e5b8889a34dd'
        h=hashlib.sha256();num=0
        for p in selected:
            raw=gzip.decompress((orig/'results'/p).read_bytes());h.update(raw);num+=len(raw)
        assert h.hexdigest()==pre['local_sha256'] and num==pre['local_bytes']
        shutil.copyfile(prefix,pkg/'verified-prefix.json')
        write(pkg/'provenance.json',dict(order=42,batch=i,source=SOURCE,index=INDEX,source_archive_md5=summary['archive_md5'],frozen_solver='1d2b46c74aae8343dac3fc66bebd38a9e78d2cba',aggregate_sha256=q['aggregate_sha256'],local_raw_sha256=h.hexdigest(),run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA']))
        if legacy:
            assert not ix and i==0 and len(legacy)==103
            for p in legacy:
                dst=pkg/'legacy-original'/p;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(orig/'results'/p,dst)
            for p in ['summary.json']+[f'degree{x:02d}/summary.json' for x in range(11)]:
                dst=pkg/'legacy-original'/p;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(orig/'results'/p,dst)
            env={**os.environ,'LD_LIBRARY_PATH':str(pkg/'native-lib')}
            audit=json.loads(subprocess.check_output(['node','--max-old-space-size=6144',str(pkg/'verify-legacy.mjs')],env=env,timeout=1000))
            expected=load(BASE/'order42-batch-0000-legacy-audit.json')
            assert audit==expected and audit['index_rows_created']==0 and audit['exact_witness_transport']
            assert audit['prefix_sha256']==pre['local_sha256'] and audit['pairs']==r['pairs']
            write(pkg/'legacy-report.json',audit)
        else:
            assert ix==selected
            cmd=['node','--max-old-space-size=6144',str(pkg/'index-seeded-codec.mjs')]
            run(*cmd,'build',str(orig),timeout=550)
            out=td/'restored';audit=json.loads(subprocess.check_output(cmd+['restore',str(out)],timeout=550))
            assert all(audit[k] for k in ('exact_packed','exact_raw','exact_metadata','complements_checked'))
            assert audit['pairs']==r['pairs'] and audit['local_sha256']==pre['local_sha256'] and audit['raw_bytes']==num
            assert {str(p.relative_to(out)) for p in out.rglob('*') if p.is_file()}==paths
            for p in paths: assert (orig/p).read_bytes()==(out/p).read_bytes(),p
            write(pkg/'restore-audit.json',audit)
        (pkg/'RESTORE.txt').write_text('Verify SHA256SUMS. On matching Ubuntu 24.04 / Node 22 / Python zlib, chmod +x graph-index. For indexed parts run LD_LIBRARY_PATH=$PWD/native-lib node index-seeded-codec.mjs restore OUTPUT. Legacy part 0 contains exact original packed files under legacy-original; run LD_LIBRARY_PATH=$PWD/native-lib node verify-legacy.mjs. No index rows are invented. Verify original Git blob IDs and all digests.\n')
        sums=[]
        for p in sorted(x for x in pkg.rglob('*') if x.is_file()):
            if p.suffix in ('.json','.txt','.mjs','.py'):
                b=p.read_bytes();assert not any(s in b for s in (b'drive.google.com',b'"drive_file"',b'"drive_folder"',b'Authorization: Bearer')),p
            sums.append(f'{digest(p)}  {p.relative_to(pkg)}\n')
        (pkg/'SHA256SUMS').write_text(''.join(sums))
        target=td/f'order42-recovery-part-{i:04d}.zip'
        with zipfile.ZipFile(target,'x',compression=zipfile.ZIP_STORED) as z:
            for p in sorted(x for x in pkg.rglob('*') if x.is_file()):z.write(p,p.relative_to(td))
        with zipfile.ZipFile(target) as z:
            for p in z.namelist(): assert sha(z.read(p))==digest(td/p)
        part=dict(batch=i,first_shard=pre['first_shard'],stop_shard=pre['stop_shard'],pairs=r['pairs'],raw_bytes=num,local_sha256=h.hexdigest(),sha256=digest(target),size=target.stat().st_size,format='exact-legacy-original-v1' if legacy else 'index-seeded-public-recovery-v1',run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA'])
        E.active_check()
        assert ref('refs/heads/eppa-order42-data')==SOURCE and ref('refs/heads/eppa-order42-index-data')==INDEX and ref('refs/heads/gh-pages')==q['pages']
        if not i:
            assert not run_tags(TAG)
            rel=json.loads(subprocess.check_output(['gh','api','--method','POST',f'repos/{REPO}/releases','-f','tag_name='+TAG,'-f','target_commitish='+q['target_commit'],'-f','name='+NAME,'-F','draft=true','-F','prerelease=false','-f','body=Exact lossless order 42 recovery. Retirement requires independent published and off-Git verification.']));assert rel['draft']
            rid=rel['id'];live=assets(rel);assert not live
        else: rid=q['draft_id']
        url=f'https://uploads.github.com/repos/{REPO}/releases/{rid}/assets?name='+quote(target.name,safe='')
        a=json.loads(subprocess.check_output(['curl','--fail-with-body','--silent','--show-error','--max-time','180','--request','POST','--header','Authorization: Bearer '+os.environ['GH_TOKEN'],'--header','Content-Type: application/octet-stream','--data-binary','@'+str(target),url],timeout=190))
        assert a['name']==target.name and a['state']=='uploaded' and a['size']==part['size'] and a['digest']=='sha256:'+part['sha256']
        final=assets(api(f'releases/{rid}'));assert set(final)==set(live)|{target.name}
        for n,v in live.items(): assert all(final[n][k]==v[k] for k in ('id','size','digest'))
        assert api(f'releases/{rid}')['draft']
        receipt=dict(schema='eppa-order42-draft-batch-v1',id=rid,tag=TAG,target_commit=q['target_commit'],source=SOURCE,index=INDEX,draft=True,published=False,retirement_authorized=False,stop_batch=i+1,parts=(old['parts'] if old else [])+[part],assets={n:{k:v[k] for k in ('id','size','digest')} for n,v in final.items()},run=int(os.environ['GITHUB_RUN_ID']),head_sha=os.environ['GITHUB_SHA'],previous_receipt_sha256=q.get('previous_receipt_sha256'))
        write('order42-draft-batch-receipt.json',receipt)
        print('ORDER42_DRAFT_PART_STAGED',i,rid,part['sha256'],flush=True)
def run_tags(tag): return subprocess.check_output(['git','ls-remote','--refs','origin','refs/tags/'+tag],text=True).strip()
if __name__=='__main__':main()
