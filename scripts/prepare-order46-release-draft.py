#!/usr/bin/env python3
"""Validated receipts -> bounded immutable release draft.
No source/index/Pages writes. Only run after all 32 independently restored parts.
Requires explicit request pinned to current main, full inventory and final receipt.
"""
import hashlib,json,os,subprocess,tempfile,zipfile
from pathlib import Path
from importlib import import_module
from urllib.parse import quote

REPO='janhubicka/EPPA-III'
SOURCE='88f43f90d5e1732a1805324aa2bfd94fc4c94685'
INDEX='5b3bb5a9a5123fe30e302f7b492c4d39587c76cf'
TAG='order46-exact-recovery-v1'
NAME='EPPA-III order 46: exact census recovery archive'
BASE=Path('eppa-tester/order46-recovery-receipts')
R=import_module('restore-order46-batch')

def run(*a,**kw): return subprocess.check_output(a,**kw)
def api(p): return json.loads(run('gh','api',f'repos/{REPO}/{p}'))
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def write(p,x): p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def ref(name):
    got=run('git','ls-remote','--refs','origin',name,text=True).split()
    assert len(got)==2 and got[1]==name
    return got[0]

def receipts(q, paths, count=32):
    parts=[];pairs=shards=rawbytes=0
    for b in range(count):
        path=BASE/f'part-{b:04d}.json'
        r=json.loads(path.read_bytes());a=r['independent_restore']
        assert r['batch']==a['batch']==b and r['order']==a['order']==46
        assert r['first_shard']==shards and r['source']==a['source']==SOURCE and r['index']==a['index']==INDEX
        for key in ('source_inventory_sha256','index_inventory_sha256'):
            assert r[key]==a[key]==q[key]
        assert r['source_archive_sha256']==R.SOURCE_SHA and r['source_pass']==60
        assert r['zip_name']==f'order46-recovery-part-{b:04d}.zip'
        assert r['zip_sha256']==r['drive_retrieval_sha256'] and r['independent_post_transfer_restore']=='passed'
        assert not r['published'] and not r['retirement_authorized']
        assert all(a[k] is True for k in ('exact_packed','exact_raw','exact_metadata','complements_checked','unique_graph_labels','original_git_objects_verified'))
        if b: assert a['unique_canonical_labels_across_verified_prefix'] is True
        assert a['pairs']==r['pairs'] and a['graphs']==r['graphs']==2*r['pairs'] and a['shards']==r['shards']
        assert a['original_git_objects']==2*r['shards']+a['metadata_files']
        degrees={p.split('/')[0] for p in paths[r['first_shard']:r['stop_shard']]}
        assert a['metadata_files']==1+2*len(degrees)
        assert r['stop_shard']-r['first_shard']==r['shards']
        if b:
            prev=parts[-1]
            assert r['previous_receipt']==str(BASE/f'part-{b-1:04d}.json')
            assert r['previous_receipt_sha256']==sha(BASE/f'part-{b-1:04d}.json')
            assert r['previous_state_sha256']==prev['state_sha256']
        else: assert r['drive_file']
        pairs+=r['pairs'];shards+=r['shards'];rawbytes+=a['raw_bytes']
        assert pairs==r['prefix_pairs'] and shards==r['stop_shard']==r['prefix_shards'] and rawbytes==r['prefix_bytes']
        for field in ('independent_audit','pilot_report','recovery_report','orbital_audit','state'):
            p=Path(r[field+'_path']);assert p.parent==BASE and sha(p)==r[field+'_sha256']
        assert json.loads(Path(r['independent_audit_path']).read_bytes())==a
        if r.get('drive_segments'):
            assert sum(x['size'] for x in r['drive_segments'])==r['zip_bytes']
            assert all(x['retrieved'] and x['id'] for x in r['drive_segments'])
        else: assert r.get('drive_file')
        assert r['drive_report']['retrieved']
        parts.append(r)
    if count==32:
        assert (pairs,shards)==(R.PAIRS,R.SHARDS)
        assert sha(BASE/'part-0031.json')==q['final_receipt_sha256']
        assert parts[-1]['prefix_sha256']==q['source_stream_sha256']
        assert parts[-1]['complete_prepared_backup'] is True
    assert len({r['artifact_id'] for r in parts})==count
    return parts

def public_part(r):
    # Source, checksums, provenance and pass receipts; never disclose Drive IDs.
    return {k:v for k,v in r.items() if not k.startswith('drive_')}

def assets(release):
    a=api(f"releases/{release['id']}/assets?per_page=100")
    assert len(a)<100 and len({x['name'] for x in a})==len(a)
    return {x['name']:x for x in a}

def main():
    q=json.loads(Path('eppa-tester/order46-publish-recovery-request.json').read_bytes())
    assert os.environ['GITHUB_REPOSITORY']==REPO and q['source']==SOURCE and q['index']==INDEX and q['release_tag']==TAG
    assert q['publication_only'] is True and q['draft_only'] is True
    assert q['retirement_authorized'] is False
    assert q['publication_tool_sha256']==sha(Path(__file__))
    assert ref('refs/heads/eppa-order46-data')==SOURCE and ref('refs/heads/eppa-order46-index-data')==INDEX
    head=q['release_target_commit'];assert ref('refs/heads/main')==head
    assert run('git','rev-parse','HEAD',text=True).strip()==os.environ['GITHUB_SHA']
    src=R.inv(R.tree(REPO,SOURCE),'order46/');idx=R.inv(R.tree(REPO,INDEX),'order46-index/')
    paths=sorted(p for p in src if p.endswith('.jsonl.gz'))
    assert len(src)==4230 and len(idx)==4229 and len(paths)==4206 and paths==sorted(p for p in idx if p.endswith('.jsonl.gz'))
    for t,kind in ((src,'source'),(idx,'index')):
        assert hashlib.sha256(R.inventory_bytes(t)).hexdigest()==q[kind+'_inventory_sha256']
    assert set(src)-set(paths)=={'summary.json'}|{f'degree{d:02d}/summary.json' for d in range(23)}
    assert set(idx)-set(paths)=={f'degree{d:02d}/manifest.json' for d in range(23)}
    rs=receipts(q,paths)
    # Verify existing artifacts by run before any release write.
    for r in rs:
        runinfo=api(f"actions/runs/{r['run']}")
        assert runinfo['conclusion']=='success' and runinfo['head_sha']==r['request_commit']
        aa=api(f"actions/runs/{r['run']}/artifacts?per_page=100")['artifacts']
        a=next(x for x in aa if x['id']==r['artifact_id'])
        assert a['name']=='order46-recovery-batch-package' and a['workflow_run']['id']==r['run'] and not a['expired'] and a['size_in_bytes']==r['zip_bytes'] and a['digest']=='sha256:'+r['zip_sha256']
    assert api('releases/tags/order44-exact-recovery-v1')['immutable'] is True
    with tempfile.TemporaryDirectory(prefix='order46-release-') as tmp:
        d=Path(tmp)
        for t,kind in ((src,'source'),(idx,'index')):
            (d/f'{kind}-inventory.tsv').write_bytes(R.inventory_bytes(t))
        manifest=d/'order46-recovery-manifest.json'
        write(manifest,dict(schema='eppa-order46-published-recovery-v1',order=46,source_commit=SOURCE,index_commit=INDEX,source_pass=60,
              source_archive_md5=R.SOURCE_MD5,source_archive_sha256=R.SOURCE_SHA,frozen_solver='1d2b46c74aae8343dac3fc66bebd38a9e78d2cba',
              source_stream_sha256=rs[-1]['prefix_sha256'],source_stream_bytes=rs[-1]['prefix_bytes'],
              source_inventory_sha256=q['source_inventory_sha256'],index_inventory_sha256=q['index_inventory_sha256'],
              source_certificate_sha256='e11f4fdd5ed563974f8fc69d0d44045d5b3970fb4d3bd8c2e4446fee647226bc',
              graphs=R.GRAPHS,pairs=R.PAIRS,shards=R.SHARDS,release_target_commit=head,publication_tool_sha256=q['publication_tool_sha256'],parts=[public_part(r) for r in rs]))
        # Receipt files and exact SHA states are small and public-safe (no Drive IDs).
        with zipfile.ZipFile(d/'restore-provenance.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
            for r in rs:
                for k in ('independent_audit','pilot_report','recovery_report','orbital_audit','state'):
                    p=Path(r[k+'_path']);assert p.name not in z.namelist();zi=zipfile.ZipInfo(p.name,(1980,1,1,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16;z.writestr(zi,p.read_bytes(),compresslevel=6)
        files={p.name:(sha(p),p.stat().st_size) for p in d.iterdir()}
        for r in rs: files[r['zip_name']]=(r['zip_sha256'],r['zip_bytes'])
        sums=d/'SHA256SUMS';sums.write_text(''.join(f'{h}  {n}\n' for n,(h,s) in sorted(files.items())))
        files[sums.name]=(sha(sums),sums.stat().st_size)
        # Existing draft ID may be pinned on retry, never silently replace a release.
        release=q.get('existing_draft_id')
        if release is None:
            # GET release listing includes draft releases with authenticated token.
            matches=[]
            for page in range(1,101):
                rows=api(f'releases?per_page=100&page={page}')
                matches.extend(x for x in rows if x['tag_name']==TAG)
                if len(rows)<100: break
            else: raise RuntimeError('Release enumeration bound exceeded')
            assert not matches, 'Existing release; pin observed ID and resume'
            assert not run('git','ls-remote','--refs','origin',f'refs/tags/{TAG}',text=True).strip()
            release=json.loads(run('gh','api','--method','POST',f'repos/{REPO}/releases','-f',f'tag_name={TAG}','-f',f'target_commitish={head}','-f',f'name={NAME}','-F','draft=true','-f','body=Exact recovery packages for all 34,333,800 order 46 census records. Full independent published retrieval and Pages audit are separate gates.'))['id']
        r=api(f'releases/{release}')
        assert r['draft'] and r['tag_name']==TAG and r['target_commitish']==head and r['name']==NAME
        assert r['upload_url']==f'https://uploads.github.com/repos/{REPO}/releases/{release}/assets{{?name,label}}'
        already=assets(r);assert set(already)<=set(files)
        for name,(h,n) in sorted(files.items()):
            if name in already:
                a=already[name];assert a['state']=='uploaded' and a['size']==n and a['digest']=='sha256:'+h
                continue
            p=d/name;large=name.startswith('order46-recovery-part-')
            if large:
                spec=rs[int(name.removesuffix('.zip').split('-')[-1])]
                with p.open('xb') as f: subprocess.run(['gh','api',f"repos/{REPO}/actions/artifacts/{spec['artifact_id']}/zip"],stdout=f,check=True,timeout=240)
            assert sha(p)==h and p.stat().st_size==n
            url=f'https://uploads.github.com/repos/{REPO}/releases/{release}/assets?name='+quote(name,safe='')
            a=json.loads(run('curl','--fail-with-body','--silent','--show-error','--max-time','240','--request','POST','--header','Authorization: Bearer '+os.environ['GH_TOKEN'],'--header','Content-Type: application/octet-stream','--data-binary','@'+str(p),url,timeout=250))
            assert a['name']==name and a['state']=='uploaded' and a['size']==n and a['digest']=='sha256:'+h
            if large: p.unlink()
        final=assets(r);assert set(final)==set(files)
        for name,(h,n) in files.items():
            a=final[name];assert a['state']=='uploaded' and a['size']==n and a['digest']=='sha256:'+h
        assert api(f'releases/{release}')['draft'] is True
        write(Path('draft-receipt.json'),dict(schema='eppa-order46-draft-release-v1',id=release,tag=TAG,tag_commit=head,manifest_sha256=sha(manifest),assets={n:{k:a[k] for k in ('id','size','digest','browser_download_url')} for n,a in final.items()},draft=True,retirement_authorized=False))
        print('ORDER46_COMPLETE_DRAFT_READY',release,len(files),sum(n for _,n in files.values()))
if __name__=='__main__':main()
