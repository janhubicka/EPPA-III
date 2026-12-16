#!/usr/bin/env python3
"""Prepare or resume a content-pinned draft release. Never replace an asset.
Publication requires server-enforced immutable releases. No raw refs are
altered. A separate post-publication audit is required before retirement."""
import hashlib,json,os,subprocess,tempfile
from pathlib import Path
from importlib import import_module

repo=os.environ['GITHUB_REPOSITORY']
tag='order44-exact-recovery-v1'
source_commit='bc6f7adde76c8badd649dce6d245014f1f66f6ae'
index_commit='222d0c06ddd63cd6739de99887a7811b4b752815'
R=import_module('restore-order44-batch')

def run(*a, **kw):
    return subprocess.check_output(a, **kw)
def api(p):
    return json.loads(run('gh','api',f'repos/{repo}/{p}'))
def sha(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def write(p,x):
    p.write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
def download(p,out):
    with out.open('xb') as f: subprocess.run(['gh','api',f'repos/{repo}/{p}'],stdout=f,check=True,timeout=240)
def verify_file(p,h,n):
    assert p.stat().st_size==n and sha(p)==h,p
def assets(release):
    u=f"releases/{release['id']}/assets?per_page=100"
    a=api(u)
    assert len(a)<100 and len({x['name'] for x in a})==len(a)
    return {x['name']:x for x in a}

q=json.load(open('eppa-tester/order44-publish-recovery-request.json'))
assert q['source']==source_commit and q['index']==index_commit
assert q['release_tag']==tag and q['source_graphs']==39134640
assert q['source_pairs']==19567320 and q['total_shards']==4791
assert q['publication_only'] is True
assert os.environ['GITHUB_REPOSITORY']=='janhubicka/EPPA-III'
source=R.tree(repo,source_commit);index=R.tree(repo,index_commit)
for name,sha0 in [('eppa-order44-data',source_commit),('eppa-order44-index-data',index_commit)]:
    assert run('git','ls-remote','origin',f'refs/heads/{name}',text=True).split()[0]==sha0
shards=sorted(p.removeprefix('order44/') for p in source if p.endswith('.jsonl.gz'))
assert len(shards)==4791 and sum(p.endswith('.jsonl.gz') for p in index)==4791
rs=[];first=0;count=0
for b in range(28):
    p=Path(f'eppa-tester/order44-recovery-receipts/part-{b:04d}.json')
    r=json.loads(p.read_text())
    assert r['batch']==b and r['first_shard']==first and 0<r['shards']<=256
    assert (r['source'],r['index'])==(source_commit,index_commit)
    assert r['zip_sha256']==r['drive_retrieval_sha256'] and r['drive_file']
    assert r['independent_post_transfer_restore']=='passed'
    for field,legacy,minimum in [('independent_restore_graphs','independent_restore_verified_graphs',2*r['pairs']),('independent_restore_files','independent_restore_git_blobs',2*r['shards'])]:
        vals=[r[k] for k in (field,legacy) if k in r]
        assert vals and len(set(vals))==1
        assert vals[0]==minimum if field.endswith('graphs') else vals[0]>=minimum
    assert type(r['independent_restore_run']) is int
    r['independent_restore_graphs']=r.get('independent_restore_graphs',r.get('independent_restore_verified_graphs'))
    r['independent_restore_files']=r.get('independent_restore_files',r.get('independent_restore_git_blobs'))
    assert r['retirement_authorized'] is False
    rs.append(r);first+=r['shards'];count+=r['pairs']
assert first==4791 and count==19567320
assert len({r['artifact'] for r in rs})==28 and len({r['drive_file'] for r in rs})==28
# Check all original artifacts before creating any public release.
for r in rs:
    a=api('actions/artifacts/'+str(r['artifact']))
    assert not a['expired'] and a['size_in_bytes']==r['zip_bytes']
    assert a['workflow_run']['id']==r['run']
    assert a['name']==r['artifact_name']
    assert a.get('digest')=='sha256:'+r['zip_sha256']
# Do not change repository-wide release settings. A disabled setting needs
# owner intervention. HTTP failure (including missing API privilege) is fail closed.
assert q['draft_only'] is True
assert q['owner_confirmed_release_immutability'] is True
assert q['recovery_tool_commit']=='30106ebb8c33b03139971fdd250c574a70700ccc'
assert run('git','rev-parse','HEAD',text=True).strip()==os.environ['GITHUB_SHA']
tool_commit=os.environ['GITHUB_SHA']
# Use a pinned ordinary source commit whose workflow files are already on main.
# The raw and index commits remain provenance strings, not ancestors of this tag.
head=q['release_target_commit']
assert head=='02a03427dec92666d0e41919d3e4033ab2b8f4ab'
assert run('git','ls-remote','origin','refs/heads/main',text=True).split()[0]==head or run('git','ls-remote','origin',f'refs/tags/{tag}',text=True).strip(), 'Default branch moved; re-audit release target'
with tempfile.TemporaryDirectory(prefix='order44-release-') as tmp:
    d=Path(tmp)
    inv=d/'original-git-inventory.tsv'
    inv.write_text(''.join(f'{kind}\t{p}\t{oid}\t{n}\n' for kind,t in [('source',source),('index',index)] for p,(oid,n) in sorted(t.items())))
    # Do not disclose private recovery folder identifiers on the public release.
    published=[{k:v for k,v in r.items() if not k.startswith('drive_')} for r in rs]
    recovery_manifest={'schema':'eppa-order44-published-recovery-v1','order':44,'source_commit':source_commit,'index_commit':index_commit,'source_archive_md5':'445f8b5f4bb19b01733a000917d0a913','source_archive_sha256':'68df5068656130c9fec27837a43f8acb9c25bb6c34e468bfb639ba11b442b18a','frozen_solver':'1d2b46c74aae8343dac3fc66bebd38a9e78d2cba','graphs':39134640,'pairs':19567320,'shards':4791,'inventory_sha256':sha(inv),'release_target_commit':head,'recovery_tool_commit':q['recovery_tool_commit'],'parts':published}
    manifest=d/'order44-recovery-manifest.json';write(manifest,recovery_manifest)
    files={inv.name:(sha(inv),inv.stat().st_size),manifest.name:(sha(manifest),manifest.stat().st_size)}
    for r in rs: files[f'order44-recovery-part-{r["batch"]:04d}.zip']=(r['zip_sha256'],r['zip_bytes'])
    sums=d/'SHA256SUMS';sums.write_text(''.join(f'{h}  {name}\n' for name,(h,n) in sorted(files.items())))
    files[sums.name]=(sha(sums),sums.stat().st_size)
    # Reuse the exact existing draft by ID, never create a second release.
    release=api('releases/'+str(q['existing_draft_id']))
    assert release['id']==485487170 and release['tag_name']==tag
    assert release['draft'] and release['target_commitish']==head
    assert release['name']=='EPPA-III order 44: exact census recovery archive'
    assert release['upload_url']==f"https://uploads.github.com/repos/{repo}/releases/{release['id']}/assets{{?name,label}}"
    already=assets(release);assert set(already)<=set(files)
    for name,(h,n) in sorted(files.items()):
        if name in already:
            a=already[name]
            assert a['state']=='uploaded' and a['size']==n and a.get('digest')=='sha256:'+h
            continue
        p=d/name
        if name.endswith('.zip'):
            b=int(name.removesuffix('.zip').split('-')[-1]);r=rs[b]
            download(f'actions/artifacts/{r["artifact"]}/zip',p)
        verify_file(p,h,n)
        # Direct documented GitHub upload endpoint, pinned draft ID. CLI tag
        # lookup can lag immediately after creation of an untagged draft.
        from urllib.parse import quote
        url=f"https://uploads.github.com/repos/{repo}/releases/{release['id']}/assets?name="+quote(name,safe='')
        response=subprocess.check_output(['curl','--fail-with-body','--silent','--show-error','--max-time','240','--request','POST','--header','Authorization: Bearer '+os.environ['GH_TOKEN'],'--header','Content-Type: application/octet-stream','--data-binary','@'+str(p),url],timeout=250)
        uploaded=json.loads(response)
        assert uploaded['name']==name and uploaded['state']=='uploaded' and uploaded['size']==n and uploaded.get('digest')=='sha256:'+h
        if name.endswith('.zip'): p.unlink()
    final=assets(release)
    assert set(final)==set(files)
    for name,(h,n) in files.items():
        a=final[name]
        assert a['state']=='uploaded' and a['size']==n and a.get('digest')=='sha256:'+h
    # The next step separately verifies and publishes the exact draft; it must
    # verify server-enforced immutability before any restoration or retirement.
    assert api('releases/'+str(release['id']))['draft'] is True
    write(Path('draft-receipt.json'),{'schema':'eppa-order44-draft-release-v1','id':release['id'],'tag':tag,'tag_commit':head,'recovery_tool_commit':q['recovery_tool_commit'],'url':release['html_url'],'draft':True,'inventory_sha256':sha(inv),'manifest_sha256':sha(manifest),'assets':{n:{k:a[k] for k in ('id','size','digest','browser_download_url')} for n,a in final.items()},'retirement_authorized':False})
    print('ORDER44_COMPLETE_DRAFT_READY',release['id'],len(files),sum(n for _,n in files.values()))
