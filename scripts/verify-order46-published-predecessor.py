#!/usr/bin/env python3
"""Verify complete order46 from durable release, independent receipt chain and live site.
Never relies on raw Git refs and never writes to the remote.
"""
import hashlib,json,os,subprocess
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def check(x,m):
    if not x:raise ValueError(m)
def verify():
    repo=os.environ['GITHUB_REPOSITORY']
    check(repo=='janhubicka/EPPA-III','wrong repo')
    q=json.load(open('eppa-tester/order46-history-delta-request.json'))
    source=q['source'];index=q['index']
    check(source=='88f43f90d5e1732a1805324aa2bfd94fc4c94685' and index=='5b3bb5a9a5123fe30e302f7b492c4d39587c76cf','wrong target')
    p=Path('eppa-tester/order46-published-audits/original-summary.json')
    check(sha(p.read_bytes())=='10f7a4e01701de65dde8c7101a91f3fa5653bb97d96c5b9d8cc733767340209c','original summary digest')
    s=json.loads(p.read_bytes())
    check(s['complete'] and s['complete_graphs']==s['source_graphs']==34333800 and s['complete_pairs']==s['source_pairs']==17166900 and s['pass']==60,'source complete')
    check(s['source_archive_sha256']=='40aa47555c7e2a066e1f33f66e5f98634f3cd83d5a4c430653b90a92c03dfb61' and s['archive_md5']=='5f3e57a07f635e849f40f68cf20bb7ba','source certificate')
    check(len(s['strata'])==23 and all(x['complete'] and x['complete_shards']==list(range(x['source_shards'])) for x in s['strata']) and sum(x['source_shards'] for x in s['strata'])==4206,'shard coverage')
    check(q["schema"]=="eppa-order46-history-delta-v1" and q["retirement_authorized"] is False,"request schema")
    pubpath=Path("eppa-tester/order46-published-audits/publication-receipt.json")
    pub=json.loads(pubpath.read_bytes())
    check(sha(pubpath.read_bytes())=="cea68876aeff0899102331aae04b353ced87ac879b8180d29272ca73d3c6ecb5","publication receipt digest")
    check(pub['immutable'] and pub['id']==492207374,"release provenance")
    def api(p):
        return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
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
    registry=json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/contents/compact-catalogue/index.json?ref=gh-pages','-H','Accept: application/vnd.github.raw+json']))
    live=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','90','https://janhubicka.github.io/EPPA-III/compact-catalogue/index.json'])
    check(json.loads(live)==registry and {str(n) for n in range(1,48)}<=set(registry['orders']),'live registry mismatch')
    manifest=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','90','https://janhubicka.github.io/EPPA-III/compact-catalogue/order46/manifest.json'])
    check(sha(manifest)==q['live_manifest_sha256'],'live manifest bytes')
    m=json.loads(manifest)
    check(m['source_commit']==source and m['source_sha256']=='fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582' and m['records']==34333800 and m['groups']==17166900 and m['exact_recovery_manifest_sha256']==pub['manifest_sha256'],'live manifest provenance')
    check(registry['orders']['46']['source_commit']==source and registry['orders']['46']['records']==34333800,'live order46 mismatch')
    check(m['exact_recovery_release']==pub['url'],'release URL')
    print('ORDER46_IMMUTABLE_PREDECESSOR_VERIFIED',source,index)
if __name__=='__main__':verify()
