import json, pathlib, hashlib, zipfile, base64, re
P=pathlib.Path(__file__).parent
d=P/'verified-receipts'
b=P.parent
pkg=b/'recovery-package'
H=lambda x: hashlib.sha256(x).hexdigest()
oid=lambda x:hashlib.sha1(f'blob {len(x)}\0'.encode()+x).hexdigest()
inv=lambda p:{a:(h,int(z)) for a,h,z in (line.split('\t') for line in p.read_text().splitlines())}
s=inv(pkg/'source-inventory.tsv');i=inv(pkg/'index-inventory.tsv')
q=json.loads((pkg/'request.json').read_bytes())
assert H((pkg/'source-inventory.tsv').read_bytes())==q['source_inventory_sha256']
assert H((pkg/'index-inventory.tsv').read_bytes())==q['index_inventory_sha256']
shards=[p for p in s if p.endswith('.jsonl.gz')]
assert len(shards)==1614 and shards==[p for p in i if p.endswith('.jsonl.gz')]
semantic={v['batch']:v for v in map(json.loads,(d/'order40-batches-0000-0001-drive-semantic-restoration.jsonl').read_text().splitlines())}
assert set(semantic)=={0,1}
corrections=[];metadata={};pairs=0;bytes_=0;stop=0;prev=None;parts=[];covered=[]
for batch in range(47):
 stem=f'order40-batch-{batch:04}-'
 get=lambda suffix:(d/(stem+suffix)).read_bytes()
 r=json.loads(get('receipt.json'));t=json.loads(get('transfer.json'));p=json.loads(get('drive-prefix.json'))
 assert r['batch']==t['batch']==p['batch']==batch and r['order']==t['order']==p['order']==40
 assert all(r[k]==p[k]==q[k] for k in ('source','index','source_inventory_sha256','index_inventory_sha256'))
 assert all(r[k] for k in ('exact_raw','exact_packed','exact_metadata','complements_checked'))
 assert r['retirement_authorized']==t['retirement_authorized']==p['retirement_authorized']==False
 assert H(get('receipt.json'))==t['receipt_sha256']==p['receipt_sha256']
 assert t['package_manifest_sha256']==r['package_manifest_sha256']
 assert t['drive_retrieval_exact_zip'] and t['drive_retrieval_all_internal_hashes']
 a=semantic[batch] if batch in semantic else t['independent_restore']
 assert (batch in semantic or t['independent_semantic_restore_after_transfer']) and a['original_git_objects_verified'] and a['packed_and_raw_verified']
 assert a["pairs"]==r["pairs"]
 shard_count=a["shards"]
 if shard_count!=r["shards"]:
  assert batch==23 and shard_count==32 and r["shards"]==r["indexed_shards"]==40 and r["original_git_objects"]==67
  corrections.append(dict(batch=batch,original_receipt_sha256=H(get('receipt.json')),original_declared_shards=r["shards"],verified_shards=shard_count,verified_indexed_shards=shard_count,evidence=["exact independent restore", "pinned manifest", "prefix stop minus first", "127908 verified pairs", "67 original Git objects"],reason="Earlier receipt inherited the nominal 40-shard batch field, while the actual verified package spans 32 shards. Preserve original receipt bytes for chain continuity; use independent manifest, transfer and prefix for actual counts."))
 if batch in semantic: assert a['drive_zip_sha256']==t['drive_sha256'] and a['manifest_sha256']==r['package_manifest_sha256'] and a['source_labels_and_complement_transport_verified_by_exact_restorer']
 assert r['first_shard']==p['first_shard']==stop and p['stop_shard']==stop+shard_count==p['shards']
 assert p['previous_prefix_receipt_sha256']==prev
 prev=H(get('drive-prefix.json'))
 assert p['local_pairs']==r['pairs']
 assert p['pairs']==pairs+r['pairs']; pairs=p['pairs']
 assert p['prefix_bytes']==bytes_+p['local_bytes']; bytes_=p['prefix_bytes']
 assert p['complete']==(batch==46)
 if batch<6:
  zpath=P/'early'/f'part-{batch:04}.zip'
  assert zpath.stat().st_size==t['drive_size'] and H(zpath.read_bytes())==t['drive_sha256']
  with zipfile.ZipFile(zpath) as z:
   root='recovery-package/'
   sums=z.read(root+'SHA256SUMS');assert H(sums)==r['package_manifest_sha256']
   for line in sums.decode().splitlines():
    digest,name=line.split('  ',1);assert H(z.read(root+name.removeprefix('./')))==digest,name
   m=json.loads(z.read(root+'recovery/manifest.json'))
   for n,v in m['metadata'].items():
    raw=base64.b64decode(v['base64']); kind,path=n.split('/',1)
    assert (oid(raw),len(raw))==(s if kind=='results' else i)[path]
    digest=H(raw)
    if 'sha256' in v: assert digest==v['sha256']
    assert metadata.get(n,digest)==digest;metadata[n]=digest
 else:
  m=json.loads(get('index-seeded-manifest.json'))
  assert H(get('index-seeded-manifest.json'))==t['index_seeded_manifest_sha256']
  for v in m['metadata']:
   kind,path=v['type'],v['path'];n=kind+'/'+path
   assert (v['git_oid'],v['bytes'])==(s if kind=='results' else i)[path]
   assert metadata.get(n,v['sha256'])==v['sha256'];metadata[n]=v['sha256']
  for v in m['specs']:
   path=v['path'];assert (v['git_oid'],v['packed_bytes'])==s[path]
   assert (v['index_git_oid'],v['index_packed_bytes'])==i[path]
 assert m['source']==q['source'] and m['index']==q['index']
 selected=[v['path'] for v in m['specs']]
 assert selected==shards[stop:p['stop_shard']]
 assert sum(v['pairs'] for v in m['specs'])==r['pairs']
 assert sum(v['raw_bytes'] for v in m['specs'])==p['local_bytes']
 if batch>=2: assert {v['path']:v['raw_sha256'] for v in m['specs']}==a['raw_digests']
 covered+=selected;stop=p['stop_shard']
 parts.append(dict(batch=batch,first_shard=r['first_shard'],stop_shard=stop,pairs=r['pairs'],prefix_pairs=pairs,prefix_bytes=bytes_,prefix_sha256=p['prefix_sha256'],state_sha256=p['state_sha256'],drive_sha256=t['drive_sha256'],drive_size=t['drive_size'],receipt_sha256=H(get('receipt.json')),transfer_sha256=H(get('transfer.json')),prefix_receipt_sha256=prev))
expected={'results/'+k for k in s if k not in shards}|{'index/'+k for k in i if k not in shards}
assert set(metadata)==expected and len(expected)==41
assert covered==shards and stop==1614 and pairs==6552085 and p['prefix_sha256']==q['source_stream_sha256']=='b76521c881c0b823526ebc87b6e8c1f04fb286b1426ca43504a652d196ccb318'
out=dict(schema='eppa-order40-complete-drive-restore-audit-v1',order=40,source=q['source'],index=q['index'],source_inventory_sha256=q['source_inventory_sha256'],index_inventory_sha256=q['index_inventory_sha256'],pairs=pairs,graphs=pairs*2,shards=stop,raw_bytes=bytes_,source_stream_sha256=p['prefix_sha256'],final_state_sha256=p['state_sha256'],metadata_sha256=metadata,metadata_files=len(metadata),receipt_corrections=corrections,source_objects=len(s),index_objects=len(i),parts=parts,drive_complete=True,all_parts_independent_semantic_restore=True,exact_metadata_coverage=True,all_original_packed_and_raw_verified=True,published=False,retirement_authorized=False)
(P/'order40-complete-drive-audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(f'Verified {len(parts)} receipts, {stop} shards, {pairs} pairs, {len(metadata)} metadata files, {len(s)+len(i)} original paths and exact cumulative SHA256: {p["prefix_sha256"]}')
