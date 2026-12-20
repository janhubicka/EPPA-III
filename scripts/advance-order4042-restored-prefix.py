#!/usr/bin/env python3
"""Compute an ordered SHA256 prefix from independently recovered exact data.
This is a preparation/verification helper, not a publication receipt.
Requires a validated batch via audit-order4042-retrieved-batch.py.
"""
import argparse,gzip,hashlib,importlib.util,json,subprocess
from pathlib import Path
def module(path):
    spec=importlib.util.spec_from_file_location('retrieval_audit',path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    parser=argparse.ArgumentParser()
    for arg in ('auditor','package','restored','receipt','source_inventory','index_inventory','sha256_resumable','out'):parser.add_argument(arg,type=Path)
    parser.add_argument('--previous',type=Path)
    parser.add_argument('--previous-state',type=Path)
    a=parser.parse_args();verify=module(a.auditor)
    audit=verify.audit(a.package,a.restored,a.receipt,a.source_inventory,a.index_inventory)
    r=json.loads(a.receipt.read_bytes());q=json.loads((a.package/'request.json').read_bytes())
    first=r['first_shard'];batch=r['batch'];previous_state='-';prefix_bytes=pairs=0;prev_receipt_sha=None
    binding={k:r[k] for k in ('order','source','index','source_inventory_sha256','index_inventory_sha256')}
    if a.previous:
        p=json.loads(a.previous.read_bytes())
        assert a.previous_state is not None
        assert p['schema']=='eppa-order4042-restored-prefix-v1'
        assert p['batch']==batch-1 and p['stop_shard']==first
        assert all(p[k]==v for k,v in binding.items())
        assert sha(a.previous_state)==p['state_sha256']
        previous_state=str(a.previous_state);prefix_bytes=p['prefix_bytes'];pairs=p['pairs'];prev_receipt_sha=sha(a.previous)
    else:
        assert batch==first==0 and a.previous_state is None
    a.out.mkdir(parents=True,exist_ok=False)
    state=a.out/'state.txt';proc=subprocess.Popen([str(a.sha256_resumable.resolve()),previous_state,str(state)],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    h=hashlib.sha256();local_bytes=0;indexed=set(q['selected_shards'])-set(q['legacy_shards']);indexed_h=hashlib.sha256()
    for rel in q['selected_shards']:
        is_indexed=rel in indexed
        root=a.restored/'results' if is_indexed else a.package/'legacy-original'
        shard_digest=hashlib.sha256()
        with gzip.open(root/rel,'rb') as f:
            while chunk:=f.read(1024*1024):
                shard_digest.update(chunk);h.update(chunk);proc.stdin.write(chunk);local_bytes+=len(chunk)
                if is_indexed:indexed_h.update(chunk)
        assert shard_digest.hexdigest()==audit['raw_digests'][rel]
    proc.stdin.close();dig,num=proc.stdout.read().decode().split();assert proc.wait()==0
    assert int(num)==prefix_bytes+local_bytes
    if indexed:
        assert indexed_h.hexdigest()==json.loads((a.package/'orbital-audit.json').read_bytes())['source']
    total_shards=sum(p.endswith('.jsonl.gz') for p in verify.inventory(a.source_inventory))
    stop=first+audit['shards'];pairs+=audit['pairs'];complete=stop==total_shards
    if complete:
        assert pairs==q['source_pairs'] and dig==q['source_stream_sha256']
    result=dict(schema='eppa-order4042-restored-prefix-v1',**binding,batch=batch,first_shard=first,stop_shard=stop,shards=stop,pairs=pairs,local_pairs=audit['pairs'],local_bytes=local_bytes,local_sha256=h.hexdigest(),prefix_bytes=int(num),prefix_sha256=dig,state_sha256=sha(state),receipt_sha256=sha(a.receipt),previous_prefix_receipt_sha256=prev_receipt_sha,complete=complete,published=False,retirement_authorized=False)
    (a.out/'prefix.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
