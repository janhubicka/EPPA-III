#!/usr/bin/env python3
"""Verify a restored recovery batch against the pinned Git trees, not just its sidecar."""
import hashlib, json, subprocess, sys
from pathlib import Path
from importlib import import_module

def verify(receipt, package, restored, source, index):
    r = json.loads((package / 'recovery44/manifest.json').read_text())
    q = json.loads((package / 'order44-recovery-batch-request.json').read_text())
    assert r['source'] == q['source'] == receipt['source']
    assert r['index'] == q['index'] == receipt['index']
    assert q['batch'] == receipt['batch'] and q['first_shard'] == receipt['first_shard']
    assert r['pairs'] == q['expected_pairs'] == receipt['pairs']
    assert len(r['specs']) == len(q['selected_shards']) == receipt['shards']
    all_paths = sorted(p.removeprefix('order44/') for p in source if p.startswith('order44/') and p.endswith('.jsonl.gz'))
    assert len(all_paths) == 4791
    assert q['selected_shards'] == all_paths[q['first_shard']:q['first_shard']+receipt['shards']]
    expected = {}
    for rel in q['selected_shards']:
        expected['results/'+rel] = source['order44/'+rel]
        expected['index/'+rel] = index['order44-index/'+rel]
    for rel in ['summary.json'] + sorted({p.split('/')[0]+'/summary.json' for p in q['selected_shards']}):
        expected['results/'+rel] = source['order44/'+rel]
    for rel in sorted({p.split('/')[0]+'/manifest.json' for p in q['selected_shards']}):
        expected['index/'+rel] = index['order44-index/'+rel]
    actual = {p.relative_to(restored).as_posix():p for p in restored.rglob('*') if p.is_file()}
    assert set(actual) == set(expected), (set(actual)-set(expected), set(expected)-set(actual))
    for path, (oid,n) in expected.items():
        p = actual[path]
        assert p.stat().st_size == n, path
        assert subprocess.check_output(['git','hash-object','--no-filters',str(p)],text=True).strip() == oid, path
    print('ORDER44_RETRIEVED_BATCH_PINNED_TREE_RESTORED', receipt['batch'], receipt['pairs']*2, len(actual))

def main():
    import os
    receipt, package, restored = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    r=json.loads(receipt.read_text())
    R=import_module('restore-order44-batch')
    verify(r,package,restored,R.tree(os.environ['GITHUB_REPOSITORY'],r['source']),R.tree(os.environ['GITHUB_REPOSITORY'],r['index']))

if __name__=='__main__': main()

