#!/usr/bin/env python3
"""Bind a complete independently checked assembly to the true ordered
raw-result stream digest from the published-release restoration audit.
A developer probe cannot by itself authorize publication."""
import hashlib,json,sys
from pathlib import Path
out=Path(sys.argv[1]);assembly=Path(sys.argv[2]);pub=Path(sys.argv[3]);restores=[Path(x) for x in sys.argv[4:]]
def read(p):return json.loads(p.read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
p=out/'probe-report.json';m=read(p);a=read(assembly);r=read(pub)
assert r['immutable'] and r['schema']=='eppa-order46-release-v1'
assert r['retirement_authorized'] is False
assert a['assembly_manifest_sha256']==sha(p)
assert a['graphs']==m['records']==34333800 and a['pairs']==m['groups']==17166900
assert a['source_commit']==m['source']=='88f43f90d5e1732a1805324aa2bfd94fc4c94685'
assert a['allActionMasksEqual'] and a['allWitnessSetsEqual'] and a['allFiveIndexBytesEqual'] and a['allSourceOrdinalsUnique'] and a['verifiedBothOrientations']
assert a['bothConnected']==m['bothConnected']
parts=[];end=0;pairs=0;shards=0;last=None
for f in restores:
    x=read(f)
    assert x['schema']=='eppa-order46-published-independent-restore-v1'
    assert x['release_id']==r['id'] and x['manifest_sha256']==r['manifest_sha256']
    assert x['first_batch']==end and x['stop_batch']>end
    for part in x['parts']:
        assert part['batch']==end
        spec=r['assets'][f'order46-recovery-part-{end:04d}.zip']
        assert spec['digest']=='sha256:'+part['zip_sha256']
        pairs+=part['pairs'];shards+=part['shards'];parts.append(part);end+=1
    assert end==x['stop_batch'] and pairs==x['pairs'] and shards==x['shards']
    assert x['prefix_sha256']==parts[-1]['prefix_sha256'] and x['state_sha256']==parts[-1]['state_sha256']
    last=x
assert last and last['complete'] and end==32 and pairs==17166900 and shards==4206
assert last['prefix_sha256']=='fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582' and last['prefix_bytes']==83279776977
assert a['parts']==32 and len(m['batches'])==32
digest=last['prefix_sha256']
manifest={k:m[k] for k in ('records','groups','actions','dictionary','browse','sourceOrdinals','chunks')}
manifest.update(schema='eppa-orbital-recipes-v1',order=46,scope='complete-semantic',source_commit=m['source'],source_sha256=digest,exact_recovery_release=r['url'],exact_recovery_manifest_sha256=r['manifest_sha256'],limitations=['Canonical graph labellings and generators are used in this semantic view. Original labels and exact raw result/index bytes are recoverable from the immutable release.','Auxiliary annotations are not included in this ordinary census.'])
write(out/'manifest.json',manifest)
report=dict(schema='eppa-orbital-archive-audit-v1',order=46,full=True,graphs=m['records'],complementGroups=m['groups'],actions=m['actions'],maximumHistogram=a['maximumHistogram'],witnessOrbits=a['witnessOrbits'],verifiedSemanticSha256=a['assembly_manifest_sha256'],source_sha256=digest,exact_recovery_release=r['url'],exact_recovery_manifest_sha256=r['manifest_sha256'],verifiedFullPublishedRestore=True)
write(out/'report.json',report)
a.update(source=digest,semanticSha256=a['assembly_manifest_sha256'],published_recovery_release=r['url'],full_release_restore=True)
write(Path('audit46.json'),a)
write(Path('pair-provenance46.json'),dict(pairs=pairs,records=2*pairs,source_commit=m['source'],source_sha256=digest,both_connected=m['bothConnected'],verified_full_release_restore=True))
p.unlink()
print('ORDER46_COMPLETE_SEMANTIC_READY',m['records'],digest)
