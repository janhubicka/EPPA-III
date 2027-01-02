#!/usr/bin/env python3
"""Independent full readback of exact order49 checkpoint archive, no solver reruns."""
import argparse,hashlib,importlib.util,json,gzip,zipfile,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--root',type=Path,required=True)
p.add_argument('--pairs',type=Path,required=True)
p.add_argument('--report',type=Path,required=True)
a=p.parse_args()
spec=importlib.util.spec_from_file_location('pilot',Path(__file__).with_name('order49-pilot.py'))
P=importlib.util.module_from_spec(spec);spec.loader.exec_module(P)
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
m=json.loads((a.root/'manifest.json').read_text())
assert m['schema']=='eppa-order49-final-v1' and m['order']==49
for name,d in m['files'].items():
    assert Path(name).name==name and (a.root/name).stat().st_size==d['bytes'] and sha(a.root/name)==d['sha256']
specs=P.read_source(a.pairs)
seen=set();canonical=set();ng=nr=single=0
for item in m['inventory']:
    path=a.root/item['asset']
    assert sha(path)==item['sha256']
    with zipfile.ZipFile(path) as z:
        assert z.testzip() is None
        meta=json.loads(z.read('manifest.json'))
        for name in ('results.jsonl.gz','source-groups.jsonl.gz'):
            b=z.read(name);raw=gzip.decompress(b)
            assert P.descriptor(b,raw)==meta['files'][name]
        gf=gzip.GzipFile(fileobj=z.open('source-groups.jsonl.gz'))
        rf=gzip.GzipFile(fileobj=z.open('results.jsonl.gz'))
        while True:
            gl=list(__import__('itertools').islice(gf,128))
            if not gl:break
            groups=[json.loads(l) for l in gl]
            ids=[g['ordinal'] for g in groups]
            assert not seen.intersection(ids) and len(set(ids))==len(ids)
            assert groups==P.index_groups(specs,ids)
            rows=[json.loads(rf.readline()) for g in groups for _ in g['rows']]
            stats,gs=P.validate_records(groups,rows)
            if item['batch']==4:
                bad=[g for g in groups if g['ordinal']==402189]
                if bad:
                    labels={x['graph6'] for g in bad for x in g['rows']}
                    assert all(r['status']=='timeout' for r in rows if r['host_graph6'] in labels)
                    ids=[i for i in ids if i!=402189]
                    groups=[g for g in groups if g['ordinal']!=402189]
                    rows=[r for r in rows if r['host_graph6'] not in labels]
                    stats,gs=P.validate_records(groups,rows)
            assert stats=={'complete':len(rows)} and gs=={'complete':len(groups)}
            for g in groups:
                for x in g['rows']:
                    assert x['canonical'] not in canonical
                    canonical.add(x['canonical'])
            seen.update(ids);ng+=len(groups);nr+=len(rows)
            single+=sum(len(g['rows'])==1 for g in groups)
        assert not rf.readline()
    print('RESTORED',item['batch'],item['part'],ng,nr,flush=True)
assert seen==set(range(408410)) and len(canonical)==nr==816730 and ng==408410 and single==90
report=dict(schema='eppa-order49-full-independent-restore-v1',order=49,groups=ng,graphs=nr,singletons=single,
  pairs=ng-single,unique_canonical=len(canonical),all_native_source_labels_equal=True,
  all_selections_and_complement_transport_validated=True,all_checkpoint_bytes_equal=True,
  manifest_sha256=sha(a.root/'manifest.json'))
a.report.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report),flush=True)
