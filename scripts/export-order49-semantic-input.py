#!/usr/bin/env python3
"""Stream the pinned immutable census into disposable semantic build input."""
import argparse,gzip,hashlib,io,json,subprocess,tarfile,zipfile
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('archive',type=Path);p.add_argument('out',type=Path)
a=p.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
with a.archive.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()=='f9a76a2e0b98f65391c84fc4560fccff08e7abbbae6bfa21ed930bc829c509d5'
seen=bytearray(408410);graphs=singles=0
proc=subprocess.Popen(['zstd','-dc',str(a.archive)],stdout=subprocess.PIPE)
with tarfile.open(fileobj=proc.stdout,mode='r|') as t,a.out.open('x') as out:
    for m in t:
        if not m.name.removeprefix('./').startswith('checkpoint-') or not m.name.endswith('.zip'):continue
        name=m.name.removeprefix('./')
        data=t.extractfile(m).read()
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            gs=gzip.GzipFile(fileobj=z.open('source-groups.jsonl.gz'))
            rs=gzip.GzipFile(fileobj=z.open('results.jsonl.gz'))
            batch=json.loads(z.read('manifest.json')).get('batch',-1)
            for line in gs:
                g=json.loads(line);i=g['ordinal'];rows=g['rows']
                rr=[json.loads(next(rs)) for x in rows]
                assert all(x['graph6']==r['host_graph6'] for x,r in zip(rows,rr))
                if batch==4 and i==402189:
                    assert all(r['status']=='timeout' for r in rr);continue
                assert not seen[i] and len(rows) in (1,2) and all(r['status']=='complete' for r in rr)
                seen[i]=1;graphs+=len(rows);singles+=len(rows)==1
                # Preserve native labels and the exact complement transport certificate.
                out.write(json.dumps([i,rows,rr],separators=(',',':'))+'\n')
            assert not rs.readline()
assert proc.wait()==0 and all(seen) and graphs==816730 and singles==90
print('EXPORTED',sum(seen),graphs,singles,flush=True)
