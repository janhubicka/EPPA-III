import glob,zipfile,gzip,json,hashlib,collections,sys,subprocess
from pathlib import Path
inventory=json.loads(Path(sys.argv[1]).read_text())
root=Path(sys.argv[2]);root.mkdir(parents=True,exist_ok=True)
files=[]
for item in inventory:
    folder=root/str(item['batch']);folder.mkdir(exist_ok=True)
    name='order49-pilot-checkpoint.zip' if item['batch']==-1 else f"order49-part-{item['part']}.zip"
    p=folder/name
    if not p.exists():
        subprocess.run(['gh','release','download',item['tag'],'--repo','janhubicka/EPPA-III','--pattern',name,'--dir',str(folder)],check=True)
    with p.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==item['sha256']
    files.append(str(p))
ordinals=set();canon=set();hosts=set();counts=collections.Counter();pairs={}
for f in files:
 with zipfile.ZipFile(f) as z:
  m=json.loads(z.read('manifest.json')); gs=gzip.decompress(z.read('source-groups.jsonl.gz')).splitlines();rs=gzip.decompress(z.read('results.jsonl.gz')).splitlines()
  cache={}
  for l in rs:
   r=json.loads(l);assert r['host_graph6'] not in cache;cache[r['host_graph6']]=r;assert r['status']=='complete' or (r['status']=='timeout' and m.get('batch')==4)
  for l in gs:
   g=json.loads(l); i=g['ordinal']; rows=g['rows']
   if i in ordinals:
    assert i==402189
    counts['superseded_timeout']+=1
   ordinals.add(i)
   cc=tuple(x['canonical'] for x in rows)
   if i in pairs:assert pairs[i]==cc
   pairs[i]=cc
   for x in rows:
    r=cache[x['graph6']];assert r['canonical_graph6']==x['canonical'] and (r.get('witnesses') or (i==402189 and r['status']=='timeout'))
  counts['parts']+=1
for i,cs in pairs.items():
 counts['singleton' if len(cs)==1 else 'pair']+=1
 for c in cs:
  assert c not in canon;canon.add(c)
assert ordinals==set(range(408410)) and len(canon)==816730
assert counts['singleton']==90 and counts['pair']==408320
print(dict(counts), 'unique_groups',len(ordinals),'unique_canonical',len(canon))
