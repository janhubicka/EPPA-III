"""Generate graph6 from connection masks and independently check every canonical graph.
No EPPA solve or publication; graph-index is a frozen exact native canonicalizer.
"""
import argparse,json,os,subprocess,hashlib,sys,itertools,collections
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument('--workdir',type=Path,required=True)
ap.add_argument('--graph-index',type=Path,required=True)
ap.add_argument('--native-lib',type=Path)
args=ap.parse_args()
p=args.workdir.resolve()
def n(v):return (- (v//7))%7*7+(- (v%7))%7
rep={};k=0
for v in range(1,49):
 if v<n(v):rep[v]=rep[n(v)]=k;k+=1
assert k==24
def bits(group):
 pairs=[]
 for j in range(1,49):
  for i in range(j):
   if group=='C':d=j-i;z=min(d,49-d)-1
   else:d=((j//7-i//7)%7)*7+(j%7-i%7)%7;z=rep[d]
   pairs.append(z)
 return [pairs[i:i+6] for i in range(0,len(pairs),6)]
# 1176 bits, exactly 196 groups of six. Precompute per-bit graph6 packs.
# Build graph6 from 24 precomputed arbitrary precision bit patterns.
masks={}
for g in ['C','E']:
 t=[0]*24
 for chunk in bits(g):
  for z in range(24):
   t[z]=(t[z]<<6)|sum(1<<(5-i) for i,v in enumerate(chunk) if v==z)
 masks[g]=t
# lookup packing per byte from the 24-bit input mask
table={}
for g in masks:
 table[g]=[[sum(masks[g][j*8+i] for i in range(8) if b>>i&1) for b in range(256)] for j in range(3)]
# convert 196 6-bit groups to ASCII using byte lookup in chunks (direct big integers)
ascii_table=[bytes((63+(x>>6),63+(x&63))) for x in range(4096)]
def g6(group,m):
 a=table[group];x=a[0][m&255]|a[1][m>>8&255]|a[2][m>>16]
 return 'p'+b''.join(ascii_table[(x>>i)&4095] for i in range(1176-12,-1,-12)).decode('ascii')
binary=str(args.graph_index.resolve())
env=dict(os.environ)
if args.native_lib:
 env['LD_LIBRARY_PATH']=str(args.native_lib.resolve())
seen=set();count=0;self_count=0;degree=collections.Counter();dig=hashlib.sha256();out=p/'canonical-pairs.jsonl';tmp=p/'canonical-pairs.tmp'
with (p/'pairs.txt').open() as f,tmp.open('wb') as w:
 while True:
  part=list(itertools.islice(f,256))
  if not part:break
  specs=[(g,int(a),int(b)) for g,a,b in (x.split() for x in part)]
  labels=[g6(g,x) for g,a,b in specs for x in (a,b)]
  proc=subprocess.run([binary],input='\n'.join(labels)+'\n',text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,env=env,timeout=120)
  native=[json.loads(l) for l in proc.stdout.splitlines()]
  assert len(native)==len(labels)
  for i,(g,m,c) in enumerate(specs):
   a,b=native[2*i:2*i+2];assert a['graph6']==labels[2*i] and b['graph6']==labels[2*i+1]
   assert a['edges']==49*m.bit_count() and b['edges']==49*c.bit_count()
   assert a['canonical']==b['complement_canonical'] and b['canonical']==a['complement_canonical']
   a,b=a['canonical'],b['canonical']
   assert (a==b)==(m==c)
   assert a not in seen;seen.add(a);degree[2*m.bit_count()]+=1
   if a!=b:
    assert b not in seen;seen.add(b);degree[2*c.bit_count()]+=1
   else:self_count+=1
   r=(json.dumps([a,b],separators=(',',':'))+'\n').encode();dig.update(r);w.write(r)
   count+=1
  if count%16384==0:print('verified',count,'work units',file=sys.stderr,flush=True)
 assert count==408410 and len(seen)==816730 and self_count==90
 assert all(degree[k]==degree[48-k] for k in degree)
 assert list(degree[k] for k in range(0,49,2))==[1,2,15,103,526,2080,6577,16868,35825,63649,95460,121458,131602,121458,95460,63649,35825,16868,6577,2080,526,103,15,2,1]
tmp.rename(out)
print(json.dumps(dict(work_units=count,graphs=len(seen),self_complementary=self_count,degree_counts=dict(sorted(degree.items())),canonical_pairs_sha256=dig.hexdigest(),bytes=out.stat().st_size),indent=2))
