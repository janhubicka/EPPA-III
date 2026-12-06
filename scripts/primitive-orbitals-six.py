import json,itertools,re,collections,math,hashlib,sys
from pathlib import Path
def split(s):
 out=[];at=0;depth=0;quoted=False
 for i,c in enumerate(s):
  if c=='"':quoted=not quoted
  if quoted:continue
  if c in '[(':depth+=1
  elif c in '])':depth-=1
  elif c==',' and depth==0:out.append(s[at:i].strip());at=i+1
 assert depth==0 and not quoted
 return out+[s[at:].strip()]
def perm(s,n):
 p=list(range(n))
 for x in re.findall(r'\(([^()]*)\)',s):
  if not x:continue
  c=[int(j)-1 for j in x.split(',')]
  assert len(c)==len(set(c)) and all(0<=i<n for i in c)
  for i,j in zip(c,c[1:]+c[:1]):p[i]=j
 return p
def orbital(n,gens):
 for g in gens:assert sorted(g)==list(range(n))
 todo=[0];seen={0}
 for u in todo:
  for p in gens:
   if p[u] not in seen:seen.add(p[u]);todo.append(p[u])
 assert len(seen)==n
 a=[[-1]*n for _ in range(n)];o=[]
 for j in range(1,n):
  if a[0][j]>=0:continue
  k=len(o);S=[(0,j)];a[0][j]=k
  for u,v in S:
   for p in gens:
    x,y=p[u],p[v]
    if a[x][y]==-1:a[x][y]=k;S.append((x,y))
    else:assert a[x][y]==k
  assert len(S)%n==0
  o.append((len(S)//n,a[j][0]==k))
 assert all(a[i][j]>=0 for i in range(n) for j in range(n) if i!=j)
 return a,o
def make(n,line):
 f=split(line[1:-1])
 if f[0]=='"Prime"':
  d=int(f[1]);r=next(x for x in range(1,n) if len({pow(x,j,n) for j in range(n-1)})==n-1)
  return [[(i+1)%n for i in range(n)],[(i*pow(r,(n-1)//d,n))%n for i in range(n)]],[d]*((n-1)//d)
 if f[0] in ['"Alt"','"Sym"','"PSL"','"PGL"','"PSigmaL"','"PGammaL"']:
  return None,[n-1] # natural/projective 2-transitive action
 if f[0]=='"sets"':
  a=json.loads(line);_,(typ,m),k=a
  vs=list(itertools.combinations(range(m),k));assert len(vs)==n
  idx={x:i for i,x in enumerate(vs)}
  perms=[perm(f'(1,2,{i+1})',m) for i in range(2,m)]
  if typ=='Sym':perms.append(perm('(1,2)',m))
  return [[idx[tuple(sorted(p[i] for i in v))] for v in vs] for p in perms],sorted(math.comb(k,j)*math.comb(m-k,k-j) for j in range(k))
 sizes=sorted(x for x,m in json.loads(f[4]) for _ in range(m))
 assert len(f)==9,(n,f)
 g=f[8]
 if g.startswith('Z(7)^0*'):
  assert n==49
  M=json.loads(g.split('*',1)[1]);vs=list(itertools.product(range(7),repeat=2));idx={x:i for i,x in enumerate(vs)}
  gens=[[idx[((x+1)%7,y)] for x,y in vs],[idx[(x,(y+1)%7)] for x,y in vs]]
  for mat in M:gens.append([idx[((x*mat[0][0]+y*mat[1][0])%7,(x*mat[0][1]+y*mat[1][1])%7)] for x,y in vs])
  return gens,sizes
 if g.startswith('["4c"'):
  assert n==49
  vs=list(itertools.product(range(7),repeat=2));idx={x:i for i,x in enumerate(vs)}
  _,els=split(g[1:-1]);gens=[]
  for el in split(els[1:-1]):
   f=split(el[1:-1]);assert len(f)==3
   p=[perm(f[0],7),perm(f[1],7)];sigma=perm(f[2],2)
   a=[]
   for v in vs:
    w=[0]*2
    for i in range(2):w[sigma[i]]=p[i][v[i]]
    a.append(idx[tuple(w)])
   gens.append(a)
  return gens,sizes
 assert g.startswith('[('),(n,g)
 return [perm(x,n) for x in split(g[1:-1])],sizes
# The pinned upstream PrimGrp data are read as input, not copied into this project.
assert len(sys.argv)==3, "usage: primitive-orbitals-six.py gps1.g orbital-graphs.txt"
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
source=raw.decode()
data={}
for n in range(40,64):
 m=re.search(r"PRIMGRP\["+str(n)+r"\]:=\[([\s\S]*?)\n\];",source)
 assert m,n
 data[n]=[x.removesuffix(',') for x in m[1].strip().splitlines()]
counts={}
with open(sys.argv[2],'w') as f:
 for key,lines in data.items():
  n=int(key);total=eligible=graphs=0
  for i,line in enumerate(lines,1):
   total+=1
   gens,sizes=make(n,line)
   if gens is None:continue
   a,o=orbital(n,gens)
   assert sorted(s for s,ss in o)==sizes,(n,i,o,sizes)
   ss=[j for j,(k,ok) in enumerate(o) if ok]
   if len(ss)<2:continue
   eligible+=1
   for j in ss:
    g=[sum(1<<v for v in range(n) if a[u][v]==j) for u in range(n)]
    assert all(((g[u]>>v)&1)==((g[v]>>u)&1) for u in range(n) for v in range(n))
    print(f'prim{n}-{i}-{j}',n,*g,file=f);graphs+=1
  counts[n]=(total,eligible,graphs)
 print(counts)
 print('groups',sum(x[0] for x in counts.values()),'eligible',sum(x[1] for x in counts.values()),'graphs',sum(x[2] for x in counts.values()))
assert sum(x[0] for x in counts.values())==188
assert sum(x[1] for x in counts.values())==86
assert sum(x[2] for x in counts.values())==445
