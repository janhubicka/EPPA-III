from pathlib import Path
import itertools,sys,math,re,importlib.util
spec=importlib.util.spec_from_file_location('block2',Path(__file__).parent/'six-block2-lifts.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
def kernel(rows,n,p):
 piv={}
 for a in rows:
  a=a[:]
  while any(a):
   k=max(i for i,x in enumerate(a) if x)
   if k not in piv:
    u=pow(a[k],-1,p);piv[k]=[(x*u)%p for x in a];break
   u=a[k];a=[(x-u*y)%p for x,y in zip(a,piv[k])]
 basis=[]
 for j in range(n):
  if j in piv:continue
  a=[0]*n;a[j]=1
  for k,b in sorted(piv.items()):a[k]=-sum(x*y for x,y in zip(a,b))%p
  basis.append(a)
 assert len(basis)<=5
 return [[sum(c*b[i] for c,b in zip(cs,basis))%p for i in range(n)] for cs in itertools.product(range(p),repeat=len(basis))],len(basis)
def cyclic(n,p,gens):
 E=list(itertools.combinations(range(1,n),2));idx={e:i for i,e in enumerate(E)}
 def row(*triangles):
  r=[0]*len(E)
  for s,(i,j,k) in triangles:
   for x,y in [(i,j),(j,k),(k,i)]:
    if x==0 or y==0:continue
    r[idx[tuple(sorted((x,y)))]]+=s*(1 if x<y else -1)
  return [x%p for x in r]
 rows=[row((1,(0,i,j)),(-1,(g[0],g[i],g[j]))) for g in gens for i,j in E]
 vals,dim=kernel(rows,len(E),p)
 assert all(sum(x*y for x,y in zip(v,r))%p==0 for v in vals for r in rows)
 print("cyclic invariant dimension",dim)
 for s in vals:
  for bits in range(1,(1<<p)-1):
   D={i for i in range(p) if bits>>i&1}
   if D!={(-i)%p for i in D}:continue
   A=[0]*(n*p)
   for i,j in itertools.combinations(range(n),2):
    c=0 if i==0 else s[idx[i,j]]
    for x in range(p):
     for d in D:
      u=p*i+x;v=p*j+(x+c+d)%p;A[u]|=1<<v;A[v]|=1<<u
   yield A
def compose(a,b):return tuple(b[i] for i in a)
def closure(gens,n):
 e=tuple(range(n));S={e};todo=[e]
 for x in todo:
  for y in gens:
   z=compose(x,y)
   if z not in S:S.add(z);todo.append(z)
 return S
def induced_cosets(gens,n):
 P=closure(gens,n);assert len(P)==660
 P0=sorted(x for x in P if x[0]==0);assert len(P0)==60
 # index five subgroup of A5 (an A4), found by exact closure
 L=None
 for a,b in itertools.combinations(P0,2):
  S=closure([a,b],n)
  if len(S)==12:L=S;break
 assert L
 # All five conjugates by P0, verifying the standard A5 index-five classification.
 conj={frozenset(compose(compose(tuple(x.index(i) for i in range(n)),y),x) for y in L) for x in P0}
 assert len(conj)==5
 cosets=[];pos={}
 for x in sorted(P):
  if x in pos:continue
  C={compose(y,x) for y in L};k=len(cosets);cosets.append(x)
  for z in C:pos[z]=k
 assert len(cosets)==55 and len(pos)==660
 g=[[pos[compose(x,y)] for x in cosets] for y in gens]
 a,o=mod.orbital(55,g);parts=[];used=set()
 for i in range(len(o)):
  if i in used:continue
  u,v=next((u,v) for u in range(55) for v in range(55) if a[u][v]==i)
  j=a[v][u];parts.append({i,j});used|={i,j}
 print("coset action symmetric-orbits",len(parts))
 for m in range(1,1<<(len(parts)-1)):
  ss=set().union(*(s for k,s in enumerate(parts) if m>>k&1))
  yield [sum(1<<v for v in range(55) if a[u][v] in ss) for u in range(55)]

def cosets(q,p):
 add,mul,basis=mod.field(q);assert (q-1)%p==0
 C={x for x in range(1,q) if powField(x,(q-1)//p,mul)==1}
 assert len(C)==(q-1)//p
 def norm(v):return min((mul(a,v[0]),mul(a,v[1])) for a in C)
 vs=sorted({norm(v) for v in itertools.product(range(q),repeat=2) if any(v)});idx={v:i for i,v in enumerate(vs)}
 assert len(vs)==p*(q+1)
 gens=[]
 for a in basis:
  gens.append([idx[norm((x,add(y,mul(a,x))))] for x,y in vs])
  gens.append([idx[norm((add(x,mul(a,y)),y))] for x,y in vs])
 n=len(vs);a,o=mod.orbital(n,gens);parts=[];used=set()
 for i in range(len(o)):
  if i in used:continue
  u,v=next((u,v) for u in range(n) for v in range(n) if a[u][v]==i)
  j=a[v][u];parts.append({i,j});used|={i,j}
 print("coset action symmetric-orbits",len(parts))
 assert len(parts)<=14
 for m in range(1,1<<(len(parts)-1)):
  ss=set().union(*(s for k,s in enumerate(parts) if m>>k&1))
  yield [sum(1<<v for v in range(n) if a[u][v] in ss) for u in range(n)]
def powField(x,e,mul):
 v=1
 for _ in range(e):v=mul(v,x)
 return v

def main():
 import hashlib
 raw=Path(sys.argv[1]).read_bytes()
 assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
 source=raw.decode()
 m=re.search(r'PRIMGRP\[11\]:=\[([\s\S]*?)\n\];',source)
 line=next(x.removesuffix(',') for x in m[1].strip().splitlines() if '"L(2, 11)"' in x)
 g,sz,_=mod.make(11,line);assert mod.orbital(11,g)[1]==[(10,True)]
 hosts={}
 for typ,ls in [('cyclic',cyclic(11,5,g)),('coset',induced_cosets(g,11))]:
  for i,A in enumerate(ls):hosts.setdefault(tuple(A),f'block5-{typ}-{i}')
 with open(sys.argv[2],'w') as out:
  for A,name in hosts.items():print(name,len(A),*A,file=out)
 assert len(hosts)==37
 print('hosts 55',len(hosts))
 m=re.search(r'PRIMGRP\[8\]:=\[([\s\S]*?)\n\];',source)
 g,sz,_=mod.make(8,m[1].strip().splitlines()[0].removesuffix(','));assert mod.orbital(8,g)[1]==[(7,True)]
 hosts={}
 for typ,ls in [('affine8',cyclic(8,5,g)),('projective8',cyclic(8,5,mod.projective(2,7)[0])),('projective12',cyclic(12,5,mod.projective(2,11)[0])),('coset12',cosets(11,5))]:
  for i,A in enumerate(ls):hosts.setdefault(tuple(A),f'block5-{typ}-{i}')
 with open(sys.argv[3],'w') as out:
  for A,name in hosts.items():print(name,len(A),*A,file=out)
 print('hosts 40/60',len(hosts))
 assert len(hosts)==75
if __name__=="__main__":main()
