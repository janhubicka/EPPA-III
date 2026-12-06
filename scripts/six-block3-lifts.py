from pathlib import Path
import itertools,sys,math
# Same field and PSL projective generator helpers.
import importlib.util
spec=importlib.util.spec_from_file_location('block2',Path(__file__).parent/'six-block2-lifts.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);field=mod.field;projective=mod.projective;orbital=mod.orbital
def kernel3(rows,n):
 # sparse-ish exact mod-3 elimination; use packed two-bitsets to accelerate
 # Rows are (ones,twos), disjoint masks. Addition modulo 3.
 def add(a,b):
  x,y=a;u,v=b;z=(x|y);w=(u|v)
  return ((x&~w)|(u&~z)|(y&v),(y&~w)|(v&~z)|(x&u))
 def neg(a):return a[1],a[0]
 piv={}
 for a in rows:
  while a[0] or a[1]:
   p=(a[0]|a[1]).bit_length()-1
   if p not in piv:
    if a[1]>>p&1:a=neg(a)
    piv[p]=a;break
   a=add(a,neg(piv[p]) if a[0]>>p&1 else piv[p])
 basis=[]
 for i in range(n):
  if i in piv:continue
  x,y=1<<i,0
  for p,(a,b) in sorted(piv.items()):
   value=((x&a).bit_count()+2*(x&b).bit_count()+2*(y&a).bit_count()+(y&b).bit_count())%3
   if value==1:y|=1<<p
   elif value==2:x|=1<<p
  basis.append((x,y))
 assert len(basis)<=8, len(basis)
 vals=[(0,0)]
 for a in basis:vals += [add(x,y) for x in vals for y in (a,neg(a))]
 return vals,len(basis)
def cyclic_lifts(n,gens):
 # Complete orbital. Gauge signs from root 0 to every other point to 0.
 E=list(itertools.combinations(range(1,n),2));idx={e:i for i,e in enumerate(E)}
 def sv(i,j):
  if i==0 or j==0:return (0,0)
  sign=i<j;e=idx[tuple(sorted((i,j)))]
  return (1<<e,0) if sign else (0,1<<e)
 def plus(a,b):
  x,y=a;u,v=b;z=x|y;w=u|v
  return ((x&~w)|(u&~z)|(y&v),(y&~w)|(v&~z)|(x&u))
 def sm(i,j,k):return plus(plus(sv(i,j),sv(j,k)),sv(k,i))
 def rows():
  for p in gens:
   for i,j in E:
    a=sm(0,i,j);b=sm(p[0],p[i],p[j]);yield plus(a,(b[1],b[0]))
 vals,dim=kernel3(rows(),len(E))
 for x,y in vals:
  A=[0]*(3*n)
  for i,j in itertools.combinations(range(n),2):
   s=0 if i==0 else int(bool(x>>idx[i,j]&1))+2*int(bool(y>>idx[i,j]&1))
   for b in range(3):
    u=3*i+b;v=3*j+(b+s)%3;A[u]|=1<<v;A[v]|=1<<u
  yield dim,A
def cosets(q):
 # SL(2,q) acting on nonzero vectors modulo scalars of index 3.
 add,mul,basis=field(q);assert (q-1)%3==0
 C={mul(mul(x,x),x) for x in range(1,q)}
 assert len(C)==(q-1)//3
 def norm(v):return min((mul(a,v[0]),mul(a,v[1])) for a in C)
 vs=sorted({norm(v) for v in itertools.product(range(q),repeat=2) if any(v)});idx={v:i for i,v in enumerate(vs)}
 assert len(vs)==3*(q+1)
 gens=[]
 for a in basis:
  gens.append([idx[norm((x,add(y,mul(a,x))))] for x,y in vs])
  gens.append([idx[norm((add(x,mul(a,y)),y))] for x,y in vs])
 n=len(vs);a,o=orbital(n,gens)
 # Full P0-invariant symmetric graphs are unions of self-paired or paired orbital pairs.
 parts=[];used=set()
 for i in range(len(o)):
  if i in used:continue
  u,v=next((u,v) for u in range(n) for v in range(n) if a[u][v]==i)
  j=a[v][u];parts.append({i,j});used|={i,j}
 assert len(parts)<=14
 # Complement orientations tested by screen. No need restrict within-block edges.
 for m in range(1,1<<(len(parts)-1)):
  ss=set().union(*(s for k,s in enumerate(parts) if m>>k&1))
  yield len(parts),[sum(1<<v for v in range(n) if a[u][v] in ss) for u in range(n)]
def main():
 with open(sys.argv[1],"w") as out:
  hosts={};count=0
  for q in [13,16,19]:
   gens,n=projective(2,q);assert n==q+1
   for dim,A in cyclic_lifts(n,gens):
    count+=1;print('cyclic',q,dim,flush=True);hosts.setdefault(tuple(A),f'block3-cyclic-{q}-{count}')
   for rank,A in cosets(q):
    count+=1;hosts.setdefault(tuple(A),f'block3-coset-{q}-{count}')
   print('cosets',q,'symmetric-orbits',rank,flush=True)
  # The alternating quotient A_b has all cyclic-lift triangle sums zero:
  # a transposition within a triple is realised by an even permutation
  # exchanging two other points; same holds for all q if 3trans.
  for A,name in hosts.items():print(name,len(A),*A,file=out)
  print('distinct-labelled',len(hosts))
  assert len(hosts)==24
if __name__=="__main__":main()
