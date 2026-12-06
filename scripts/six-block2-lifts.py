"""Exact candidate lift enumeration for two-element maximal blocks."""
import json,itertools,re,collections,math,hashlib,sys
from pathlib import Path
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

def field(q):
 p=next(x for x in range(2,q+1) if q%x==0);d=0;t=q
 while t%p==0:d+=1;t//=p
 assert t==1
 if d==1:return lambda a,b:(a+b)%p,lambda a,b:a*b%p,[1]
 mod={4:[1,1],25:[2,0],27:[1,2,0],8:[1,1,0],16:[1,1,0,0]}[q]
 def digits(a):return [(a//p**i)%p for i in range(d)]
 def encode(a):return sum(x*p**i for i,x in enumerate(a))
 def add(a,b):return encode([(x+y)%p for x,y in zip(digits(a),digits(b))])
 def mul(a,b):
  z=[0]*(2*d-1)
  for i,x in enumerate(digits(a)):
   for j,y in enumerate(digits(b)):z[i+j]=(z[i+j]+x*y)%p
  for k in range(2*d-2,d-1,-1):
   for i,c in enumerate(mod):z[k-d+i]=(z[k-d+i]-z[k]*c)%p
  return encode(z[:d])
 # Check field and identity, small.
 assert all(mul(a,1)==a and len({mul(a,b) for b in range(q)})==q for a in range(1,q))
 return add,mul,[p**i for i in range(d)]
def projective(d,q,gl=False):
 add,mul,basis=field(q)
 inv={x:next(y for y in range(1,q) if mul(x,y)==1) for x in range(1,q)}
 def norm(v):return tuple(mul(x,inv[next(a for a in v if a)]) for x in v)
 vs=sorted({norm(v) for v in itertools.product(range(q),repeat=d) if any(v)});idx={v:i for i,v in enumerate(vs)}
 gens=[]
 for i in range(d):
  for j in range(d):
   if i==j:continue
   for a in basis:
    g=[]
    for v in vs:
     w=list(v);w[j]=add(v[j],mul(a,v[i]));g.append(idx[norm(w)])
    gens.append(g)
 if gl:
  # All diagonal scalars, sufficient to generate determinant classes.
  for a in range(2,q):gens.append([idx[norm((mul(a,v[0]),*v[1:]))] for v in vs])
 return gens,len(vs)
def make(n,line):
 f=split(line[1:-1])
 if f[0]=='"Prime"':
  d=int(f[1]);r=next(x for x in range(1,n) if len({pow(x,j,n) for j in range(n-1)})==n-1)
  return [[(i+1)%n for i in range(n)],[(i*pow(r,(n-1)//d,n))%n for i in range(n)]],[d]*((n-1)//d),"exact"
 if f[0] in ['"Alt"','"Sym"']:
  # A_n already 2-transitive: its invariant lift classes cover all S_n ones.
  return [perm(f'(1,2,{i+1})',n) for i in range(2,n)],[n-1],"Alt subgroup"
 if f[0] in ['"PSL"','"PGL"','"PSigmaL"','"PGammaL"']:
  # PSL is 2-transitive, so all overgroups have the same pair orbital;
  # PSL-invariant signings include every overgroup-invariant signing.
  g,m=projective(int(f[1]),int(f[2]));assert m==n
  return g,[n-1],"PSL subgroup"
 if f[0]=='"sets"':
  a=json.loads(line);_,args,k=a
  if args[0]=='PGL':
   ps,m=projective(args[1],args[2],True)
   sizes=None
  else:
   typ,m=args
   ps=[perm(f'(1,2,{i+1})',m) for i in range(2,m)]
   if typ=='Sym':ps.append(perm('(1,2)',m))
   sizes=sorted(math.comb(k,j)*math.comb(m-k,k-j) for j in range(k))
  vs=list(itertools.combinations(range(m),k));assert len(vs)==n
  idx={x:i for i,x in enumerate(vs)}
  return [[idx[tuple(sorted(p[i] for i in v))] for v in vs] for p in ps],sizes,"exact"
 sizes=sorted(x for x,m in json.loads(f[4]) for _ in range(m))
 assert len(f)==9,(n,f);g=f[8]
 if re.match(r'Z\(\d+\)\^0\*',g):
  p=int(re.match(r'Z\((\d+)\)',g)[1]);M=json.loads(g.split('*',1)[1]);d=len(M[0]);assert n==p**d
  vs=list(itertools.product(range(p),repeat=d));idx={v:i for i,v in enumerate(vs)};gens=[]
  for i in range(d):gens.append([idx[tuple((x+int(i==j))%p for j,x in enumerate(v))] for v in vs])
  for mat in M:gens.append([idx[tuple(sum(v[i]*mat[i][j] for i in range(d))%p for j in range(d))] for v in vs])
  return gens,sizes,"exact"
 if g.startswith('["4c"'):
  m=math.isqrt(n);assert m*m==n
  vs=list(itertools.product(range(m),repeat=2));idx={x:i for i,x in enumerate(vs)}
  _,els=split(g[1:-1]);gens=[]
  for el in split(els[1:-1]):
   f=split(el[1:-1]);assert len(f)==3
   p=[perm(f[0],m),perm(f[1],m)];sigma=perm(f[2],2);a=[]
   for v in vs:
    w=[0]*2
    for i in range(2):w[sigma[i]]=p[i][v[i]]
    a.append(idx[tuple(w)])
   gens.append(a)
  return gens,sizes,"exact"
 assert g.startswith('[('),(n,g)
 return [perm(x,n) for x in split(g[1:-1])],sizes,"exact"
def kernel(rows,n):
 # pivot at highest set bit; echelon rows express each pivot using lower bits
 piv={}
 for a in rows:
  while a:
   i=a.bit_length()-1
   if i not in piv:piv[i]=a;break
   a^=piv[i]
 basis=[]
 for i in range(n):
  if i in piv:continue
  x=1<<i
  for j in sorted(piv):
   if (x&piv[j]).bit_count()%2:x|=1<<j
  basis.append(x)
 assert len(basis)==n-len(piv) and len(basis)<=18,("invariant space too large",len(basis))
 return basis
def combinations_xor(basis):
 vals=[0]
 for a in basis:vals += [x^a for x in vals]
 return vals
def lifts(n,gens,L):
 E=[(i,j) for i in range(n) for j in range(i+1,n) if L[i][j]];idx={e:i for i,e in enumerate(E)}
 def ei(i,j):return idx[tuple(sorted((i,j)))]
 N=[[j for j in range(n) if L[i][j]] for i in range(n)]
 # Connected by primitivity; spanning-tree paths in edge bitset.
 paths={0:0};todo=[0];tree=set()
 for i in todo:
  for j in N[i]:
   if j not in paths:
    e=ei(i,j);tree.add(e);paths[j]=paths[i]^(1<<e);todo.append(j)
 assert len(paths)==n
 variables={j:i for i,j in enumerate(k for k in range(len(E)) if k not in tree)}
 var=[1<<variables[i] if i in variables else 0 for i in range(len(E))]
 cycles=[paths[i]^paths[j]^(1<<ei(i,j)) for i,j in E if ei(i,j) not in tree]
 def rows_match():
  for p in gens:
   dif=[var[k]^var[ei(p[i],p[j])] for k,(i,j) in enumerate(E)]
   for c in cycles:
    z=0
    while c:
     bit=c&-c;z^=dif[bit.bit_length()-1];c^=bit
    yield z
 bm=kernel(rows_match(),len(variables))
 for s in combinations_xor(bm):
  A=[0]*(2*n)
  for k,(i,j) in enumerate(E):
   b=int(bool(s&var[k]))
   for x in [0,1]:
    u=2*i+x;v=2*j+(x^b);A[u]|=1<<v;A[v]|=1<<u
  yield "matching",len(bm),A
 # Unique edge: gauge one distinguished endpoint at each block.
 root=[x[0] for x in N];keys=[(i,j) for i in range(n) for j in N[i] if j!=root[i]]
 variable={k:1<<i for i,k in enumerate(keys)}
 def v(i,j):return variable.get((i,j),0)
 def rows_unique():
  for p in gens:
   for i in range(n):
    ref=root[i];z=v(i,ref)^v(p[i],p[ref])
    for j in N[i]:yield z^v(i,j)^v(p[i],p[j])
 bu=kernel(rows_unique(),len(keys))
 for s in combinations_xor(bu):
  A=[0]*(2*n)
  for i,j in E:
   u=2*i+int(bool(s&v(i,j)));w=2*j+int(bool(s&v(j,i)));A[u]|=1<<w;A[w]|=1<<u
  # Actual witness is vertex-transitive. Irregular reductions cannot occur.
  if len({a.bit_count() for a in A})==1:yield "unique",len(bu),A
def main():
 raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
 source=raw.decode();total=0;allhosts=0;dedup={};counts={}
 with open(sys.argv[2],"w") as out:
  for n in range(20,32):
   m=re.search(r"PRIMGRP\["+str(n)+r"\]:=\[([\s\S]*?)\n\];",source);assert m
   cnt=collections.Counter();groups=0
   for i,line in enumerate(m[1].strip().splitlines(),1):
    line=line.removesuffix(',');gens,sizes,mode=make(n,line)
    a,o=orbital(n,gens)
    if sizes is not None:assert sorted(s for s,_ in o)==sizes,(n,i,o,sizes)
    groups+=1;total+=1
    for j,(s,sym) in enumerate(o):
     if not sym or s<5:continue # six distinct selected blocks must be a clique of this orbital
     L=[[a[u][v]==j for v in range(n)] for u in range(n)]
     # Cheap exact clique feasibility, using a fixed root.
     def clique(S,k):
      if k==0:return True
      while len(S)>=k:
       u=S[0];S=S[1:]
       if clique([v for v in S if L[u][v]],k-1):return True
      return False
     if not clique([v for v in range(1,n) if L[0][v]],5):continue
     cnt['orbitals']+=1
     for typ,dim,A in lifts(n,gens,L):
      cnt[typ]+=1;allhosts+=1
      key=tuple(A)
      if key not in dedup:
       name=f"block2-{n}-{i}-{j}-{typ}-{cnt[typ]}"
       dedup[key]=name
       print(name,2*n,*A,file=out)
   counts[n]=(groups,dict(cnt));print(n,counts[n],flush=True)
 print("groups",total,"lifts",allhosts,"distinct-labelled",len(dedup))
 assert (total,allhosts,len(dedup))==(117,199,53)
if __name__=="__main__":main()
