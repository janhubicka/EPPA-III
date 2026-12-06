"""Exact finite algebraic upper-bound calculation for seven-vertex graphs."""
import itertools,json,collections,sys
from pathlib import Path
from functools import lru_cache
n=7
edges=list(itertools.combinations(range(n),2))
edges=sorted(edges,key=lambda ij:(ij[1],ij[0]))
def adj(mask):
 A=[0]*n
 for k,(i,j) in enumerate(edges):
  if mask>>k&1:A[i]|=1<<j;A[j]|=1<<i
 return A
def submask(A,vs):
 return sum((A[vs[i]]>>vs[j]&1)<<k for k,(i,j) in enumerate((i,j) for j in range(1,len(vs)) for i in range(j)))
@lru_cache(None)
def canon(k,m):
 es=[(i,j) for j in range(1,k) for i in range(j)];a=[0]*k
 for h,(i,j) in enumerate(es):
  if m>>h&1:a[i]|=1<<j;a[j]|=1<<i
 return min(submask(a,vs) for vs in itertools.permutations(range(k)))
EVEN=[x for x in range(1<<n) if x.bit_count()%2==0]
def parity(x):return x.bit_count()%2
def radical(A):
 return [v for v in EVEN if len({parity(v&a) for a in A})==1]
def q(A,x):
 return sum(bool(A[i]>>j&1) for i,j in edges if x>>i&1 and x>>j&1)%2
def spaces(rad):
 seen={frozenset([0])};ls=list(seen)
 for K in ls:
  for x in rad:
   if x in K:continue
   L=K|{y^x for y in K}
   if L not in seen:seen.add(L);ls.append(L)
 return ls
def upper(mask):
 best=None
 for comp in [0,1]:
  A=adj(mask^(((1<<21)-1) if comp else 0));rad=radical(A)
  r=6-(len(rad).bit_length()-1)
  if r<4:continue # rank >=4 in at least one orientation; keep low-rank if useful separately
  groups=collections.defaultdict(set)
  for s in EVEN:
   if s:vs=[i for i in range(n) if s>>i&1];groups[len(vs),canon(len(vs),submask(A,vs))].add(s)
  orbs={s:S for S in groups.values() for s in S}
  # A residual polar radical S may remain after adjoining dual
  # partners to the other radical vectors. K is the quotient kernel.
  # Both subspaces must be invariant under partial maps.
  sp=[K for K in spaces(rad) if all(orbs[x]<=K for x in K if x)]
  for K in sp:
   if any(x.bit_count()==2 or q(A,x) for x in K):continue
   d=6-(len(K).bit_length()-1)
   for S in sp:
    if not K<=S:continue
    ambient=d+(len(rad).bit_length()-len(S).bit_length())
    order=2**ambient
    cand={'order':order,'complement':bool(comp),'mode':'quadratic-degenerate','rank':r,'kernel':sorted(K),'radical':sorted(S),'ambient':ambient}
    if not best or order<best['order']:best=cand
 return best
if __name__=='__main__':
 d=json.loads(Path(sys.argv[1]).read_text())
 out=[]
 for z in d:
  u=upper(z['mask']);assert u is not None
  z['algebraic']=u;out.append(z)
 hist=collections.Counter(x['algebraic']['order'] for x in out)
 combined=collections.Counter(min(x['algebraic']['order'],(x['certificate'] or {'order':999})['order']) for x in out)
 print('algebraic upper histogram',sorted(hist.items()))
 print('combined upper histogram',sorted(combined.items()))
 print('hardest', [x['graph6'] for x in out if min(x['algebraic']['order'],(x['certificate'] or {'order':999})['order'])==max(combined)])
 assert all(x['algebraic']['order']<=256 for x in out)
 Path(sys.argv[2]).write_text(json.dumps(out))
