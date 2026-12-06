"""Necessary quotient permutation condition, independent of block size.
Every partial automorphism on a transversal must extend in quotient action.
"""
import itertools, re, hashlib, sys, importlib.util, math
from pathlib import Path
from sympy.combinatorics import Permutation, PermutationGroup
spec=importlib.util.spec_from_file_location('b2',Path(__file__).with_name('six-block2-lifts.py'));b2=importlib.util.module_from_spec(spec);spec.loader.exec_module(b2)
targets=['F~r??']
def adj(s):
 bits=[(ord(c)-63)>>k&1 for c in s[1:] for k in range(5,-1,-1)]
 a=[[0]*7 for _ in range(7)]
 for x,(i,j) in zip(bits,((i,j) for j in range(1,7) for i in range(j))):a[i][j]=a[j][i]=x
 return a
def maps(s):
 a=adj(s);out=[]
 for k in [7,6,5,4,3]:
  for U in itertools.combinations(range(7),k):
   for V in itertools.permutations(range(7),k):
    if U==V:continue
    # Inverse is redundant; same-domain swaps prioritized.
    if set(U)==set(V) and U>V:continue
    if all(a[U[i]][U[j]]==a[V[i]][V[j]] for i in range(k) for j in range(i)):
     out.append((U,V))
 return sorted(out,key=lambda uv:(-len(uv[0]),-sum(i==j for i,j in zip(*uv))))
def exact(n,line):
 f=b2.split(line[1:-1])
 if f[0]=='"Sym"':
  return [[(i+1)%n for i in range(n)],b2.perm('(1,2)',n)]
 if f[0] in ['"PSL"','"PGL"','"PSigmaL"','"PGammaL"']:
  d,q=map(int,f[1:]);add,mul,_=b2.field(q)
  g,m=b2.projective(d,q,gl=f[0] in ['"PGL"','"PGammaL"']);assert m==n
  if f[0] in ['"PSigmaL"','"PGammaL"']:
   p=next(i for i in range(2,q+1) if q%i==0)
   inv={x:next(y for y in range(1,q) if mul(x,y)==1) for x in range(1,q)}
   def norm(v):return tuple(mul(x,inv[next(a for a in v if a)]) for x in v)
   vs=sorted({norm(v) for v in itertools.product(range(q),repeat=d) if any(v)})
   idx={v:i for i,v in enumerate(vs)}
   def frob(x):
    y=1
    for _ in range(p):y=mul(x,y)
    return y
   g.append([idx[tuple(frob(x) for x in v)] for v in vs])
  return g
 return b2.make(n,line)[0]
def screen(n,gens,s):
 G=PermutationGroup([Permutation(g) for g in gens]);a,o=b2.orbital(n,gens)
 # First necessary condition: a full swap of twins must occur.
 ps=maps(s)
 swaps=[(u,v) for u,v in ps if len(u)==7 and sum(i!=j for i,j in zip(u,v))==2]
 assert swaps
 u,v=swaps[0];pair=[i for i,j in zip(u,v) if i!=j]
 # enumerate anchors first, then twin pair, modulo P; prune by orbital clique.
 order=[i for i in range(7) if i not in pair]+pair
 def can_map(x,y):
  H=G;y=list(y)
  for i,pt in enumerate(x):
   if pt==y[i]:
    H=H.stabilizer(pt);continue
   trans=next((p for j,p in H.orbit_transversal(pt,pairs=True) if j==y[i]),None)
   if trans is None:return False
   inv=~trans;y=[inv(j) for j in y]
   H=H.stabilizer(pt)
  return True
 # Cache orbit transversal tests by ordered source/target. 
 def test(T):
  for u,v in ps:
   if not can_map(tuple(T[i] for i in u),tuple(T[i] for i in v)):return False
  return True
 def rec(H,chosen,L):
  if len(chosen)==7:
   T=[0]*7
   for i,x in zip(order,chosen):T[i]=x
   return T if test(T) else None
  remain=set(range(n))-set(chosen)
  while remain:
   x=min(remain);orb=H.orbit(x);remain-=orb
   if chosen:
    l=a[chosen[0]][x]
    if not o[l][1] or o[l][0]<6 or (L is not None and l!=L):continue
    if any(a[z][x]!=l for z in chosen):continue
   else:l=None
   # On the last two vertices, the anchor stabilizer must swap them.
   if len(chosen)==5 and len(orb)<2:continue
   if len(chosen)==6 and x not in prev_orbit(chosen):continue
   r=rec(H.stabilizer(x),chosen+[x],l)
   if r:return r
  return None
 def prev_orbit(chosen):
  H=G
  for x in chosen[:5]:H=H.stabilizer(x)
  return H.orbit(chosen[5])
 return rec(G,[],None)

if __name__=='__main__':
 raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
 for n in [13,15,21,35]:
  m=re.search(r"PRIMGRP\["+str(n)+r"\]:=\[([\s\S]*?)\n\];",raw.decode())
  for i,line in enumerate(m[1].strip().splitlines(),1):
   line=line.removesuffix(',');f=b2.split(line[1:-1])
   if f[0] in ['"Alt"','"Sym"']:continue
   g=exact(n,line);G=PermutationGroup([Permutation(x) for x in g])
   r=screen(n,g,targets[0]);print(n,i,G.order(),r,flush=True);assert r is None
