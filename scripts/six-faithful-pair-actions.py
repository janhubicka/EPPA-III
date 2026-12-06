"""All relevant faithful actions of S7 and A8/S8 with blocks of size b-1."""
import itertools,importlib.util,sys
from pathlib import Path
spec=importlib.util.spec_from_file_location('b2',Path(__file__).with_name('six-block2-lifts.py'));b2=importlib.util.module_from_spec(spec);spec.loader.exec_module(b2)
def compose(a,b):return tuple(b[x] for x in a)
def inverse(a):return tuple(a.index(i) for i in range(len(a)))
def closure(gens,n):
 e=tuple(range(n));S={e};ls=[e]
 for x in ls:
  for y in gens:
   z=compose(x,y)
   if z not in S:S.add(z);ls.append(z)
 return frozenset(S)
def index6():
 S=list(itertools.permutations(range(6)));e=tuple(range(6));g=tuple(b2.perm('(1,2,3,4,5)',6))
 hs=[]
 for t in S:
  if t==e or compose(t,t)!=e:continue
  H=closure([g,t],6)
  if len(H)!=120:continue
  if any(H==frozenset(compose(compose(x,h),inverse(x)) for h in J) for J in hs for x in S):continue
  hs.append(H)
 assert len(hs)==2
 return hs
def induced(G,H,gens):
 pos={};reps=[]
 for x in sorted(G):
  if x in pos:continue
  k=len(reps);reps.append(x)
  for h in H:pos[compose(h,x)]=k
 assert len(pos)==len(G) and len(reps)*len(H)==len(G)
 return [[pos[compose(x,g)] for x in reps] for g in gens]
def emit(out,name,gens,n):
 a,o=b2.orbital(n,gens);print(name,n,o)
 for i,(d,sym) in enumerate(o):
  if not sym:continue
  A=[sum(1<<v for v in range(n) if a[u][v]==i) for u in range(n)]
  print(name+'-'+str(i),n,*A,file=out)
def main():
 with open(sys.argv[1],'w') as out:
  G=list(itertools.permutations(range(7)));gens=[tuple(b2.perm('(1,2)',7)),tuple(b2.perm('(1,2,3,4,5,6,7)',7))]
  for i,H in enumerate(index6()):
   H=[(*p,6) for p in H];gp=induced(G,H,gens);assert len(gp[0])==42
   emit(out,'S7-index6-'+str(i),gp,42)
  S6=list(itertools.permutations(range(6)))
  g6=[tuple(b2.perm('(1,2)',6)),tuple(b2.perm('(1,2,3,4,5,6)',6))]
  for name,gg in [('A4',[b2.perm('(1,2,3)',6),b2.perm('(1,2,4)',6)]),('S3xS2',[b2.perm('(1,2,3)',6),b2.perm('(1,2)',6),b2.perm('(4,5)',6)])]:
   H=closure([tuple(x) for x in gg],6);assert len(H)==12 and all(x[5]==5 for x in H)
   gp=induced(S6,H,g6);assert len(gp[0])==60
   emit(out,'S6-index10-'+name,gp,60)
  # A8 orbitals cover both A8 and S8: any S8-invariant graph is a union
  # of A8 orbital graphs, and both actions have identical ordered pair orbitals.
  vs=list(itertools.permutations(range(8),2));idx={x:i for i,x in enumerate(vs)}
  g=[b2.perm('(1,2,'+str(i)+')',8) for i in range(3,9)]
  gp=[[idx[(p[x],p[y])] for x,y in vs] for p in g];emit(out,'A8-ordered-pairs',gp,56)
  g.append(b2.perm('(1,2)',8));gp2=[[idx[(p[x],p[y])] for x,y in vs] for p in g]
  assert b2.orbital(56,gp)[0]==b2.orbital(56,gp2)[0]
if __name__=='__main__':main()
