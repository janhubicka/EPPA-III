import itertools as it,collections,sympy as S
from importlib.machinery import SourceFileLoader
v=SourceFileLoader('v',str(__import__('pathlib').Path(__file__).with_name('verify-seven-lower96.py'))).load_module()
A=v.A;N=128
def row(U,p):return [int(t&U==p) for t in range(N)]
E=[];seen={}
# Only one equality for each isomorphic marked subset or profile.
for U in range(1,N):
 I=v.verts(U);n=len(I)
 for p in range(N):
  if p&~U:continue
  key=min((sum(((A[T[i]]>>T[j])&1)<<k for k,(i,j) in enumerate((i,j) for j in range(1,n) for i in range(j))),sum(((p>>T[i])&1)<<i for i in range(n))) for T in it.permutations(I))
  key=(n,*key)
  a=row(U,p)
  if key in seen:
   diff=[x-y for x,y in zip(a,seen[key])]
   if any(diff):E.append(diff)
  else:seen[key]=a
# Slack coordinates: h-96, then the two lower-bound defects, then 24 selected-profile defects.
ts=[t for t,c in enumerate(v.co) if c<3];W=3+len(ts)
M=[e+[0]*(W+1) for e in E]
def param(r,i,b):
 y=[0]*W;y[i]=-1
 return r+y+[b]
M.append(param([1]*N,0,96))
for i,(U,p,b,w) in enumerate(v.lower,1):M.append(param(row(U,p),i,b))
for i,t in enumerate(ts,3):
 r=[0]*N;r[t]=1;M.append(param(r,i,v.counts[t]))
print('rref',len(M),len(M[0]),flush=True)
T,piv=S.Matrix(M).rref()
print('pivots',len(piv),piv[-15:],flush=True)
free=[i for i in range(N) if i not in piv]
rows=[]
for i,j in enumerate(piv):
 if j>=N:
  rows.append(('eq',[(k-N,T[i,k]) for k in range(N,N+W) if T[i,k]],T[i,N+W]));continue
 den=S.ilcm(*[x.q for x in T.row(i)])
 if den>1:
  cf=[(k,int(den*T[i,k])) for k in free if T[i,k]]
  cs=[(k-N,int(den*T[i,k])) for k in range(N,N+W) if T[i,k]]
  rows.append(('mod',int(den),j,cf,cs,int(den*T[i,N+W])))
print('free',free,'mod rows',len(rows),flush=True)
# Keep exact affine expressions for every profile, scaled to integers.
expressions=[]
for j in range(N):
 if j in free:
  expressions.append((1,[int(j==k) for k in free],[0]*W,0));continue
 i=piv.index(j);den=int(S.ilcm(*[x.q for x in T.row(i)]))
 expressions.append((den,[-int(den*T[i,k]) for k in free],[-int(den*T[i,N+k]) for k in range(W)],int(den*T[i,N+W])))
# Enumerate nonnegative assignments in a small weighted slack simplex.
def assignments(weights,s,i=0):
 if i==len(weights):
  if s==0:yield []
  return
 for x in range(s//weights[i]+1):
  for a in assignments(weights,s-x*weights[i],i+1):yield [x]+a
def ceildiv(a,b):return -((-a)//b)
def solve(xexpr,H):
 # xexpr = (den, integer coefficients, constant), x = (a.z+b)/den.
 # Inequality lower <= x <= H and congruence a.z+b == 0 mod den.
 iq={};mod=[]
 for j,(den,a,b) in enumerate(xexpr):
  for sign,bd in [(1,H*den-b),(-1,b-v.counts[j]*den)]:
   key=tuple(sign*x for x in a);iq[key]=min(iq.get(key,bd),bd)
  if den>1:mod.append((den,a,b))
 iq=[(a,b) for a,b in iq.items()]
 visits=0
 def rec(L,U):
  nonlocal visits
  visits+=1
  if visits>200000:return 'cap'
  changed=True
  while changed:
   changed=False
   for a,b in iq:
    mn=sum(c*(L[i] if c>=0 else U[i]) for i,c in enumerate(a))
    if mn>b:return None
    for i,c in enumerate(a):
     if c>0:
      x=L[i]+(b-mn)//c
      if x<U[i]:U[i]=x;changed=True
     elif c<0:
      x=U[i]-((b-mn)//(-c))
      if x>L[i]:L[i]=x;changed=True
     if L[i]>U[i]:return None
   for d,a,b in mod:
    # If all unfixed coeffs divisible by d, residue fixed.
    c=b+sum(t*L[i] for i,t in enumerate(a))
    if all(L[i]==U[i] or t%d==0 for i,t in enumerate(a)) and c%d:return None
  if L==U:
   if all((b+sum(t*x for t,x in zip(a,L)))%d==0 for d,a,b in mod):return L
   return None
  k=min((i for i in range(len(L)) if L[i]<U[i]),key=lambda i:U[i]-L[i])
  for x in range(L[k],U[k]+1):
   a=L[:];b=U[:];a[k]=b[k]=x
   ans=rec(a,b)
   if ans is not None:return ans
  return None
 ans=rec([0]*len(free),[H]*len(free))
 return ans,visits
for H in (96,97,98):
 rs=3*(H-96);c=0;surv=0;survmod=0;nodes=0;solutions=0;caps=0
 for y in assignments([2,6]+[3-v.co[t] for t in ts],rs):
  c+=1;y=[H-96]+y
  if any(sum(y[k]*a for k,a in r[1])!=r[2] for r in rows if r[0]=='eq'):continue
  surv+=1
  if any((r[5]-sum(y[k]*a for k,a in r[4]))%r[1] for r in rows if r[0]=='mod' and all(x%r[1]==0 for _,x in r[3])):continue
  survmod+=1
  xx=[(d,a,b+sum(x*t for x,t in zip(sc,y))) for d,a,sc,b in expressions]
  ans,nodes1=solve(xx,H);nodes+=nodes1
  if ans=='cap':caps+=1
  elif ans is not None:
   solutions+=1
   print('profile solution',H,y,ans,flush=True)
   break
 print('H',H,'assignments',c,'eq',surv,'mod',survmod,'nodes',nodes,'solutions',solutions,'caps',caps,flush=True)

 assert solutions==0 and caps==0
