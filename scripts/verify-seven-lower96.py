"""Exact certificate: eppa(F~r??) >= 96.
Inputs: eppa(E}??)=56, eppa(D{_)=27.
"""
from itertools import permutations
from collections import Counter
G='F~r??'
A=[0]*7
for k,(i,j) in enumerate((i,j) for j in range(1,7) for i in range(j)):
    if (ord(G[1+k//6])-63)>>(5-k%6)&1:A[i]|=1<<j;A[j]|=1<<i
def verts(U):return [i for i in range(7) if U>>i&1]
def iso_marked(U,p,V,q):
    I,J=verts(U),verts(V)
    if len(I)!=len(J):return False
    return any(all((p>>i&1)==(q>>j&1) for i,j in zip(I,T)) and
       all((A[I[i]]>>I[j]&1)==(A[T[i]]>>T[j]&1) for i in range(len(I)) for j in range(i))
       for T in permutations(J))
# (U,p,V,q,coefficient), scaled by 3.
E=[
(4,0,1,0,-3),(8,0,1,0,-2),(24,24,20,20,-1),
(44,12,28,12,3),(44,40,28,20,-3),(67,65,28,20,5),
(67,67,28,28,5),(73,0,28,0,1),(73,9,28,12,-1),
(80,0,20,0,-5),(80,80,20,20,5),(84,0,52,0,-1),
(88,0,52,0,2),(88,80,52,20,-2),(100,96,52,20,-1),
(104,40,52,20,3),(104,72,52,20,-3),(112,112,52,52,1)]
assert all(iso_marked(U,p,V,q) for U,p,V,q,k in E)
def canonical(n,a):
    return min(sum(((a[t[i]]>>t[j])&1)<<k for k,(i,j) in enumerate((i,j) for j in range(1,n) for i in range(j))) for t in permutations(range(n)))
def code(s):
    n=ord(s[0])-63;a=[0]*n
    for k,(i,j) in enumerate((i,j) for j in range(1,n) for i in range(j)):
        if (ord(s[1+k//6])-63)>>(5-k%6)&1:a[i]|=1<<j;a[j]|=1<<i
    return canonical(n,a)
def restrict(U,comp=False):
    V=verts(U);a=[sum((((A[i]>>j)&1)^bool(comp and i!=j))<<k for k,j in enumerate(V)) for i in V]
    return canonical(len(V),a)
assert restrict(63,True)==code('E}??')
assert restrict(62)==code('D{_')
# C(64,0)>=57 by eppa 56 of vertices 0..5, plus vertex 6.
# C(65,1)>=27 by eppa of vertices 1..5.
assert [i for i in range(6) if A[i]&64==0]==list(range(6))
assert [i for i in range(7) if i not in (0,6) and A[i]&65==1]==list(range(1,6))
lower=[(64,0,57,2),(65,1,27,6)]
counts=Counter(A)
co=[]
for t in range(128):
    c=sum(w for U,p,b,w in lower if t&U==p)
    c+=sum(w*((t&U==p)-(t&V==q)) for U,p,V,q,w in E)
    assert c<=3,(t,c)
    co.append(c)
bound=sum(b*w for U,p,b,w in lower)+sum((3-co[t])*counts[t] for t in range(128))
assert bound==288
print('18 exact profile equalities; integer certificate proves 3|H| >=',bound,'so eppa(F~r??) >= 96')
