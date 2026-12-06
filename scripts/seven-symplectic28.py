"""Finite checks for the 28-block exclusion. Python 3 + sympy.
No external catalogue needed. See notes/eppa-seven-symplectic28.md.
"""
from itertools import combinations, product, permutations
from collections import defaultdict
from sympy.combinatorics import Permutation, PermutationGroup

CODES = ['F~a??','FJY??','F~z_?','F~r??']
SUPPORTS = {
    'F~a??':[15,63,79,126,127],
    'FJY??':[30,63,121,127],
    'F~z_?':[63,120,127],
    'F~r??':[15,63,79,124,127],
}
V = tuple(range(7))

def graph(s):
    A = [0]*7
    for k,(i,j) in enumerate((i,j) for j in V for i in range(j)):
        if (ord(s[1+k//6])-63)>>(5-k%6)&1:
            A[i] |= 1<<j
            A[j] |= 1<<i
    return A

def typ(A,U):
    return len(U),min(sum((A[p[i]]>>p[j]&1)<<k
                         for k,(i,j) in enumerate(combinations(range(len(U)),2)))
                      for p in permutations(U))

def supports(A):
    groups = defaultdict(list)
    for x in range(1,128):
        groups[typ(A,[i for i in V if x>>i&1])].append(x)
    def replaceable(x):
        return any(all(((A[i]^A[j])>>k&1)==0 for k in V if k!=i and x>>k&1)
                   for i in V if x>>i&1 for j in V if not x>>j&1)
    return sorted(x for S in groups.values() if not any(map(replaceable,S)) for x in S)

def check_target(s):
    A=graph(s)
    S=supports(A)
    assert S==SUPPORTS[s]
    common=127
    for t in S: common &= t
    assert common
    assert any(all(((A[i]^A[j])>>k&1)==0 for k in V if k not in (i,j))
               for i,j in combinations(V,2))
    def triple(t): return sum(A[i]>>j&1 for i,j in combinations(t,2))
    fs=[f for f in product(range(2),repeat=4)
        if all(sum(f[triple(t)] for t in combinations(u,3))%2==0
               for u in combinations(V,4))]
    assert fs==[(0,0,0,0),(0,1,0,1),(1,0,1,0),(1,1,1,1)]
    ranks=[];valid=[]
    for f in fs:
        rows=[sum(f[triple((0,i,j))]<<j for j in range(1,7) if i!=j)
              for i in range(1,7)]
        rad=[x for x in range(0,128,2) if all((x&b).bit_count()%2==0 for b in rows)]
        rank=6-(len(rad).bit_length()-1);ranks.append(rank)
        def Q(x):
            return sum(f[triple((0,i,j))] for i,j in combinations(range(1,7),2)
                       if x>>i&1 and x>>j&1)%2
        for x in rad:
            t=x|(x.bit_count()%2)
            if x and (t not in S or Q(x)): continue
            d=6-int(bool(x))
            if 2*d-rank<=6:
                valid.append((f,t,d,rank,sum(Q(y)==0 for y in range(0,128,2))))
    assert valid==[((1,1,1,1),0,6,6,28)],(s,valid)
    print(s,'ranks',ranks,'sole surviving frame',valid[0])

# Minus form on F2^6 with six singular basis vectors and all off-diagonal
# polar entries 1. Its singular set has size 28 including the origin.
def q(x):
    w=x.bit_count();return (w*(w-1)//2)%2

def b(x,y):return q(x)^q(y)^q(x^y)

assert sum(q(x)==0 for x in range(64))==28
assert all(any(b(x,y) for y in range(64)) for x in range(1,64))
D=[x for x in range(64) if q(x)]
assert len(D)==36
T={a:Permutation([x^(a if b(x,a) else 0) for x in range(64)]) for a in D}
for a,g in T.items():
    assert g.order()==2
    assert all(q(g(x))==q(x) for x in range(64))
    assert len({x^g(x) for x in range(64)})==2
G=PermutationGroup(list(T.values()))
assert G.order()==51840
assert G.orbit(D[0])==set(D)
# The transvections generate O^-(6,2) and are conjugate; they cannot belong
# to its proper normal subgroup of index two.
print('Orthogonal minus group order',G.order(),'; anisotropic orbit',len(G.orbit(D[0])))
for s in CODES:check_target(s)

frame=[0]+[1<<i for i in range(6)]
for i in V:
    Qi=lambda x:q(x)^b(frame[i],x)
    assert all(Qi(frame[i]^frame[j])==0 for j in V)
    assert sum(Qi(x)==0 for x in range(64))==28
    assert all(b(frame[i]^frame[j],frame[i]^frame[k])==1
               for j,k in combinations([j for j in V if j!=i],2))
for a,c in combinations(V,2):
    i=next(i for i in V if i not in (a,c));w=frame[a]^frame[c]
    assert q(w)^b(frame[i],w)==1
    for j in V:
        v=frame[j]^frame[i]
        dest=frame[c if j==a else a if j==c else j]^frame[i]
        assert v^(w if b(v,w) else 0)==dest
print('All symplectic frame and transvection checks passed.')

# Check both standard actions of Sp(6,2) on quadratic forms.
for value,n in [(0,28),(1,36)]:
    X=[x for x in range(64) if q(x)==value]
    ind={x:i for i,x in enumerate(X)}
    gens=[Permutation([ind[x^(a if (q(a)^b(x,a)^1) else 0)] for x in X]) for a in range(1,64)]
    P=PermutationGroup(gens)
    assert P.order()==1451520
    assert P.is_transitive()
    assert len(P.stabilizer(0).orbit(1))==n-1
    print('Quadratic form action',n,'is doubly transitive of order',P.order())
