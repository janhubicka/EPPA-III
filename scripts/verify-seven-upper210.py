"""Explicit 210-point EPPA witness for graph6 F~z_?. No dependencies."""
from itertools import combinations, permutations
from collections import Counter
from math import comb
CODE='F~z_?'
COLUMNS=(1,2,4,8,16,32,71,123,125,126)
S=[frozenset(j for j,x in enumerate(COLUMNS) if x>>i&1) for i in range(7)]
E={(i,j) for k,(i,j) in enumerate((i,j) for j in range(1,7) for i in range(j)) if ((ord(CODE[1+k//6])-63)>>(5-k%6))&1}
assert len(set(S))==7 and all(len(s)==4 for s in S)
assert all(len(S[i]&S[j])==(2 if (i,j) in E else 3) for i,j in combinations(range(7),2))
# Equality of marked incidence-cell counts is precisely the extension
# condition for a permutation of the ten underlying points.
count=0
for k in range(1,8):
    profiles={}
    for I in permutations(range(7),k):
        g=tuple(tuple(sorted((I[i],I[j]))) in E for i,j in combinations(range(k),2))
        p=Counter(sum((j in S[i])<<h for h,i in enumerate(I)) for j in range(10))
        assert g not in profiles or p==profiles[g],(I,g,p,profiles.get(g))
        profiles[g]=p
        count+=1
assert comb(10,4)==210
print(CODE, 'host order',comb(10,4),'ordered selected tuples checked',count)
