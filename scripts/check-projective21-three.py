from pathlib import Path
import importlib.util
from sympy.combinatorics import Permutation,PermutationGroup
def load(name):
 spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
b2=load('six-block2-lifts');b3=load('six-block3-lifts')
g,n=b2.projective(3,4);assert n==21
Q=PermutationGroup([Permutation(x) for x in g]);assert Q.order()==20160 and Q.derived_subgroup().order()==20160
F=Q.stabilizer(0);assert F.order()==960
assert F.derived_subgroup().order()==960
assert b2.orbital(n,g)[1]==[(20,True)]
ls=list(b3.cyclic_lifts(n,g))
assert len(ls)==1 and ls[0][0]==0
print('PSL(3,4): perfect group and perfect point stabilizer, cyclic lift invariant dimension 0')
