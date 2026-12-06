"""Check the only affine degree-16 quotient not excluded by the stabilizer lemma."""
import importlib.util,re,hashlib,sys
from pathlib import Path
from sympy.combinatorics import Permutation,PermutationGroup
def load(name):
 spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
b2=load('six-block2-lifts');b3=load('six-block3-lifts')
raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
m=re.search(r'PRIMGRP\[16\]:=\[([\s\S]*?)\n\];',raw.decode())
line=m[1].strip().splitlines()[15].removesuffix(',')
g,_,_=b2.make(16,line)
P=PermutationGroup([Permutation(x) for x in g]);assert P.order()==11520
Q=P.derived_subgroup();assert Q.order()==5760 and Q.derived_subgroup().order()==5760
assert Q.stabilizer(0).order()==360
assert Q.stabilizer(0).derived_subgroup().order()==360
assert b2.orbital(16,[list(x.array_form) for x in Q.generators])[1]==[(15,True)]
# Any S6 action on 3 letters has size at most 2 (A6 simple);
# Q perfect, hence its action on Out(C3) is trivial.
ls=list(b3.cyclic_lifts(16,[list(x.array_form) for x in Q.generators]))
assert len(ls)==1 and ls[0][0]==0
print('affine16: perfect derived subgroup 5760, doubly transitive, cyclic lift invariant dimension 0')
