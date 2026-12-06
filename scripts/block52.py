import sys, re, hashlib, importlib.util
from pathlib import Path
spec=importlib.util.spec_from_file_location('b2',Path(__file__).with_name('six-block2-lifts.py'));b2=importlib.util.module_from_spec(spec);spec.loader.exec_module(b2)
raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
source=raw.decode();lines=[x.removesuffix(',') for x in re.search(r"PRIMGRP\[52\]:=\[([\s\S]*?)\n\];",source)[1].strip().splitlines()]
assert len(lines)==3 and 'PSL(3, 3).2' in lines[0]
g,sizes,_=b2.make(52,lines[0]);a,o=b2.orbital(52,g);assert sorted(s for s,_ in o)==sizes==[6,18,27]
with open(sys.argv[2],'w') as out:
 count=0
 for j,(s,sym) in enumerate(o):
  if not sym or s<6:continue
  L=[[a[u][v]==j for v in range(52)] for u in range(52)]
  def clique(S,k):
   if k==0:return True
   while len(S)>=k:
    u=S[0];S=S[1:]
    if clique([v for v in S if L[u][v]],k-1):return True
   return False
  if not clique([v for v in range(1,52) if L[0][v]],6):
   print('no seven-clique',j,s,flush=True);continue
  for typ,dim,A in b2.lifts(50,g,L):
   print('lift',typ,dim,flush=True)
   print('lift52-'+str(j)+'-'+typ+'-'+str(count),104,*[' '.join(str(x>>(64*k)&((1<<64)-1)) for k in range(3)) for x in A],file=out);count+=1
 print('total',count)

assert count==0
