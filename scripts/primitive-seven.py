import sys, re, hashlib, importlib.util
from pathlib import Path
spec=importlib.util.spec_from_file_location('b2',Path(__file__).with_name('six-block2-lifts.py'));b2=importlib.util.module_from_spec(spec);spec.loader.exec_module(b2)
raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
source=raw.decode()
def rows(n):return [x.removesuffix(',') for x in re.search(r"PRIMGRP\["+str(n)+r"\]:=\[([\s\S]*?)\n\];",source)[1].strip().splitlines()]
def words(x,n):return [' '.join(str(v>>(64*k)&((1<<64)-1)) for k in range(3)) for v in x]
assert int(sys.argv[3])==int(sys.argv[4]) and int(sys.argv[3]) in [100,102,105]
with open(sys.argv[2],'w') as f:
 total=graphs=0
 for n in range(int(sys.argv[3]),int(sys.argv[4])+1):
  for i,line in enumerate(rows(n),1):
   total+=1
   if b2.split(line[1:-1])[0] in ['"Alt"','"Sym"','"PSL"','"PGL"','"PSigmaL"','"PGammaL"','"Prime"']:continue
   g,sizes,_=b2.make(n,line);a,o=b2.orbital(n,g)
   if sizes is not None:assert sorted(s for s,_ in o)==sizes,(n,i,o,sizes)
   ss=[j for j,(_,sym) in enumerate(o) if sym]
   if len(ss)<2:continue
   for j in ss:
    A=[sum(1<<v for v in range(n) if a[u][v]==j) for u in range(n)]
    print(f'primitive-{n}-{i}-{j}',n,*words(A,n),file=f);graphs+=1
 print('entries',total,'orbital graphs',graphs)

assert (total,graphs)=={100:(38,84),102:(5,7),105:(11,26)}[int(sys.argv[3])]
