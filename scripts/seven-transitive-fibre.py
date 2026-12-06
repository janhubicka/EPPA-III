"""Check the primitive local-group inputs for the seven-block exclusion.

Usage: python scripts/seven-transitive-fibre.py /path/to/gps1.g
The argument that a transitive-kernel quotient descends to primitive
actions is in notes/eppa-seven-no-seven-blocks.md.
"""
import ast, hashlib, re, sys
from pathlib import Path
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
source=raw.decode()
expected_symbolic={
  "2": [],
  "3": [],
  "4": [],
  "5": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",4]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "6": [
    "[\"PSL\",2,5]",
    "[\"PGL\",2,5]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "7": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",3]",
    "[\"Prime\",6]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "8": [
    "[\"PSL\",2,7]",
    "[\"PGL\",2,7]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "9": [
    "[\"PSL\",2,8]",
    "[\"PGammaL\",2,8]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "10": [
    "[\"sets\",[\"Alt\",5],2]",
    "[\"sets\",[\"Sym\",5],2]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "11": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",5]",
    "[\"Prime\",10]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "12": [
    "[\"PSL\",2,11]",
    "[\"PGL\",2,11]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "13": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",3]",
    "[\"Prime\",4]",
    "[\"Prime\",6]",
    "[\"Prime\",12]",
    "[\"PSL\",3,3]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "14": [
    "[\"PSL\",2,13]",
    "[\"PGL\",2,13]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "15": [
    "[\"sets\",[\"Alt\",6],2]",
    "[\"sets\",[\"Sym\",6],2]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "16": [
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "17": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",4]",
    "[\"Prime\",8]",
    "[\"Prime\",16]",
    "[\"PSL\",2,16]",
    "[\"PSL\",2,16,[[0,2]],\"L(2, 2^4):2\"]",
    "[\"PGammaL\",2,16]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "18": [
    "[\"PSL\",2,17]",
    "[\"PGL\",2,17]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "19": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",3]",
    "[\"Prime\",6]",
    "[\"Prime\",9]",
    "[\"Prime\",18]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "20": [
    "[\"PSL\",2,19]",
    "[\"PGL\",2,19]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "21": [
    "[\"sets\",[\"Alt\",7],2]",
    "[\"sets\",[\"Sym\",7],2]",
    "[\"PSL\",3,4]",
    "[\"PSigmaL\",3,4]",
    "[\"PGL\",3,4]",
    "[\"PGammaL\",3,4]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "22": [
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "23": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",11]",
    "[\"Prime\",22]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "24": [
    "[\"PSL\",2,23]",
    "[\"PGL\",2,23]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "25": [
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "26": [
    "[\"PSL\",2,25]",
    "[\"PGL\",2,25]",
    "[\"PSigmaL\",2,25]",
    "[\"PSL\",2,25,[[1,1]],\"PSL(2, 25).2_3\"]",
    "[\"PGammaL\",2,25]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "27": [
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "28": [
    "[\"sets\",[\"PGL\",2,7],2]",
    "[\"sets\",[\"Alt\",8],2]",
    "[\"sets\",[\"Sym\",8],2]",
    "[\"PSL\",2,27]",
    "[\"PGL\",2,27]",
    "[\"PSigmaL\",2,27]",
    "[\"PGammaL\",2,27]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "29": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",4]",
    "[\"Prime\",7]",
    "[\"Prime\",14]",
    "[\"Prime\",28]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "30": [
    "[\"PSL\",2,29]",
    "[\"PGL\",2,29]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ],
  "31": [
    "[\"Prime\",1]",
    "[\"Prime\",2]",
    "[\"Prime\",3]",
    "[\"Prime\",5]",
    "[\"Prime\",6]",
    "[\"Prime\",10]",
    "[\"Prime\",15]",
    "[\"Prime\",30]",
    "[\"PSL\",3,5]",
    "[\"PSL\",5,2]",
    "[\"Alt\"]",
    "[\"Sym\"]"
  ]
}
expected_numeric=[[11,6,7920],[12,2,95040],[16,11,322560],[16,16,11520],[22,1,443520],[22,2,887040],[23,5,10200960],[24,1,244823040],[28,6,1451520]]
actual=[]
count=0
for n in range(2,32):
    m=re.search(r'PRIMGRP\['+str(n)+r'\]:=\[([\s\S]*?)\n\];',source)
    rows=[s.strip().removesuffix(',') for s in m[1].splitlines() if s.strip()]
    count+=len(rows)
    assert [s for s in rows if s.startswith('["')]==expected_symbolic[str(n)]
    for i,s in enumerate(rows,1):
        a=re.match(r'^\[(\d+),(\d+),',s)
        if a:
            assert int(a[1])==i
            if int(a[2])%(720*n)==0:
                actual.append([n,i,int(a[2])])
        else:
            assert s.startswith('["')
assert actual==expected_numeric
assert count==242
for n,i,o in actual: print('candidate',n,i,o)
print(count,'primitive entries checked; symbolic families and explicit order candidates verified.')

# Additional natural quotient cases with transitive fibre kernel.
from math import factorial
expected_natural={
  "8,0": [
    [
      16,
      11,
      322560
    ],
    [
      16,
      20,
      40320
    ],
    [
      22,
      1,
      443520
    ],
    [
      22,
      2,
      887040
    ],
    [
      23,
      5,
      10200960
    ],
    [
      24,
      1,
      244823040
    ]
  ],
  "8,1": [
    [
      16,
      11,
      322560
    ],
    [
      22,
      1,
      443520
    ],
    [
      22,
      2,
      887040
    ],
    [
      23,
      5,
      10200960
    ],
    [
      24,
      1,
      244823040
    ]
  ],
  "9,0": [
    [
      16,
      11,
      322560
    ],
    [
      22,
      1,
      443520
    ],
    [
      22,
      2,
      887040
    ],
    [
      23,
      5,
      10200960
    ],
    [
      24,
      1,
      244823040
    ]
  ],
  "9,1": [
    [
      22,
      2,
      887040
    ],
    [
      23,
      5,
      10200960
    ],
    [
      24,
      1,
      244823040
    ]
  ]
}
found={}
for b in range(8,16):
    for sym in (0,1):
        q=factorial(b-1)//(1 if sym else 2)
        cand=[]
        for m in range(2,224//b+1):
            if b*m>=224:continue
            rows=re.search(r'PRIMGRP\['+str(m)+r'\]:=\[([\s\S]*?)\n\];',source)[1].splitlines()
            rows=[s.strip().removesuffix(',') for s in rows if s.strip()]
            for i,s in enumerate(rows,1):
                a=re.match(r'^\[(\d+),(\d+),',s)
                if a and int(a[2])%(m*q)==0:cand.append([m,i,int(a[2])])
        if cand:found[f'{b},{sym}']=cand
assert found==expected_natural
print('Additional natural quotient cases verified.')
