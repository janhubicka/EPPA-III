import sys
from pathlib import Path
sys.path.insert(0,sys.argv[1]);import odd_census as D
# Every part uses a distinct residue class, including after a resumed pass.
for n in [0,1,3,4,11,1001]:
    gs=list(range(n));done=set(range(0,n,7));attempted=set(range(1,n,5))|done
    for count in range(2,9):
        parts=[D.tasks(gs,done,attempted,i,n,count) for i in range(count)]
        assert sum(map(len,parts))==len(set().union(*map(set,parts)))==n-len(done)
        assert set().union(*map(set,parts))==set(gs)-done
        for i,p in enumerate(parts):
            assert all(v%count==i for v in p)
            assert p==sorted(p,key=lambda j:(j in attempted,j))
            assert D.tasks(gs,done,attempted,i,3,count)==p[:3]
print('DISJOINT_RESUMABLE_PARTITIONS_VERIFIED')
