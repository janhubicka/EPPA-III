"""Check deterministic disjoint prefix allocation and bounded requests."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import order36_census as S
P=S.P
P.COUNTS=[1,2,3,100,1000,10000,100000,200000]
for runners in (1,2):
    for cap in (1,512,24576):
        old={2:{"complete_pairs":3},6:{"complete_pairs":2000}}
        plans,targets=S.assignment(old,runners,cap)
        flat=[t for plan in plans for t in plan]
        assert len({t["degree"] for t in flat})==len(flat)
        assert all(t["degree"]!=2 for t in flat)
        for plan,total in zip(plans,targets):
            assert sum(t["target_additional_pairs"] for t in plan)==total<=cap
            for task in plan:
                d=task["degree"];done=old.get(d,{}).get("complete_pairs",0)
                assert 0<task["limit"]-done==task["target_additional_pairs"]
                assert task["limit"]<=P.COUNTS[d]
        assert S.assignment(old,runners,cap)==(plans,targets)
print("Order-36 disjoint bounded prefix schedule passed")
