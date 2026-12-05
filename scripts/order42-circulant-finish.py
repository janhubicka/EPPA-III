"""Strictly bounded pilot: low-valency order-42 circulants, not a full VT census."""
import sys, json, time, hashlib, itertools, os, signal, subprocess
from pathlib import Path
from collections import Counter
from fractions import Fraction
from types import SimpleNamespace
import networkx as nx
import build_eppa_catalogue as C
import odd_census as D
from extend_order import pending_rows

if len(sys.argv)>1 and sys.argv[1]=="solve":
    g=json.loads(sys.stdin.read())
    args=SimpleNamespace(threshold=Fraction(0),timeout=10,solver="eppa",skip_disconnected=False,family_shortcuts=True)
    print(json.dumps(C.solve_group(g,args)))
    raise SystemExit

n=42;out=Path("pilot42");out.mkdir(exist_ok=True)
codes=[]
for size in (0,1,2):
    for ds in itertools.combinations(range(1,n//2+1),size):
        H=nx.empty_graph(n)
        H.add_edges_from((i,(i+d)%n) for d in ds for i in range(n))
        assert len(set(dict(H.degree()).values()))==1
        codes.append(C.g6(H))
assert len(codes)==232
index=C.index(codes)
unique={}
for x in index:
    key=x["canonical"]
    unique.setdefault(key,x["graph6"])
# Select by valency and a deterministic hash, not by solver outcome.
previous=Path(os.environ["PILOT42_PREVIOUS"])
prev=json.loads((previous/"summary.json").read_text())
assert prev["order"]==42 and prev["statuses"]=={"complete":96} and prev["attempted_groups"]==48
assert prev["distinct_isomorphism_types"]==len(unique)==52
assert prev["complete_census"] is False
all_selected=sorted(unique.values(),key=lambda s:(C.read(s).number_of_edges(),hashlib.sha256(s.encode()).digest()))
assert set(all_selected[:48])==set(prev["hosts"])
selected=all_selected[48:]
assert len(selected)==4 and not set(selected)&set(prev["hosts"])
paired=[]
for s in selected:
    paired.extend([s,C.g6(nx.complement(C.read(s)))])
groups=[g for _,g in C.group_hosts(C.index(paired),n)]
assert len(groups)==len(selected) and all(len(g)==2 for g in groups)
groups.sort(key=lambda g:(g[0]["edges"],hashlib.sha256(g[0]["graph6"].encode()).digest()))
plan=dict(order=n,scope="remaining-four-constructed-circulant-pairs",complete_census=False,
          generated_labelled=len(codes),distinct_isomorphism_types=len(unique),
          previous_complete_graphs=96,scheduled_groups=len(groups),per_group_seconds=15,wall_budget_seconds=300,
          solver_sha256=hashlib.sha256((C.HERE/"eppa").read_bytes()).hexdigest(),
          hosts=[g[0]["graph6"] for g in groups])
(out/"plan.json").write_text(json.dumps(plan,indent=2)+"\n")
deadline=time.monotonic()+300;counts=Counter();hist=Counter();attempted=0
for g in groups:
    remaining=deadline-time.monotonic()
    if remaining<1:break
    p=subprocess.Popen([sys.executable,__file__,"solve"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE,text=True,start_new_session=True)
    try:
        stdout,stderr=p.communicate(json.dumps(g),timeout=min(15,remaining))
        if p.returncode:raise ValueError(stderr[-2000:])
        rows=json.loads(stdout)
        D.group_state(g,{r["host_graph6"]:r for r in rows})
    except subprocess.TimeoutExpired:
        os.killpg(p.pid,signal.SIGKILL);p.communicate()
        rows=pending_rows(g,"timeout")
    except Exception as e:
        rows=pending_rows(g,"error")
        for r in rows:r["error"]=str(e)
    with (out/"records.jsonl").open("a") as f:
        for r in rows:
            f.write(json.dumps(r,separators=(",",":"))+"\n");counts[r["status"]]+=1
            if r["status"]=="complete":hist[max(len(w["selected_vertices"]) for w in r["witnesses"])]+=1
        f.flush();os.fsync(f.fileno())
    attempted+=1
    print("ORDER42_PILOT",attempted,dict(counts),flush=True)
summary=dict(plan,attempted_groups=attempted,statuses=dict(counts),maximum_histogram=dict(hist))
assert sum(counts.values())==2*attempted
(out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print("ORDER42_PARTIAL_PILOT_COMPLETE",json.dumps(summary),flush=True)
