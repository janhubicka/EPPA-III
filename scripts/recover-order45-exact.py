"""Recover only the two pinned order-45 timeout groups using proved families."""
import hashlib, json, os, subprocess, time
from pathlib import Path
from collections import Counter
from itertools import combinations
import networkx as nx
import build_eppa_catalogue as C
import exact_rectangular_rook as R
import exact_triangular as T
import odd_census as D
import odd_preflight as O
from extend_order import pending_rows
from benchmarks.profile_complement_pairs import equal_orbits, marked_keys

HOSTS = ["l{e[{}^f{~r~f~f~r~{~~f~|O?@_?IO?HC?DO_@YA?JgC?nOC@^OA@^g?_ny?CJ~O?P^|??d~y??j~y??Z~{g?B??H??g?HC?C_@cG?P?FGG?`?NGC?__Nc@?OGFx?GC@@~G?__CN{_@A?G~x?@C?H~x??c?D~{_?I?@~~","l~~~~~~oD?qBaF`FoR{A~_N|_WA_gIOcLCPFOcHyA_ngE@~KB@_IA`Oc`GcXCPGfGQDA{_gKFwoKEE?gIDDCQCaQRCPCaaw`GSKN`_WKKWA_gSShAOcQQd`CPGgpwKB@`bK@OSIITSC`GcdKwE@_opeoD@OghTk@_WKKXn"]
q=json.loads(Path(os.environ["RECOVERY_REQUEST"]).read_text())
root=Path("/tmp/eppa45-exact/order45")
assert q["order"]==45 and q["expected_completed"]==399416
assert q["failed_hosts"]==HOSTS
# Distinct enumeration: nauty's orderly generation of all triangle-free
# unlabeled 10-vertex graphs, not the recursive augmentation in T.
gen=subprocess.check_output(["nauty-geng","-qt","10"],text=True).splitlines()
assert gen and all(len(C.read(s))==10 for s in gen)
assert all(not any(set(G[u])&set(G[v]) for u,v in G.edges()) for G in map(C.read,gen))
assert set(T.canonical_codes(gen,C.index))==set(T.triangle_free_codes(10,C.index))
# Independently enumerate every max-degree-two isomorphism type as a union
# of paths and cycles, without assuming which types are maximal.
def components(remaining, lower=(1,0)):
    if remaining==0:
        yield []
    for n in range(1,remaining+1):
        for cyclic in range(1+(n>=3)):
            if (n,cyclic)<lower: continue
            for rest in components(remaining-n,(n,cyclic)):
                yield [(n,cyclic)]+rest
def good(G):
    return max(dict(G.degree()).values())<=2 or not any(
        set(G[u])&set(G[v]) for u,v in G.edges())
def maximal(G):
    if not good(G): return False
    for u,v in list(nx.non_edges(G)):
        G.add_edge(u,v); ok=good(G); G.remove_edge(u,v)
        if ok:return False
    return True
maxima=[s for s in gen if maximal(C.read(s))]
for parts in components(10):
    G=nx.disjoint_union_all([nx.cycle_graph(n) if cyclic else nx.path_graph(n) for n,cyclic in parts])
    if maximal(G):maxima.append(C.g6(G))
expected=T.canonical_codes(maxima,C.index)
assert expected==T.maximal_root_codes(10,C.index)
print("T10_INDEPENDENT_EXACT_ENUMERATION",len(gen),len(expected),flush=True)
# Fresh verified exact source index and complete snapshot validation.
gs,sha=D.source(45,Path("source45/alltrans45.tar"))
identity=D.identity_for(45,gs,sha,O.SOURCES[45][1])
assert identity["source_graphs"]==399420
old,done,attempted,s=D.snapshot(root,gs,identity)
assert s["complete_graphs"]==399416 and s["pass"]==q["pass"]
assert s["statuses"]=={"complete":399416,"timeout":4}
assert s["failed_groups"]==[{"host":h,"status":"timeout"} for h in HOSTS]
missing=[i for i in range(len(gs)) if i not in done]
assert len(missing)==2 and [gs[i][0]["graph6"] for i in missing]==HOSTS
def solve_group(group):
    assert len(group)==2 and group[0]["graph6"] in HOSTS
    fn=(lambda H:R.solve(H)) if group[0]["graph6"]==HOSTS[0] else (lambda H:T.solve(H,C.index))
    result=fn(C.read(group[0]["graph6"]))
    assert result is not None
    if group[0]["graph6"]==HOSTS[0]:
        assert result["dimensions"]==[3,15] and not result["complement"]
        assert Counter(len(w["selected_vertices"]) for w in result["witnesses"])=={15:27,3:2}
        assert result["labelled_maxima"]==14349552
    else:
        assert T.recognize(C.read(group[0]["graph6"]))["root_order"]==10
        assert len(result["witnesses"])==len(expected)
        assert max(len(w["selected_vertices"]) for w in result["witnesses"])==25
    rows=pending_rows(group,"complete")
    for x,r in zip(group,rows):
        r["method"]=result["method"]
        r["witnesses"]=sorted(C.transport(group[0],x,result["witnesses"]),
                              key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        direct=fn(C.read(x["graph6"]))
        assert direct and direct["method"]==r["method"]
        assert equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"])
        keys=marked_keys(x["graph6"],r["witnesses"])
        assert len(keys)==len(r["witnesses"]) and all(v==1 for v in keys.values())
        print("ORDER45_EXACT_HOST_VERIFIED",r["method"],len(keys),
              max(len(w["selected_vertices"]) for w in r["witnesses"]),flush=True)
    D.group_state(group,{r["host_graph6"]:r for r in rows})
    return rows
# Emit the same strictly disjoint, provenance-checked delta format as the
# original workers, but no other graph is attempted. Native solver unchanged.
spec=dict(order=45,mode="census",runners=4,seconds=300,host_timeout=90,
          pairs_per_runner=2,minimum_checkpoint_graphs=399416,**{"pass":s["pass"]+1})
for part in range(4):
    start=time.monotonic()
    ids=D.tasks(gs,done,attempted,part,2,4)
    assert all(i in missing for i in ids)
    rows=[r for i in ids for r in solve_group(gs[i])]
    dest=Path("results")/f"part-{part}"
    dest.mkdir(parents=True,exist_ok=True)
    D.write_rows(dest/"delta.jsonl.gz",rows)
    report=dict(identity,base=q["checkpoint"],part=part,request=spec,
                attempted=len(ids),statuses=dict(Counter(r["status"] for r in rows)),
                elapsed_seconds=round(time.monotonic()-start,3),
                solver_sha256=hashlib.sha256((C.HERE/"eppa").read_bytes()).hexdigest(),
                structural_recovery="two-proved-families")
    (dest/"report.json").write_text(json.dumps(report,indent=2)+"\n")
# Free large old structures before the independent merge reconstructs them.
del old,done,attempted
new=D.merge(gs,identity,spec,root,Path("results"),q["checkpoint"])
assert new["complete"] and new["complete_graphs"]==399420 and not new["failed_groups"]
assert new["statuses"]=={"complete":399420}
print("ORDER45_COMPLETE_EXACT",new["complete_graphs"],flush=True)
