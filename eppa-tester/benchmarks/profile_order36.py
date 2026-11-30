#!/usr/bin/env python3
"""Read-only profile of the exact hard order-36 pair from a pinned checkpoint."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys
import networkx as nx

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import build_eppa_catalogue as C
import exact_double_families as F
from benchmarks.profile_complement_pairs import equal_orbits,run

def require(ok,msg):
    if not ok:raise ValueError(msg)

def choose(root, degree):
    hard=[];control=None;complex_control=None
    summary=json.loads((root/"summary.json").read_text())
    require(summary["order"]==36 and summary["archive_md5"]=="76f4f5b506982475fcd04152995f6490","wrong pinned census")
    stats=next(x for x in summary["strata"] if x["degree"]==degree)
    require(stats["statuses"]=={"complete":2*stats["complete_pairs"],"timeout":2} and stats["stored_graphs"]==2*stats["complete_pairs"]+2,"unexpected pinned degree counts")
    counts=Counter();seen=set()
    for path in sorted((root/f"degree{degree:02d}").glob("shard*.jsonl.gz")):
        with gzip.open(path,"rt",encoding="ascii") as fp:
            data=list(map(json.loads,fp))
        by={r["host_graph6"]:r for r in data}
        require(len(by)==len(data) and not (seen&by.keys()),"duplicate hosts")
        seen.update(by)
        counts.update(r["status"] for r in data)
        for code,r in by.items():
            if r["computed_from"]!=code:continue
            q=by.get(r["complement_graph6"])
            require(q and q["complement_graph6"]==code and q["computed_from"]==code and q["status"]==r["status"],"broken paired checkpoint")
            require(r["order"]==q["order"]==36 and r["edges"]==18*degree and q["edges"]==18*(35-degree) and r["minimum_vertices"]==q["minimum_vertices"]==1,"wrong labelled degree pair")
            item=(r,q)
            if r["status"]=="timeout":
                hard.append(item);continue
            if not (r["connected"] and q["connected"]):continue
            key=hashlib.sha256(code.encode("ascii")).hexdigest()
            size=max(len(w["selected_vertices"]) for w in r["witnesses"])
            score=(size,len(r["witnesses"]),key)
            if control is None or key<control[0]:control=(key,item)
            if complex_control is None or score>complex_control[0]:complex_control=(score,item)
    require(dict(counts)==stats["statuses"] and len(hard)==1,"unexpected pinned records")
    controls={r["host_graph6"]:(r,q) for _,(r,q) in (control,complex_control)}
    return [("timeout",hard[0])]+[("control",p) for p in controls.values()]

def describe(entry):
    H=C.read(entry["graph6"]);N={u:set(H[u]) for u in H}
    pair_types=Counter((int(H.has_edge(u,v)),len(N[u]&N[v])) for u in H for v in H if u<v)
    twins=Counter(tuple(sorted(N[u])) for u in H)
    true_twins=Counter(tuple(sorted(N[u]|{u})) for u in H)
    # Generate a bounded group only for diagnostics. Overflow does not
    # establish a group order, and is never used for a solver decision.
    gens=[bytes(g) for g in entry["generators"]]
    group=[bytes(range(36))];known=set(group);overflow=False
    for p in group:
        for g in gens:
            q=bytes(g[v] for v in p)
            if q in known:continue
            if len(group)>=4096:overflow=True;break
            group.append(q);known.add(q)
        if overflow:break
    model=F.recognize(H)
    return dict(graph6=entry["graph6"],connected=nx.is_connected(H),pair_types=[[a,b,c] for (a,b),c in sorted(pair_types.items())],
                false_twin_sizes=sorted(twins.values()),true_twin_sizes=sorted(true_twins.values()),generators=len(gens),
                group_order=None if overflow else len(group),group_order_lower_bound=4097 if overflow else len(group),
                recognized_family=model["family"] if model else None)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint",type=Path,required=True);p.add_argument("--output",type=Path,required=True)
    for key in ("baseline","cover","indexed"):p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--seconds",type=int,default=30);p.add_argument("--degree",type=int,default=14,choices=range(18))
    p.add_argument("--transversal",type=Path,help="Independent solver; test only this solver on the hard pair instead of repeating failed generic searches")
    p.add_argument("--transversal-seconds",type=int,default=90)
    a=p.parse_args();require(1<=a.seconds<=30,"invalid profile limit")
    a.output=a.output.resolve();a.output.mkdir(parents=True,exist_ok=True)
    bins={k:getattr(a,k).resolve() for k in ("baseline","cover","indexed")}
    require(1<=a.transversal_seconds<=90,"invalid transversal limit")
    if a.transversal:bins["transversal"]=a.transversal.resolve()
    report={"transversal_seconds":a.transversal_seconds if a.transversal else None,"seconds_per_process":min(a.seconds,15) if a.transversal else a.seconds,"pairs":[],"checkpoint_comparisons":0,"same_label_comparisons":0,"complement_comparisons":0}
    for i,(kind,(r,q)) in enumerate(choose(a.checkpoint,a.degree)):
        codes=[r["host_graph6"],q["host_graph6"]];groups=list(C.group_hosts(C.index(codes),36))
        require(len(groups)==1 and [e["graph6"] for e in groups[0][1]]==codes,"incorrect native complementary pair")
        entries=groups[0][1]
        # Also check all edges of the exact transport before using it.
        C.transport(entries[0],entries[1],[])
        info={"kind":kind,"pair":i,"graphs":[describe(e) for e in entries],"runs":{}}
        print("ORDER36_PROFILE_CASE",json.dumps({k:v for k,v in info.items() if k!="runs"}),flush=True)
        outputs={}
        for j,(side,old) in enumerate(zip(("sparse","dense"),(r,q))):
            names=(["transversal"] if kind=="timeout" else ["baseline","transversal"]) if a.transversal else list(bins)
            if (i+j)%2:names.reverse()
            for name in names:
                label=f"pair{i}-{side}-{name}"
                cap=a.transversal_seconds if name=="transversal" and kind=="timeout" else min(a.seconds,15) if a.transversal else a.seconds
                result,rows=run(bins[name],codes[j],a.output,label,cap)
                outputs[j,name]=rows;info["runs"][side+"-"+name]=result
                if old["status"]=="complete" and rows is not None:
                    require(equal_orbits(codes[j],old["witnesses"],rows),"checkpoint disagreement "+label)
                    report["checkpoint_comparisons"]+=1
            completed=[(name,outputs[j,name]) for name in names if outputs[j,name] is not None]
            for name,rows in completed[1:]:
                require(equal_orbits(codes[j],completed[0][1],rows),"changed maximal orbit list")
                report["same_label_comparisons"]+=1
        completed=[]
        for (j,name),rows in outputs.items():
            if rows is not None:
                completed.append((j,name,C.transport(entries[j],entries[0],rows)))
        for (j,name,rows) in completed[1:]:
            require(equal_orbits(codes[0],completed[0][2],rows),"complement transport disagreement")
            report["complement_comparisons"]+=1
        report["pairs"].append(info)
        (a.output/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print("ORDER36_PROFILE_SUMMARY",json.dumps({k:v for k,v in report.items() if k!="pairs"}),flush=True)

if __name__=="__main__":main()
