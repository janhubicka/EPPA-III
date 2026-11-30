#!/usr/bin/env python3
"""Compact structural census of the exact 1/3 boundary.
Use the pinned first-pass report rather than reading the entire site again.
All new model identifications are exact graph isomorphisms via nauty.
"""
import argparse,json,itertools,math,sys
from collections import Counter,defaultdict
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"eppa-tester"))
import networkx as nx
import third_census as T
import build_eppa_catalogue as C

def three_axes(cases):
    targets=defaultdict(lambda:defaultdict(set))
    for r in cases:
        if not r["reduction"]:targets[r["order"]][r["degree"]].add(r["canonical"])
    hits=defaultdict(list);tested=0
    for n,ds in sorted(targets.items()):
        if n%3:continue
        m=n//3
        for a in range(2,math.isqrt(m)+1):
            if m%a:continue
            b=m//a;dims=(3,a,b)
            V=list(itertools.product(*map(range,dims)))
            weights={q:math.prod(dims[i]-1 for i in range(3) if q>>i&1) for q in range(1,8)}
            cells={q:[] for q in weights}
            for x,y in itertools.combinations(range(n),2):
                typ=sum((V[x][i]!=V[y][i])<<i for i in range(3));cells[typ].append((x,y))
            models=[]
            for mask in range(1,128):
                rel=[q for q in range(1,8) if mask>>(q-1)&1]
                deg=sum(weights[q] for q in rel)
                if deg not in ds:continue
                G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(e for q in rel for e in cells[q])
                models.append((T.code(G),dict(dimensions=dims,difference_masks=rel,degree_formula="+".join("*".join(str(dims[i]-1) for i in range(3) if q>>i&1) for q in rel))))
            if not models:continue
            rows=C.index([s for s,_ in models]);tested+=len(rows)
            for (s,model),r in zip(models,rows):
                assert r["graph6"]==s
                cc=r["canonical"]
                if cc in ds[2*r["edges"]//n]:hits[cc].append({**model,"model_graph6":s})
    return hits,tested

def main():
    p=argparse.ArgumentParser();p.add_argument("report",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
    data=json.loads((a.report/"census.json").read_text());cases=data["cases"]
    assert data["schema"]=="eppa-exact-third-structural-v1" and data["full_pairs"]==len(cases)==135
    assert sum(x["boundary"] for x in data["scan"]["counts"])==270
    # Fresh canonicalization against the currently built nauty.
    for r,t in zip(cases,C.index([r["host"] for r in cases])):
        assert t["graph6"]==r["host"];r["canonical"]=t["canonical"]
    hits,tested=three_axes(cases)
    reduced=defaultdict(list);families=defaultdict(list);residual=defaultdict(list)
    byorder=Counter();profiles=Counter()
    for r in cases:
        r["three_axis_models"]=hits.get(r["canonical"],[])
        if r["reduction"]:
            z=r["reduction"];key=z["core_canonical"];reduced[key].append(r)
            continue
        byorder[r["order"]]+=1
        # The block-system lemma: a size-n/3 selection which is larger than
        # both the number and the size of the blocks must be a cluster graph
        # or its complement, with the equivalence classes determined by the
        # restricted partition. All simultaneously active partitions agree.
        for w in r["maximum_selections"]:
            S=set(w["selected_vertices"]);active=[]
            G=C.read(w["subgraph_graph6"]);v=w["selected_vertices"]
            for b in r["block_profiles"]:
                if len(S)<=max(b["blocks"],b["block_size"]):continue
                groups=[frozenset(S&set(U)) for U in b["partition"] if S&set(U)]
                q={x:i for i,U in enumerate(groups) for x in U}
                same=[G.has_edge(i,j) for i,j in itertools.combinations(range(len(v)),2) if q[v[i]]==q[v[j]]]
                diff=[G.has_edge(i,j) for i,j in itertools.combinations(range(len(v)),2) if q[v[i]]!=q[v[j]]]
                assert same and diff and len(set(same))==len(set(diff))==1 and same[0]!=diff[0],"block lemma failure"
                active.append((frozenset(groups),same[0]))
            assert len(set(active))<=1,"active equivalences disagree"
        if r["structural_group"]=="generalized three-layer clique cover":
            allcovers=[x for x in r["three_layer_models"] if x["family"]=="generalized three-layer clique cover"]
            chosen=next((x for x in allcovers if x["s"]==1 and x["t"]>=4 and x["X"]=="M" and x["Y"]=="0"),None)
            if chosen:key="rectangular rook R(3,t)"
            else:
                chosen=next((x for x in allcovers if x["s"]>=2 and x["t"]>=2 and x["X"] in ("M","Mbar") and x["Y"]=="1"),None)
                assert chosen,"unexpected generalized cover template"
                key="C3(s,t;"+chosen["X"]+",1)"
            families[key].append((r,chosen))
        elif r["structural_group"]=="primitive":
            families["primitive exceptional candidates"].append((r,None))
        elif r["three_axis_models"] and r["structural_group"] in ("aligned 3-point fibres","three blocks (no 3-point system)"):
            q=r["three_axis_models"][0];dims=q["dimensions"];rels=q["difference_masks"]
            # m varies along the last axis in the common 3x2xm constructions.
            key="three-coordinate "+str(dims[:2])+"; masks "+str(rels)
            families[key].append((r,q))
        elif r["three_layer_models"] and r["structural_group"]=="homogeneous three-layer extension":
            families["homogeneous three-layer extensions"].append((r,r["three_layer_models"][0]))
        elif r["products"]:
            families["other exact two-factor products"].append((r,r["products"][0]))
        else:
            residual[r["structural_group"]].append(r)
        for b in r["block_profiles"]:
            if b["blocks"]==3 or b["block_size"]==3:
                profiles[(b["block_size"]==3,b["blocks"]==3,b["uniform_cross_degrees"],b["matching_alignment"])]+=1
    assert sum(map(len,reduced.values()))+sum(map(len,families.values()))+sum(map(len,residual.values()))==135
    def brief(r):
        return {k:r[k] for k in ("order","degree","maximum","host","complement","link","complement_link","named","primitive","structural_group")}
    groups=[]
    for code,rows in sorted(reduced.items(),key=lambda x:(x[1][0]["reduction"]["core_order"],x[0])):
        r=rows[0];z=r["reduction"]
        items=defaultdict(list)
        for x in rows:items[x["reduction"]["kind"]].append(x["reduction"]["multiplicity"])
        groups.append(dict(base=code,base_names=r["core_names"],core_order=z["core_order"],core_mu=z["core_mu"],core_clique_mu=z["core_clique_mu"],core_link=z["core_link"],multiplicities={k:sorted(v) for k,v in items.items()},classes=len(rows),examples=[brief(x) for x in rows]))
    report={"schema":"eppa-exact-third-family-summary-v1","counts":data["full_groups"],"boundary_graphs":270,"classes":135,
            "three_axis_models_tested":tested,"reduced_bases":groups,
            "families":{k:[{**brief(r),"model":m} for r,m in v] for k,v in families.items()},
            "residual":{k:[brief(r) for r in v] for k,v in residual.items()},
            "coverage_note":"Complete through order 37, exact 3*mu=n. Product models certify graph identity, not universal occupancy."}
    a.out.mkdir(parents=True,exist_ok=True)
    (a.out/"family-summary.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
    # Keep compact model evidence and the full original per-case report separately.
    (a.out/"three-axis-matches.json").write_text(json.dumps({r["host"]:r["three_axis_models"] for r in cases if r["three_axis_models"]},indent=2)+"\n")
    print("BOUNDARY_FAMILIES",json.dumps({k:len(v) for k,v in families.items()}),flush=True)
    print("BOUNDARY_RESIDUAL",json.dumps({k:len(v) for k,v in residual.items()}),flush=True)
    print("BOUNDARY_REDUCED_BASES",json.dumps([{k:v for k,v in g.items() if k!="examples"} for g in groups]),flush=True)
    print("BOUNDARY_AXES",json.dumps({"models":tested,"matches":len(hits),"active_block_lemma":"all checked"}),flush=True)
if __name__=="__main__":main()
