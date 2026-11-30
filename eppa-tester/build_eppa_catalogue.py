#!/usr/bin/env python3
"""Build a restartable complement-complete census of maximal EPPA selections.

One exact search per complementary isomorphism pair. Both original alltrans
labellings are retained. An interrupted host has no purported complete list.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
import networkx as nx
from witness_io import read_witnesses
import exact_triangular
import exact_double_families

HERE = Path(__file__).resolve().parent
DATA = HERE/"data"/"alltrans"
COUNTS = [0,1,2,2,4,3,8,4,14,9,22,8,74,14,56,48,286,36,380,60,1214,240,816,188,15506,464,4236,1434,25850,1182,46308,2192,677402,6768,132580,11150,1963202,14602,814216,48462,13104170,52488,9462226,99880,39134640,399420,34333800,364724]

def g6(H):
    return nx.to_graph6_bytes(H,header=False).decode("ascii").strip()

def read(code):
    return nx.from_graph6_bytes(code.encode("ascii"))

def induced(H,S):
    S=sorted(S)
    G=nx.Graph()
    G.add_nodes_from(S)
    G.add_edges_from(H.subgraph(S).edges)
    return g6(G)

def index(codes):
    codes=list(codes)
    p=subprocess.run([str(HERE/"graph-index")],input="\n".join(codes)+"\n",
                     text=True,capture_output=True,check=True)
    result=[json.loads(s) for s in p.stdout.splitlines()]
    if [x["graph6"] for x in result]!=codes:
        raise ValueError("native index order mismatch")
    return result

def load_order(n):
    codes=(DATA/f"alltrans{n}.g6").read_text(encoding="ascii").splitlines()
    codes=[s.strip().removeprefix(">>graph6<<") for s in codes if s.strip()!=">>graph6<<" and s.strip()]
    if len(codes)!=COUNTS[n] or len(set(codes))!=COUNTS[n]:
        raise ValueError(f"wrong order {n} census size: {len(codes)} vs {COUNTS[n]}")
    if any(len(read(s))!=n for s in codes):
        raise ValueError(f"wrong host order in alltrans{n}")
    return codes

def group_hosts(entries,n):
    by={}
    all_edges=n*(n-1)//2
    for a in entries:
        # The canonical code always belongs to the sparser orientation.
        key=(a["canonical"] if 2*a["edges"]<all_edges else
             a["complement_canonical"] if 2*a["edges"]>all_edges else
             min(a["canonical"],a["complement_canonical"]))
        by.setdefault(key,[]).append(a)
    for key,group in sorted(by.items()):
        group.sort(key=lambda a:(a["edges"],a["canonical"],a["graph6"]))
        if group[0]["canonical"]!=key:
            raise ValueError("missing sparse complement representative")
        if len(group)!=(1 if group[0]["canonical"]==group[0]["complement_canonical"] else 2):
            raise ValueError("missing or duplicate complementary isomorphism classes")
        yield key,group

def transport(rep,target,rows):
    """Translate between the original host labellings, checking all edges."""
    comp=target["canonical"]!=rep["canonical"]
    lab=target["complement_lab"] if comp else target["lab"]
    if (target["complement_canonical"] if comp else target["canonical"])!=rep["canonical"]:
        raise ValueError("incorrect complement pair")
    n=len(lab)
    P=[None]*n
    for u,v in zip(rep["lab"],lab):
        P[u]=v
    A,B=read(rep["graph6"]),read(target["graph6"])
    if sorted(P)!=list(range(n)) or any(A.has_edge(i,j)!=(B.has_edge(P[i],P[j])!=comp)
                                         for i in range(n) for j in range(i)):
        raise ValueError("invalid canonical-labelling transport")
    return [{"selected_vertices":S,"subgraph_graph6":induced(B,S)}
            for row in rows for S in [sorted(P[v] for v in row["selected_vertices"])]]

def orbit(mask,gens):
    result={mask}
    todo=[mask]
    for a in todo:
        for gen in gens:
            b=sum(1<<gen[v] for v in range(len(gen)) if a>>v&1)
            if b not in result:
                result.add(b)
                todo.append(b)
    return result

def disconnected_maxima(H,solve):
    """Exact reduction to one connected component of a vertex-transitive host.

    If S meets multiple components, each S_i is a clique (otherwise a
    nonedge inside a component maps to a cross-component nonedge). EPPA
    transports each S_i into a largest selected clique Q. Filling all
    components with copies of Q is EPPA by independent component maps.
    Thus maxima are either a nonclique maximal witness in one component,
    or copies in every component of an inclusion-maximal EPPA clique in C.
    """
    blocks=[sorted(B) for B in nx.connected_components(H)]
    if len(blocks)<2:
        raise ValueError("expected disconnected host")
    base=blocks[0]
    C=nx.Graph()
    C.add_nodes_from(range(len(base)))
    C.add_edges_from((i,j) for i,j in itertools.combinations(range(len(base)),2)
                     if H.has_edge(base[i],base[j]))
    code=g6(C)
    local_info=index([code])[0]
    comp_result=solve(code)
    if comp_result["status"]!="complete":
        return comp_result
    maxima=[r["selected_vertices"] for r in comp_result["witnesses"]]
    result=[]
    good_cliques=set()
    for S in maxima:
        if C.subgraph(S).number_of_edges()!=len(S)*(len(S)-1)//2:
            result.append([base[i] for i in S])
        for Q in nx.find_cliques(C.subgraph(S)):
            good_cliques.update(orbit(sum(1<<v for v in Q),local_info["generators"]))
    # Only maximal cliques of each witness are in good_cliques, so test
    # arbitrary containment (a one-vertex extension need not be listed).
    maximal_cliques=set()
    for a in sorted(good_cliques,key=lambda b:(-b.bit_count(),b)):
        if not any(a&b==a for b in maximal_cliques):
            maximal_cliques.add(a)
    maps=[]
    for block in blocks:
        matcher=nx.algorithms.isomorphism.GraphMatcher(C,H.subgraph(block))
        if not matcher.is_isomorphic():
            raise ValueError("components are not isomorphic")
        maps.append(matcher.mapping.copy())
    while maximal_cliques:
        a=min(maximal_cliques)
        maximal_cliques.difference_update(orbit(a,local_info["generators"]))
        result.append(sorted(P[v] for P in maps for v in C if a>>v&1))
    return {"status":"complete","method":"disconnected-component-reduction",
            "witnesses":[{"selected_vertices":S,"subgraph_graph6":induced(H,S)} for S in result]}

def solve_connected(code,timeout,solver,threshold=Fraction(0),*,family_shortcuts=True):
    with tempfile.TemporaryDirectory(prefix="eppa-census-") as tmp:
        path=Path(tmp)/"host.g6"
        path.write_text(code+"\n",encoding="ascii")
        out=Path(tmp)/"witnesses.json"
        cmd=[str(HERE/solver),"--format","g6","--json",str(out),"--include-disconnected"]
        if not family_shortcuts:
            cmd+=["--no-family-shortcuts"]
        if threshold:
            cmd+=["--threshold",f"{threshold.numerator}/{threshold.denominator}"]
        try:
            with (Path(tmp)/"stderr.log").open("w") as log:
                p=subprocess.run(cmd+[str(path)],stdout=subprocess.DEVNULL,stderr=log,timeout=timeout)
            if p.returncode:
                return {"status":"error","method":solver,"error":f"exit {p.returncode}"}
            data,H,rows=read_witnesses(out)
            if data["status"]!="complete" or data["host_graph6"]!=code:
                raise ValueError("unexpected solver output")
            return {"status":"complete","method":data["method"],
                    "witnesses":data["witnesses"]}
        except subprocess.TimeoutExpired:
            return {"status":"timeout","method":solver}
        except Exception as e:
            return {"status":"error","method":solver,"error":str(e)}

def solve_group(group,args):
    rep=group[0]
    H=read(rep["graph6"])
    threshold=args.threshold
    family_shortcuts=getattr(args,"family_shortcuts",True)
    minimum=max(1,(len(H)*threshold.numerator+threshold.denominator-1)//threshold.denominator)
    structural=exact_triangular.solve(H,index) if family_shortcuts else None
    if family_shortcuts and rep["graph6"] in exact_double_families.ORDER36_DOUBLE_FAMILIES:
        expected_codes,method=exact_double_families.ORDER36_DOUBLE_FAMILIES[rep["graph6"]]
        if {x["graph6"] for x in group} != expected_codes:
            raise ValueError("unexpected original complement labels for pinned double family")
        structural=exact_double_families.solve(H)
        if structural is None or structural["method"]!=method:
            raise ValueError("pinned double family failed exact adjacency recognition")
    if structural is not None:
        result=structural
    elif not nx.is_connected(H):
        if args.skip_disconnected:
            result={"status":"excluded_disconnected_pair","method":"scope"}
        else:
            # A connected component is <= n/2. Its complete list, not a
            # thresholded list, is needed for the reduction.
            result=disconnected_maxima(H,lambda code:solve_connected(code,args.timeout,args.solver,family_shortcuts=family_shortcuts))
    else:
        result=solve_connected(rep["graph6"],args.timeout,args.solver,threshold,family_shortcuts=family_shortcuts)
    rows=[]
    for target in group:
        record={"schema":"eppa-catalogue-v1","host_graph6":target["graph6"],
                "canonical_graph6":target["canonical"],"order":len(H),
                "edges":target["edges"],"generators":target["generators"],
                "connected":nx.is_connected(read(target["graph6"])),
                "complement_graph6":next((a["graph6"] for a in group if a is not target),target["graph6"]),
                "minimum_vertices":minimum,"computed_from":rep["graph6"],
                "complement_transport":target["canonical"]!=rep["canonical"],
                "status":result["status"],"method":result["method"]}
        if result["status"]=="complete":
            witnesses=transport(rep,target,result["witnesses"])
            record["witnesses"]=sorted((r for r in witnesses if len(r["selected_vertices"])>=minimum),
                                       key=lambda r:(-len(r["selected_vertices"]),r["selected_vertices"]))
        elif "error" in result:
            record["error"]=result["error"]
        rows.append(record)
    return rows

def safe_group(group,args):
    try:
        return solve_group(group,args)
    except Exception as e:
        return [{"schema":"eppa-catalogue-v1","host_graph6":a["graph6"],"order":len(a["lab"]),
                 "status":"error","error":str(e)} for a in group]

def orders(value):
    return sorted({n for p in value.split(",") for n in
                   (range(int(p.split("-")[0]),int(p.split("-")[1])+1) if "-" in p else [int(p)])})

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--orders",default="1-25")
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--resume-dir",type=Path,help="Prior merged per-order catalogue, reuse compatible complete entries")
    p.add_argument("--shards",type=int,default=1)
    p.add_argument("--shard",type=int,default=0)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--timeout",type=float,default=10)
    p.add_argument("--solver",choices=("eppa","eppa_transversal"),default="eppa")
    p.add_argument("--threshold",type=Fraction,default=Fraction(0))
    p.add_argument("--skip-disconnected",action="store_true")
    a=p.parse_args()
    if not 0<=a.shard<a.shards or not 0<=a.threshold<=1 or a.jobs<1 or a.timeout<=0:
        p.error("invalid shard, threshold, jobs, or timeout")
    a.output.mkdir(parents=True,exist_ok=True)
    for n in orders(a.orders):
        if not 1<=n<=len(COUNTS)-1:
            p.error(f"supported census orders 1..{len(COUNTS)-1}")
        entries=index(load_order(n))
        # Group before sharding, so a complement pair can never be split.
        groups=[g for i,(_,g) in enumerate(group_hosts(entries,n)) if i%a.shards==a.shard]
        path=a.output/f"eppa{n:02d}-{a.shard:03d}.jsonl"
        cache={}
        previous=(a.resume_dir/f"eppa{n:02d}.jsonl") if a.resume_dir else None
        for source in ([previous] if previous and previous.is_file() else []) + ([path] if path.exists() else []):
            for line in source.read_text().splitlines():
                try:
                    row=json.loads(line)
                    cache[row["host_graph6"]]=row
                except (ValueError,KeyError):
                    continue
        m=max(1,(n*a.threshold.numerator+a.threshold.denominator-1)//a.threshold.denominator)
        pending=[g for g in groups if not all(cache.get(x["graph6"],{}).get("status")=="complete"
                    and cache[x["graph6"]].get("minimum_vertices")==m for x in g)]
        # Append in completion order, flushing every pair; resume keeps the
        # latest row per original graph6. Only exact compatible rows are reused.
        with path.open("a",encoding="ascii") as out, ThreadPoolExecutor(max_workers=a.jobs) as pool:
            from concurrent.futures import as_completed
            futures=[pool.submit(safe_group,g,a) for g in pending]
            for i,f in enumerate(as_completed(futures),1):
                for row in f.result():
                    out.write(json.dumps(row,separators=(",",":"))+"\n")
                    cache[row["host_graph6"]]=row
                out.flush()
                if i%100==0:
                    print(f"order {n} shard {a.shard}: {i}/{len(pending)} new pairs",flush=True)
        wanted={x["graph6"] for g in groups for x in g}
        tmp=path.with_suffix(".tmp")
        tmp.write_text("".join(json.dumps(cache[s],separators=(",",":"))+"\n" for s in sorted(wanted)),
                       encoding="ascii")
        tmp.replace(path)
        from collections import Counter
        print(f"order {n} shard {a.shard}: {dict(Counter(cache[s]['status'] for s in wanted))}",flush=True)

if __name__=="__main__":
    main()
