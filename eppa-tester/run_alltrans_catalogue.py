#!/usr/bin/env python3
"""Run labelled EPPA searches over Holt–Royle alltrans graph6 data."""
from __future__ import annotations
import argparse
import concurrent.futures
import csv
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import networkx as nx

import classify_eppa_witness as cew
import generate_alltrans as ga
from cover_shortcut import find_cover_certificate
from witness_io import SCHEMA, read_witnesses, same_witness_orbits, verify_cover_certificate

HERE = Path(__file__).resolve().parent

def parse_orders_spec(specs):
    orders = []
    for spec in specs:
        for part in spec.split(","):
            if "-" in part:
                a,b = map(int,part.split("-",1))
                if not 1 <= a <= b <= 128:
                    raise ValueError("invalid order range")
                orders.extend(range(a,b+1))
            else:
                n = int(part)
                if not 1 <= n <= 128:
                    raise ValueError("orders must be between 1 and 128")
                orders.append(n)
    return sorted(set(orders))

def threshold_arg(value):
    try:
        if "/" not in value or any(not part.isdigit() or len(part)>9 for part in value.split("/")):
            raise ValueError()
        f = Fraction(value)
        if not 0 < f <= 1:
            raise ValueError()
        return f
    except (ValueError,ZeroDivisionError):
        raise argparse.ArgumentTypeError("threshold must be a fraction 0 < a/b <= 1")

def solve_and_classify_one(task):
    order,idx,g6,args = task
    H = nx.from_graph6_bytes(g6.encode("ascii"))
    t0 = time.monotonic()
    result = {"order":order,"index":idx,"graph6":g6,"edges":H.number_of_edges()}
    p,q = args.threshold.numerator,args.threshold.denominator
    threshold = {"numerator":p,"denominator":q,"minimum_vertices":(p*order+q-1)//q}
    def save(data):
        if args.witness_dir:
            path = args.witness_dir / f"n{order}-{idx:05d}.json"
            path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")

    try:
        if args.cover_shortcut and (nx.is_connected(H) or args.include_disconnected):
            row = find_cover_certificate(H)
            if row is not None:
                data = {"schema":SCHEMA,"host_graph6":g6,"threshold":threshold,
                        "status":"cover_certificate","method":"explicit-uniform-cover",
                        "automorphism_backend":"constructive","witnesses":[row]}
                G = nx.from_graph6_bytes(row["subgraph_graph6"].encode("ascii"))
                verify_cover_certificate(H,row)
                save(data)
                pairs = cew.classify_witness_records(H,[(row,G)],args.templates)
                if any(r["classification_status"]=="unclassified" for r in pairs):
                    raise RuntimeError("explicit cover not recognized by classifier")
                return {**result,"status":"cover_certificate","complete_enumeration":False,
                        "witness_data":data,"pairs":pairs,"seconds":round(time.monotonic()-t0,4)}

        with tempfile.TemporaryDirectory(prefix=f"eppa_n{order}_{idx}_") as tmp:
            tmp_path = Path(tmp)
            graph_file = tmp_path/"host.g6"
            graph_file.write_text(g6+"\n",encoding="ascii")
            genargs = []
            if args.backend == "bliss":
                # Historical regression backend, explicitly selected only.
                import igraph as ig
                import get_gens as gg
                ig_g = ig.Graph(n=order,edges=list(H.edges),directed=False)
                gens = ig_g.automorphism_group()
                gens_file = tmp_path/"gens.txt"
                gens_file.write_text("["+", ".join(gg.perm_to_cycles(p) for p in gens)+"]",encoding="utf-8")
                genargs = [str(gens_file)]

            def run_solver(binary):
                outfile = tmp_path/(binary+".json")
                cmd = [str(HERE/binary),"--format","g6","--threshold",f"{p}/{q}",
                       "--json",str(outfile)]
                if args.include_disconnected:
                    cmd.append("--include-disconnected")
                if args.obstacles:
                    cmd.append("--obstacles")
                cmd += [str(graph_file),*genargs]
                proc = subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,
                                      text=True,timeout=args.timeout)
                if proc.returncode:
                    raise RuntimeError(f"{binary} exit {proc.returncode}: {proc.stderr[-1000:]}")
                data,host,rows = read_witnesses(outfile)
                if data["host_graph6"] != g6.removeprefix(">>graph6<<"):
                    raise RuntimeError("solver returned different labelled host")
                return data,rows

            if args.solver in ("old","both"):
                old,old_rows = run_solver("eppa")
            if args.solver in ("new","both"):
                new,new_rows = run_solver("eppa_transversal")
            if args.solver == "both":
                if old["status"] != new["status"] or not same_witness_orbits(H,old["witnesses"],new["witnesses"]):
                    raise RuntimeError("solvers disagree on marked-host embedding orbits")
            data,rows = (new,new_rows) if args.solver=="new" else (old,old_rows)
            save(data)
            pairs = cew.classify_witness_records(H,rows,args.templates)
            unclassified = [r["subgraph_graph6"] for r in pairs if r["classification_status"]=="unclassified"]
            status = ("skipped_disconnected" if data["status"]=="skipped_disconnected"
                      else "failed" if unclassified else "passed")
            return {**result,"status":status,"complete_enumeration":data["status"]=="complete",
                    "witness_data":data,"pairs":pairs,"unclassified":unclassified,
                    "num_maximal_half":sum(r["subgraph_order"]*2>=order for r in pairs),
                    "seconds":round(time.monotonic()-t0,4)}
    except subprocess.TimeoutExpired:
        return {**result,"status":"timeout","complete_enumeration":False,
                "seconds":round(time.monotonic()-t0,4)}
    except Exception as e:
        return {**result,"status":"error","complete_enumeration":False,"error":str(e),
                "seconds":round(time.monotonic()-t0,4)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orders",nargs="+",default=["4-14"],help="Orders/ranges, e.g. 4-15 20 27")
    parser.add_argument("--g6-file",type=Path,help="Explicit .g6/.g6.gz file, one order")
    parser.add_argument("--alltrans-dir",type=Path,help="Explicit degree-split directory, one order")
    parser.add_argument("-j","--jobs",type=int,default=os.cpu_count() or 1)
    parser.add_argument("--solver",choices=("old","new","both"),default="old")
    parser.add_argument("--backend",choices=("native","bliss","enumeration"),default="native")
    parser.add_argument("--threshold",type=threshold_arg,default=Fraction(1,2))
    parser.add_argument("--include-disconnected",action="store_true")
    parser.add_argument("--obstacles",action="store_true",help="Save all minimal obstacles with the BFS solver")
    parser.add_argument("--include-complements",action="store_true")
    parser.add_argument("--cover-shortcut",action="store_true",
                        help="Construct an explicit half witness for uniform covers; NOT exhaustive")
    parser.add_argument("--limit-per-order",type=int,default=0)
    parser.add_argument("--filter-g6",action="append",default=[])
    parser.add_argument("--templates",type=Path,default=cew.DEFAULT_TEMPLATES)
    parser.add_argument("--timeout",type=float,help="Per-solver wall-clock limit in seconds")
    parser.add_argument("--out-json",type=Path)
    parser.add_argument("--out-tsv",type=Path)
    parser.add_argument("--witness-dir",type=Path,help="Save one labelled witness JSON per host")
    args = parser.parse_args()
    try:
        orders = parse_orders_spec(args.orders)
    except ValueError as e:
        parser.error(str(e))
    if args.jobs < 1 or args.limit_per_order < 0 or (args.timeout is not None and args.timeout <= 0):
        parser.error("jobs and timeout must be positive, limit nonnegative")
    if (args.g6_file or args.alltrans_dir) and len(orders)!=1:
        parser.error("custom catalogue requires exactly one order")
    if args.g6_file and args.alltrans_dir:
        parser.error("choose one custom catalogue source")
    if args.obstacles and (args.solver!="old" or args.cover_shortcut):
        parser.error("--obstacles requires the BFS solver (--solver old), without the cover shortcut")
    if args.cover_shortcut and (args.threshold!=Fraction(1,2) or args.solver=="both"):
        parser.error("cover shortcut is half-threshold only and cannot be used for cross-solver audit")
    if args.witness_dir:
        args.witness_dir.mkdir(parents=True,exist_ok=True)
        if any(args.witness_dir.glob('n*-*.json')):
            parser.error('witness directory already contains census output; use a fresh directory')
    bins = ["eppa"] if args.solver=="old" else ["eppa_transversal"] if args.solver=="new" else ["eppa","eppa_transversal"]
    subprocess.run(["make","-C",str(HERE),"NAUTY="+("1" if args.backend=="native" else "0"),*bins],check=True)

    tasks,stats = [],{}
    for n in orders:
        g6_all = ga.load_alltrans_g6(n,HERE,g6_file=args.g6_file,alltrans_dir=args.alltrans_dir)
        if args.filter_g6:
            g6_all = [g for g in g6_all if g in set(args.filter_g6)]
            if not g6_all and len(orders)==1:
                parser.error("no catalogue entry matches --filter-g6")
        # Density-based complement filtering assumes a complete catalogue.
        # Never drop a requested graph just because its complement is sparse.
        dedup = not (args.include_complements or args.filter_g6 or args.g6_file or args.alltrans_dir)
        final,disconnected,skip_comp = ga.filter_and_deduplicate(
            n,g6_all,dedup_complements=dedup,split_disconnected=not args.include_disconnected)
        eligible_count = len(final)
        if args.limit_per_order:
            final = final[:args.limit_per_order]
        stats[n] = {"total_catalog":len(g6_all),"tested":len(final),
                    "skipped_disconnected":len(disconnected),"skipped_complement_pairs":skip_comp,
                    "skipped_limit":eligible_count-len(final)}
        for idx,(g6,_,_) in enumerate(final):
            tasks.append((n,idx,g6,args))
    print(f"Dispatching {len(tasks)} hosts across orders {orders} using {args.jobs} workers")
    start = time.monotonic()
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for r in pool.map(solve_and_classify_one,tasks,chunksize=1):
            results.append(r)
            if r["status"] in ("failed","error","timeout"):
                print(f'{r["status"]} n={r["order"]} g6={r["graph6"]}: {r.get("error",r.get("unclassified",""))}',file=sys.stderr)
    counts = {s:sum(r["status"]==s for r in results) for s in
              ("passed","failed","error","timeout","skipped_disconnected","cover_certificate")}
    failures = counts["failed"]+counts["error"]+counts["timeout"]
    payload = {"schema":"eppa-census-v1","orders":orders,"solver":args.solver,"backend":args.backend,
               "threshold":str(args.threshold),"include_disconnected":args.include_disconnected,
               "include_complements":args.include_complements,"cover_shortcut":args.cover_shortcut,
               "order_stats":stats,"counts":counts,"elapsed_seconds":round(time.monotonic()-start,3),
               "failures":failures,"results":results}
    print(json.dumps(counts,sort_keys=True))
    if args.out_json:
        args.out_json.write_text(json.dumps(payload,indent=2)+"\n",encoding="utf-8")
    if args.out_tsv:
        with args.out_tsv.open("w",newline="",encoding="utf-8") as f:
            writer = csv.writer(f,delimiter="\t")
            writer.writerow(["order","index","graph6","edges","status","complete_enumeration","seconds","witness_count"])
            for r in results:
                writer.writerow([r["order"],r["index"],r["graph6"],r["edges"],r["status"],
                                 r["complete_enumeration"],r["seconds"],len(r.get("pairs",[]))])
    return 1 if failures else 0

if __name__ == "__main__":
    raise SystemExit(main())
