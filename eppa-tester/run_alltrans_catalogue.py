#!/usr/bin/env python3
"""Run the EPPA solver + Theorem 1.2 classifier over vertex-transitive graph catalogues.

For each order N:
  1. Loads vertex-transitive graphs from `data/alltrans/alltransN.g6`, extracted
     `alltransN/alltransN_k=*`, or an explicit `--g6-file`.
  2. By default filters out disconnected G / complement(G) (unless
     `--include-disconnected` is passed) and deduplicates complement pairs via
     Theorem 1.2's complementation symmetry (unless `--include-complements` is
     passed). Note: `--include-disconnected` tests disconnected hosts too!
  3. Computes Bliss generators via python-igraph (`get_gens.py` logic), runs
     `./eppa` (and optionally `./eppa_transversal` with `--solver both`) with
     `--format new --half --best 1` inside an isolated temporary workdir.
  4. Reads every emitted maximal EPPA subgraph `*_subgraph_*_v001.txt` and
     checks `classify_eppa_witness.classify_pair(H, G)`. Fails loudly if any
     pair is unclassified or if `--solver both` disagrees.

Example usage:
    python3 run_alltrans_catalogue.py --orders 4-15 -j 8
    python3 run_alltrans_catalogue.py --orders 27 --filter-g6 schlafli_only
"""
from __future__ import annotations

import argparse
import concurrent.futures
import csv
import glob
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import igraph as ig
import networkx as nx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import classify_eppa_witness as cew
import generate_alltrans as ga
import get_gens as gg


def parse_orders_spec(specs: list[str]) -> list[int]:
    orders: list[int] = []
    for spec in specs:
        for part in spec.split(","):
            part = part.strip()
            if not part:
                continue
            if "-" in part:
                a_str, b_str = part.split("-", 1)
                a, b = int(a_str), int(b_str)
                orders.extend(range(a, b + 1))
            else:
                orders.append(int(part))
    return sorted(set(orders))


def solve_and_classify_one(task: tuple) -> dict:
    order, idx, g6, adj, solver_mode, templates_path, include_outer_only_skip = task
    n = len(adj)
    edges = [(u, v) for u, nbrs in enumerate(adj) for v in nbrs if u < v]
    t0 = time.monotonic()

    with tempfile.TemporaryDirectory(prefix=f"eppa_n{order}_{idx}_") as tmp:
        tmp_path = Path(tmp)
        txt_file = tmp_path / "host.txt"
        gens_file = tmp_path / "host_gens.txt"
        ga.write_eppa(txt_file, adj)

        ig_g = ig.Graph(n=n, edges=edges, directed=False)
        gens = ig_g.automorphism_group()
        formatted_gens = "[" + ", ".join(gg.perm_to_cycles(p) for p in gens) + "]"
        gens_file.write_text(formatted_gens, encoding="utf-8")

        def run_solver(bin_name: str, base_name: str) -> list[tuple[nx.Graph, list[str]]]:
            cmd = [
                str(HERE / bin_name),
                "--format",
                "new",
                "--half",
                "--best",
                "1",
                "--base",
                str(tmp_path / base_name),
                str(txt_file),
                str(gens_file),
            ]
            proc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
            if proc.returncode != 0:
                raise RuntimeError(f"{bin_name} failed on n={order} g6={g6}: {proc.stderr[-500:]}")
            results = []
            for meta in sorted(tmp_path.glob(f"{base_name}_subgraph_*_v001.txt")):
                H_meta, Gs = cew.parse_solver_metadata_txt(meta)
                if not Gs:
                    continue
                G = Gs[0]
                cases = cew.classify_pair(H_meta, G, templates_path=templates_path)
                results.append((G, cases))
            return results

        if solver_mode in ("old", "both"):
            res_old = run_solver("eppa", "orig")
        else:
            res_old = []

        if solver_mode in ("new", "both"):
            res_new = run_solver("eppa_transversal", "trans")
        else:
            res_new = []

        if solver_mode == "both":
            if len(res_old) != len(res_new):
                raise RuntimeError(
                    f"Solver count mismatch on n={order} g6={g6}: eppa={len(res_old)} vs transversal={len(res_new)}"
                )
            used = set()
            for ga_sub, _ in res_old:
                m = next((j for j, (gb_sub, _) in enumerate(res_new) if j not in used and cew.check_iso(ga_sub, gb_sub)), None)
                if m is None:
                    raise RuntimeError(f"Solver isomorphism mismatch on n={order} g6={g6}")
                used.add(m)

        active = res_new if solver_mode == "new" else res_old
        unclassified = []
        classified_cases = []
        for G, cases in active:
            sub_g6 = cew.graph6(G)
            if not cases:
                unclassified.append(sub_g6)
            else:
                classified_cases.append({"subgraph_graph6": sub_g6, "subgraph_order": len(G), "cases": cases})

    dt = time.monotonic() - t0
    return {
        "order": order,
        "index": idx,
        "graph6": g6,
        "edges": len(edges),
        "num_maximal_half": len(active),
        "unclassified": unclassified,
        "classified": classified_cases,
        "seconds": round(dt, 4),
        "status": "passed" if not unclassified else "failed",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--orders",
        nargs="+",
        default=["4-14"],
        help="Vertex counts or ranges (e.g. 4-15, 20, 27)",
    )
    parser.add_argument("--g6-file", type=Path, default=None, help="Explicit .g6 file (with single order)")
    parser.add_argument("--alltrans-dir", type=Path, default=None, help="Explicit alltransN/ directory")
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1, help="Worker processes")
    parser.add_argument("--solver", choices=("old", "new", "both"), default="old")
    parser.add_argument("--include-disconnected", action="store_true",
                        help="Also run disconnected vertex-transitive hosts")
    parser.add_argument("--include-complements", action="store_true",
                        help="Do not skip denser complement partners")
    parser.add_argument("--limit-per-order", type=int, default=0,
                        help="Optional cap on graphs tested per order (0 = all)")
    parser.add_argument("--filter-g6", action="append", default=[],
                        help="Only test specific graph6 strings (can be repeated)")
    parser.add_argument("--templates", type=Path, default=cew.DEFAULT_TEMPLATES)
    parser.add_argument("--out-json", type=Path, default=None)
    parser.add_argument("--out-tsv", type=Path, default=None)
    args = parser.parse_args()

    needed_bins = ["eppa"] if args.solver == "old" else (["eppa_transversal"] if args.solver == "new" else ["eppa", "eppa_transversal"])
    for b in needed_bins:
        if not (HERE / b).is_file():
            subprocess.run(["make", "-C", str(HERE), b], check=True)

    orders = parse_orders_spec(args.orders)
    filter_set = set(args.filter_g6)
    tasks = []
    skipped_stats = {}

    for n in orders:
        g6_all = ga.load_alltrans_g6(
            n,
            HERE,
            g6_file=args.g6_file if len(orders) == 1 else None,
            alltrans_dir=args.alltrans_dir if len(orders) == 1 else None,
        )
        if filter_set:
            g6_all = [s for s in g6_all if s in filter_set]
        final, disconnected, skip_comp = ga.filter_and_deduplicate(
            n,
            g6_all,
            dedup_complements=not args.include_complements,
            split_disconnected=not args.include_disconnected,
        )
        if args.limit_per_order > 0:
            final = final[: args.limit_per_order]
        skipped_stats[n] = {
            "total_catalog": len(g6_all),
            "tested": len(final),
            "skipped_disconnected": len(disconnected),
            "skipped_complement_pairs": skip_comp,
        }
        for idx, (g6, adj, _e) in enumerate(final):
            tasks.append((n, idx, g6, adj, args.solver, args.templates, True))

    print(f"Dispatching {len(tasks)} vertex-transitive host(s) across orders {orders} using {args.jobs} worker(s)...")
    t_start = time.monotonic()
    results = []
    failures = 0

    with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as ex:
        for res in ex.map(solve_and_classify_one, tasks, chunksize=4):
            results.append(res)
            if res["status"] != "passed":
                failures += 1
                print(
                    f"FAIL n={res['order']} g6={res['graph6']} unclassified={res['unclassified']}",
                    file=sys.stderr,
                )

    elapsed = time.monotonic() - t_start
    total_pairs = sum(r["num_maximal_half"] for r in results)
    print(
        f"Completed {len(results)} host(s), {total_pairs} maximal half-order EPPA pair(s) "
        f"in {elapsed:.2f}s — {failures} failure(s)."
    )

    if args.out_json:
        payload = {
            "orders": orders,
            "solver": args.solver,
            "include_disconnected": args.include_disconnected,
            "include_complements": args.include_complements,
            "order_stats": skipped_stats,
            "elapsed_seconds": round(elapsed, 3),
            "failures": failures,
            "results": results,
        }
        args.out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if args.out_tsv:
        with args.out_tsv.open("w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, delimiter="\t")
            w.writerow(["order", "index", "graph6", "edges", "num_maximal_half", "status", "seconds", "sample_case"])
            for r in results:
                sample = r["classified"][0]["cases"][0] if r["classified"] else ""
                w.writerow([
                    r["order"],
                    r["index"],
                    r["graph6"],
                    r["edges"],
                    r["num_maximal_half"],
                    r["status"],
                    r["seconds"],
                    sample,
                ])

    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

