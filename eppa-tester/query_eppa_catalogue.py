#!/usr/bin/env python3
"""Search both orientations of the EPPA catalogue using graph6 queries.

A query graph need not itself be maximal: EPPA is inherited by induced
subgraphs of a selected EPPA graph. Positive answers include an actual
query-to-host embedding. Nonmatches below the computed coverage threshold
are explicitly unknown.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
import networkx as nx


def decode(code):
    return nx.from_graph6_bytes(code.strip().encode("ascii"))


def load_rows(directory, n):
    merged = directory / f"eppa{n:02d}.jsonl"
    sources = [merged] if merged.is_file() else sorted(directory.glob(f"eppa{n:02d}-*.jsonl"))
    if not sources:
        return None
    records = {}
    for path in sources:
        for line in path.read_text(encoding="ascii").splitlines():
            record = json.loads(line)
            records[record["host_graph6"]] = record
    return list(records.values())


def embedding(witness, query):
    """Return query vertex -> original host vertex, or None."""
    vertices = witness["selected_vertices"]
    if len(vertices) < len(query):
        return None
    W = decode(witness["subgraph_graph6"])
    if len(W) != len(vertices):
        raise ValueError("inconsistent witness labels")
    k, m = len(query), len(W)
    e, f = query.number_of_edges(), W.number_of_edges()
    if e > f or k*(k-1)//2-e > m*(m-1)//2-f:
        return None
    if k == m and hasattr(nx, "vf2pp_isomorphism"):
        mapping = nx.vf2pp_isomorphism(query, W)
        if mapping is None:
            return None
        return [vertices[mapping[i]] for i in range(k)]
    matcher = nx.algorithms.isomorphism.GraphMatcher(W, query)
    # This is induced subgraph isomorphism, not monomorphism.
    mapping = next(matcher.subgraph_isomorphisms_iter(), None)
    if mapping is None:
        return None
    inverse = {v:u for u,v in mapping.items()}
    return [vertices[inverse[i]] for i in range(k)]


def search_record(record, query=None, occupancy=Fraction(0)):
    n = record["order"]
    minimum = max(1, (n*occupancy.numerator+occupancy.denominator-1)//occupancy.denominator)
    if query is not None and not minimum <= len(query) <= n:
        return "excluded", None
    if record["status"] != "complete":
        return "unknown", None
    coverage = record["minimum_vertices"]
    requested = len(query) if query is not None else minimum
    matches = []
    for w in record["witnesses"]:
        if query is None:
            if len(w["selected_vertices"]) >= minimum:
                matches.append(w)
        else:
            E = embedding(w, query)
            if E is not None:
                matches.append({**w, "query_embedding": E})
    if matches:
        return "match", {
            "host_graph6": record["host_graph6"],
            "order": n,
            "edges": record.get("edges"),
            "complement_graph6": record.get("complement_graph6"),
            "matching_maximal_witnesses": matches,
            "all_matching_orbits_known": coverage <= requested,
            "minimum_computed_vertices": coverage,
        }
    return ("no_match" if coverage <= requested else "unknown"), None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue", type=Path, help="Directory containing merged or sharded JSONL data")
    p.add_argument("--graph6", help="Query graph (any labelling); omit to list witnesses by occupancy")
    p.add_argument("--orders", default=None, help="Comma-separated orders or inclusive ranges")
    p.add_argument("--min-occupancy", type=Fraction, default=Fraction(0))
    p.add_argument("--connected-only", action="store_true")
    args = p.parse_args()
    if not 0 <= args.min_occupancy <= 1:
        p.error("occupancy must be between zero and one")
    if args.orders is None:
        manifest=args.catalogue/"index.json"
        args.orders=",".join(str(r["order"]) for r in json.loads(manifest.read_text())["orders"]) if manifest.exists() else "1-25"
    if not re.fullmatch(r"\d+(-\d+)?(,\d+(-\d+)?)*",args.orders):
        p.error("invalid order selection")
    orders = set()
    for part in args.orders.split(","):
        a,sep,b=part.partition("-")
        orders.update(range(int(a),int(b)+1) if sep else [int(a)])
    if not orders or min(orders)<1 or max(orders)>30:
        p.error("supported census orders: 1..30")
    try:
        Q=decode(args.graph6) if args.graph6 is not None else None
    except (ValueError,nx.NetworkXException) as e:
        p.error(f"invalid graph6: {e}")
    if Q is not None and not len(Q):
        p.error("query must be nonempty")
    summary={"matches":0,"no_match":0,"unknown":0,"excluded":0,"missing_orders":[]}
    for n in sorted(orders):
        if Q is not None and n<len(Q):
            continue
        rows=load_rows(args.catalogue,n)
        if rows is None:
            summary["missing_orders"].append(n)
            continue
        for r in rows:
            if args.connected_only and not r.get("connected",nx.is_connected(decode(r["host_graph6"]))):
                summary["excluded"]+=1
                continue
            status,answer=search_record(r,Q,args.min_occupancy)
            summary[status if status!="match" else "matches"]+=1
            if answer is not None:
                print(json.dumps(answer,separators=(",",":")))
    print(json.dumps(summary),file=sys.stderr)

if __name__=="__main__":
    main()
