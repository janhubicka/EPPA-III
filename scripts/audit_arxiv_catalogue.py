#!/usr/bin/env python3
"""Verify catalogue archive records, graph6 labels and actual embeddings.

This is an integrity audit, not a recomputation of EPPA, full automorphism
groups, maximality or completeness of the original mathematical search.
"""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile


def require(ok, message):
    if not ok:
        raise ValueError(message)


def graph6(code):
    require(isinstance(code, str) and bool(code), "empty graph6 code")
    words = [ord(c) - 63 for c in code]
    require(all(0 <= x <= 63 for x in words), "invalid graph6 character")
    n = words[0]
    require(0 <= n <= 62, "only the small-order graph6 encoding is supported")
    bits = n * (n - 1) // 2
    require(len(words) == 1 + (bits + 5) // 6, "graph6 length")
    rows = [0] * n
    edges = 0
    k = 0
    for j in range(n):
        for i in range(j):
            if (words[1 + k // 6] >> (5 - k % 6)) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
                edges += 1
            k += 1
    if bits % 6:
        require(words[-1] & ((1 << (6 - bits % 6)) - 1) == 0, "nonzero graph6 padding")
    return rows, edges


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def is_connected(rows):
    if not rows:
        return False
    reached = frontier = 1
    while frontier:
        nxt = 0
        for u in vertices(frontier):
            nxt |= rows[u]
        frontier = nxt & ~reached
        reached |= frontier
    return reached.bit_count() == len(rows)


def audit_order(raw, entry):
    n = entry["order"]
    full = (1 << n) - 1
    require(hashlib.sha256(raw).hexdigest() == entry["sha256"], "order digest mismatch")
    require(entry["statuses"] == {"complete": entry["hosts"]} and entry["min_vertices"] == [1],
            "order is not marked fully computed")
    by_code = {}
    canon = set()
    links = {}
    total_witnesses = total_generators = 0
    for line in raw.splitlines():
        r = json.loads(line)
        code = r["host_graph6"]
        require(r["schema"] == "eppa-catalogue-v1" and r["order"] == n
                and r["status"] == "complete" and r["minimum_vertices"] == 1,
                f"{code}: invalid completion metadata")
        rows, edges = graph6(code)
        require(len(rows) == n and edges == r["edges"], f"{code}: host graph6 metadata")
        require(code not in by_code, f"{code}: duplicate host code")
        require(len(set(x.bit_count() for x in rows)) == 1, f"{code}: irregular host")
        require(r["connected"] == is_connected(rows), f"{code}: connectivity mismatch")
        canonical = r["canonical_graph6"]
        cr, ce = graph6(canonical)
        require(len(cr) == n and ce == edges and canonical not in canon,
                f"{code}: invalid or duplicate canonical identifier")
        canon.add(canonical)
        complement = r["complement_graph6"]
        cp, cpe = graph6(complement)
        require(len(cp) == n and cpe + edges == n * (n - 1) // 2,
                f"{code}: complement order/edge count")
        # Complement records may use different vertex labellings.
        # The exact complement transport was checked by the producer;
        # this independent audit checks reciprocal catalogue identities.
        links[code] = (complement, r["computed_from"])
        by_code[code] = edges
        gens = r["generators"]
        require(isinstance(gens, list), f"{code}: generators")
        for p in gens:
            require(sorted(p) == list(range(n)), f"{code}: nonpermutation generator")
            for i, neighbors in enumerate(rows):
                image = sum(1 << p[j] for j in vertices(neighbors))
                require(image == rows[p[i]], f"{code}: generator fails adjacency")
        reached = {0}
        queue = [0]
        for x in queue:
            for p in gens:
                y = p[x]
                if y not in reached:
                    reached.add(y)
                    queue.append(y)
        require(len(reached) == n, f"{code}: generated group not transitive")
        total_generators += len(gens)
        ws = r["witnesses"]
        require(isinstance(ws, list) and bool(ws), f"{code}: empty witness list")
        seen = set()
        for w in ws:
            s = w["selected_vertices"]
            require(isinstance(s, list) and bool(s) and s == sorted(set(s))
                    and all(type(i) is int and 0 <= i < n for i in s),
                    f"{code}: invalid selected subset")
            mask = sum(1 << i for i in s)
            require(mask not in seen, f"{code}: duplicate selected subset")
            seen.add(mask)
            wr, _ = graph6(w["subgraph_graph6"])
            require(len(wr) == len(s), f"{code}: selected graph order")
            for i, v in enumerate(s):
                expected = sum(1 << j for j, u in enumerate(s) if rows[v] & (1 << u))
                require(wr[i] == expected, f"{code}: selected graph not literal induced embedding")
        total_witnesses += len(ws)
    require(len(by_code) == entry["hosts"], "host count mismatch")
    for code, (cp, source) in links.items():
        require(cp in links and links[cp][0] == code, f"{code}: missing reciprocal complement")
        require(source in by_code, f"{code}: missing computed_from graph")
    return {"order": n, "hosts": len(by_code), "witnesses": total_witnesses,
            "generators": total_generators}


def audit(path):
    with zipfile.ZipFile(path) as z:
        require(z.testzip() is None, "ZIP CRC failure")
        index = json.loads(z.read("catalogue/index.json"))
        prov = json.loads(z.read("provenance/release.json"))
        original_raw = z.read("provenance/full-index.json")
        require(hashlib.sha256(original_raw).hexdigest() == prov["original_index_sha256"],
                "original index digest")
        original = json.loads(original_raw)
        orders = index["orders"]
        cutoff = index["complete_through"]
        require(index["schema"] == "eppa-catalogue-index-v1" and index["complete"]
                and index["missing_orders"] == [] and
                [e["order"] for e in orders] == list(range(1, cutoff + 1)), "bad prefix")
        require(orders == original["orders"][:cutoff], "prefix differs from original index")
        require(prov["complete_through"] == cutoff, "provenance cutoff")
        names = set(z.namelist())
        expected = {"README.txt", "catalogue/index.json", "provenance/full-index.json",
                    "provenance/release.json", "provenance/source-README.md"}
        expected.update("catalogue/" + e["file"] for e in orders)
        require(names == expected and len(z.namelist()) == len(names), "unexpected archive members")
        counts = []
        for e in orders:
            row = audit_order(z.read("catalogue/" + e["file"]), e)
            counts.append(row)
            print(json.dumps(row), flush=True)
        require(sum(x["hosts"] for x in counts) == prov["hosts"], "provenance host count")
    report = {"catalogue_commit": prov["catalogue_commit"], "cutoff": cutoff,
              "archive_bytes": path.stat().st_size, "archive_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
              "hosts": sum(x["hosts"] for x in counts),
              "witnesses": sum(x["witnesses"] for x in counts),
              "generators": sum(x["generators"] for x in counts), "orders": counts,
              "scope": "Byte integrity, record metadata, graph6, literal induced embeddings, generator preservation/transitivity and reciprocal catalogue complement identifiers. Not a new proof of EPPA, full-group completeness, maximality or census completeness."}
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("--report", type=Path, required=True)
    a = p.parse_args()
    result = audit(a.archive)
    a.report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("CATALOGUE RECORD INTEGRITY PASSED:", result["hosts"], "hosts", result["witnesses"], "selections")
