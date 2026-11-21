#!/usr/bin/env python3
"""Compute automorphism-group cycle generators via python-igraph (Bliss)."""
import sys
import igraph as ig


def perm_to_cycles(perm):
    """Convert an array permutation to cycle notation string."""
    visited = set()
    cycles = []
    for i in range(len(perm)):
        if i not in visited:
            cycle = []
            curr = i
            while curr not in visited:
                visited.add(curr)
                cycle.append(curr)
                curr = perm[curr]
            if len(cycle) > 1:
                cycles.append("(" + ",".join(map(str, cycle)) + ")")
    return "".join(cycles)


def generate_generators(parsed_txt_file, output_file):
    with open(parsed_txt_file, "r", encoding="utf-8") as f:
        lines = [l.strip() for l in f if l.strip()]

    if not lines:
        raise ValueError(f"Empty input file: {parsed_txt_file}")

    is_new_format = "[" in lines[0]

    edges = []
    seen = set()
    if is_new_format:
        for i, line in enumerate(lines):
            parts = line.split("[", 1)[1].split("]", 1)[0].split()
            for p in parts:
                j = int(p)
                if i == j:
                    continue
                e = (i, j) if i < j else (j, i)
                if e not in seen:
                    seen.add(e)
                    edges.append(e)
        n_verts = len(lines)
    else:
        parts = lines[0].split()
        n_verts = int(parts[0])
        for line in lines[1:]:
            u, v = map(int, line.split())
            if u == v:
                continue
            e = (u, v) if u < v else (v, u)
            if e not in seen:
                seen.add(e)
                edges.append(e)

    g = ig.Graph(n=n_verts, edges=edges, directed=False)
    gens = g.automorphism_group()

    formatted_gens = "[" + ", ".join(perm_to_cycles(p) for p in gens) + "]"
    with open(output_file, "w", encoding="utf-8") as f:
        f.write(formatted_gens)

    print(f"Saved {len(gens)} generators to {output_file}")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        print("Usage: python3 get_gens.py <graph_file> <output_gens.txt>")
        sys.exit(1)
    generate_generators(sys.argv[1], sys.argv[2])

