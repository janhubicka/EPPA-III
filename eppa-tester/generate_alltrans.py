#!/usr/bin/env python3
"""
Read all vertex-transitive graphs on N vertices from either:
  - bundled/merged graph6 files (data/alltrans/alltransN.g6 or .g6.gz),
  - extracted Holt-Royle degree-split directories (alltransN/alltransN_k=XX[.gz]), or
  - nauty (`geng -q N | pickg -t`) for N <= 9 when --nauty is used or files are absent,
and write them in EPPA coordinate format as gN-XXX.txt (and dN-XXX.txt for
disconnected G or complement(G)).

Usage:
    python3 generate_alltrans.py 10
    python3 generate_alltrans.py 12 --out-dir /tmp/vt12
    python3 generate_alltrans.py 24 --alltrans-dir ./alltrans24
"""
from __future__ import annotations

import argparse
import glob
import gzip
import math
import os
import subprocess
import sys
from pathlib import Path

import networkx as nx


def graph6_to_adj(g6: str) -> list[set[int]]:
    data = g6.strip()
    if data.startswith(">>graph6<<"):
        data = data[10:]
    if not data or data[0] == ":":
        raise ValueError(f"Unsupported graph6/sparse6 string: {g6!r}")

    def decode_n(s: str, pos: int) -> tuple[int, int]:
        b = ord(s[pos]) - 63
        if b != 63:
            return b, pos + 1
        b = ((ord(s[pos + 1]) - 63) << 12) | ((ord(s[pos + 2]) - 63) << 6) | (ord(s[pos + 3]) - 63)
        return b, pos + 4

    n, pos = decode_n(data, 0)
    bits: list[int] = []
    for ch in data[pos:]:
        b = ord(ch) - 63
        for i in range(5, -1, -1):
            bits.append((b >> i) & 1)
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return adj


def is_connected(adj: list[set[int]]) -> bool:
    n = len(adj)
    if n <= 1:
        return True
    visited = {0}
    queue = [0]
    while queue:
        u = queue.pop()
        for v in adj[u]:
            if v not in visited:
                visited.add(v)
                queue.append(v)
    return len(visited) == n


def complement_adj(adj: list[set[int]]) -> list[set[int]]:
    n = len(adj)
    return [set(range(n)) - {i} - adj[i] for i in range(n)]


def adj_to_nx(adj: list[set[int]]) -> nx.Graph:
    G = nx.Graph()
    G.add_nodes_from(range(len(adj)))
    for i, nbrs in enumerate(adj):
        for j in nbrs:
            if j > i:
                G.add_edge(i, j)
    return G


def edge_count(adj: list[set[int]]) -> int:
    return sum(len(s) for s in adj) // 2


def coords(i: int, n: int, cx: float = 100.0, cy: float = 100.0, r: float = 50.0) -> tuple[float, float]:
    angle = math.radians(-90 + i * (360.0 / n))
    return cx + r * math.cos(angle), cy + r * math.sin(angle)


def write_eppa(filename: str | Path, adj: list[set[int]]) -> None:
    n = len(adj)
    with open(filename, "w", encoding="utf-8") as f:
        for i in range(n):
            x, y = coords(i, n)
            nbrs = sorted(adj[i])
            f.write(f"{x:.3f} {y:.3f} 1.0 [{' '.join(map(str, nbrs))}]\n")


def open_maybe_gz(path: str | Path):
    if str(path).endswith(".gz"):
        return gzip.open(path, "rt", encoding="utf-8")
    return open(path, "r", encoding="utf-8")


def load_alltrans_g6(
    n: int,
    base: Path,
    g6_file: Path | None = None,
    alltrans_dir: Path | None = None,
    use_nauty: bool = False,
) -> list[str]:
    g6_all: list[str] = []

    if g6_file is not None:
        if not g6_file.is_file():
            raise FileNotFoundError(f"graph6 file not found: {g6_file}")
        with open_maybe_gz(g6_file) as fh:
            g6_all = [line.strip() for line in fh if line.strip()]
    elif alltrans_dir is not None:
        if not alltrans_dir.is_dir():
            raise FileNotFoundError(f"alltrans directory not found: {alltrans_dir}")
        pattern = str(alltrans_dir / f"alltrans{n}_k=*")
        for kfile in sorted(glob.glob(pattern) + glob.glob(pattern + ".gz")):
            if kfile.endswith(".gz") and kfile[:-3] in glob.glob(pattern):
                continue
            with open_maybe_gz(kfile) as fh:
                for line in fh:
                    s = line.strip()
                    if s:
                        g6_all.append(s)
    elif not use_nauty:
        bundled = base / "data" / "alltrans" / f"alltrans{n}.g6"
        bundled_gz = base / "data" / "alltrans" / f"alltrans{n}.g6.gz"
        dir_n = base / f"alltrans{n}"
        dir_plain = base / "alltrans" if n == 10 else None

        if dir_n.is_dir():
            return load_alltrans_g6(n, base, alltrans_dir=dir_n)
        if dir_plain is not None and dir_plain.is_dir():
            return load_alltrans_g6(n, base, alltrans_dir=dir_plain)
        if bundled.is_file():
            return load_alltrans_g6(n, base, g6_file=bundled)
        if bundled_gz.is_file():
            return load_alltrans_g6(n, base, g6_file=bundled_gz)

    if not g6_all and (use_nauty or n <= 9):
        import shutil
        if not 1 <= n <= 9:
            raise ValueError("on-the-fly nauty generation is limited to orders 1..9")
        geng = shutil.which("geng") or shutil.which("nauty-geng")
        pickg = shutil.which("pickg") or shutil.which("nauty-pickg")
        if not geng or not pickg:
            raise FileNotFoundError("install nauty (geng/pickg or nauty-geng/nauty-pickg)")
        generated = subprocess.run([geng,"-q",str(n)],capture_output=True,check=True).stdout
        selected = subprocess.run([pickg,"-q","-t"],input=generated,capture_output=True,check=True).stdout
        g6_all = [line.strip() for line in selected.decode("ascii").splitlines() if line.strip()]

    if not g6_all:
        raise FileNotFoundError(
            f"No alltrans data found for n={n}. Checked {base}/alltrans{n}/ and {base}/data/alltrans/alltrans{n}.g6"
        )

    seen: set[str] = set()
    deduped: list[str] = []
    for g6 in g6_all:
        if g6 not in seen:
            seen.add(g6)
            deduped.append(g6)
    return deduped


def filter_and_deduplicate(
    n: int,
    g6_all: list[str],
    dedup_complements: bool = True,
    split_disconnected: bool = True,
) -> tuple[list[tuple[str, list[set[int]], int]], list[tuple[str, list[set[int]], int]], int]:
    filtered: list[tuple[str, list[set[int]], int]] = []
    disconnected: list[tuple[str, list[set[int]], int]] = []

    for g6 in g6_all:
        adj = graph6_to_adj(g6)
        assert len(adj) == n
        cadj = complement_adj(adj)
        if split_disconnected and (not is_connected(adj) or not is_connected(cadj)):
            disconnected.append((g6, adj, edge_count(adj)))
            continue
        filtered.append((g6, adj, edge_count(adj)))

    if not dedup_complements:
        return filtered, disconnected, 0

    max_e = n * (n - 1) // 2
    half_e = max_e / 2.0
    final: list[tuple[str, list[set[int]], int]] = []
    sparse = [(i, g6, adj, e) for i, (g6, adj, e) in enumerate(filtered) if e < half_e]
    at_mid = [(i, g6, adj, e) for i, (g6, adj, e) in enumerate(filtered) if e == half_e]
    dense = [(i, g6, adj, e) for i, (g6, adj, e) in enumerate(filtered) if e > half_e]

    for _, g6, adj, e in sparse:
        final.append((g6, adj, e))

    skip_dense = len(dense)
    skip_iso = 0
    consumed_mid: set[int] = set()
    for idx_i, (i, g6_i, adj_i, e_i) in enumerate(at_mid):
        if i in consumed_mid:
            continue
        comp_deg = n - 1 - len(adj_i[0])
        Gi_comp_nx = adj_to_nx(complement_adj(adj_i))
        partner = None
        for idx_j in range(idx_i + 1, len(at_mid)):
            j, _, adj_j, _ = at_mid[idx_j]
            if j in consumed_mid or len(adj_j[0]) != comp_deg:
                continue
            if nx.is_isomorphic(Gi_comp_nx, adj_to_nx(adj_j)):
                partner = idx_j
                break
        final.append((g6_i, adj_i, e_i))
        consumed_mid.add(i)
        if partner is not None:
            j = at_mid[partner][0]
            consumed_mid.add(j)
            skip_iso += 1

    return final, disconnected, skip_dense + skip_iso


def main() -> int:
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=10, help="Number of vertices N (default: 10)")
    parser.add_argument("--out-dir", type=Path, default=base, help="Output directory for gN-XXX.txt files")
    parser.add_argument("--g6-file", type=Path, default=None, help="Explicit .g6 or .g6.gz file")
    parser.add_argument("--alltrans-dir", type=Path, default=None, help="Explicit alltransN/ directory")
    parser.add_argument("--nauty", action="store_true", help="Generate via geng | pickg (N <= 9)")
    parser.add_argument("--no-dedup-complements", action="store_true", help="Keep both G and complement(G)")
    parser.add_argument("--keep-disconnected", action="store_true", help="Include disconnected G / complement(G) in gN-*")
    args = parser.parse_args()

    n = args.n
    args.out_dir.mkdir(parents=True, exist_ok=True)
    g6_all = load_alltrans_g6(n, base, g6_file=args.g6_file, alltrans_dir=args.alltrans_dir, use_nauty=args.nauty)
    print(f"Found {len(g6_all)} unique vertex-transitive graphs for n={n}.")

    final, disconnected, skip_comp = filter_and_deduplicate(
        n,
        g6_all,
        dedup_complements=not args.no_dedup_complements,
        split_disconnected=not args.keep_disconnected,
    )

    for old in glob.glob(str(args.out_dir / f"g{n}-???.txt")):
        os.remove(old)
    for old in glob.glob(str(args.out_dir / f"d{n}-???.txt")):
        os.remove(old)

    for out_idx, (g6, adj, edges) in enumerate(final):
        deg = len(adj[0]) if adj else 0
        filename = args.out_dir / f"g{n}-{out_idx:03d}.txt"
        write_eppa(filename, adj)
        print(f"g{n}-{out_idx:03d}.txt  graph6={g6!r}  {deg}-regular, {edges} edges")

    for out_idx, (g6, adj, edges) in enumerate(disconnected):
        deg = len(adj[0]) if adj else 0
        filename = args.out_dir / f"d{n}-{out_idx:03d}.txt"
        write_eppa(filename, adj)
        print(f"d{n}-{out_idx:03d}.txt  graph6={g6!r}  {deg}-regular, {edges} edges")

    print(
        f"\nDone — {len(final)} connected files, {len(disconnected)} disconnected files written "
        f"({skip_comp} complement duplicates skipped)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

