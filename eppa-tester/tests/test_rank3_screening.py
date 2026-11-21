#!/usr/bin/env python3
"""Verify the Lemma 7.1 parameter-screening table generator against the rank-3 CSV."""
from __future__ import annotations

import csv
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import generate_rank3_screening_table as G


def main():
    csv_path = ROOT / "data" / "rank3" / "small_rank3_graphs.csv"
    rows = list(csv.DictReader(csv_path.open(encoding="utf-8")))
    parameter, hosts = G.make_parameter_rows(csv_path)

    def comp(p):
        v, k, l, m = p
        return (v, v - 1 - k, v - 2 - 2 * k + m, v - 2 * k + l)

    source = set()
    for r in rows:
        p = tuple(int(r[x]) for x in ("v", "k", "lam", "mu"))
        source.update((p, comp(p)))

    actual = {(r["candidate"], r["position"], r["actual_params"]) for r in parameter}
    expected = set()
    for c in G.candidate_registry():
        degs = set(dict(c.graph.degree()).values())
        assert len(degs) == 1
        n = len(c.graph)
        d = next(iter(degs))
        for p in source:
            v, k, l, m = p
            if k == n and l == d:
                expected.add((c.key, "first", p))
            if v - k - 1 == n and k - m == d:
                expected.add((c.key, "second", p))

    assert actual == expected, f"missing={expected - actual}; extra={actual - expected}"
    assert G.SPECIAL_PARAMETER_SETS == {(35, 16, 6, 8), (36, 15, 6, 6), (64, 36, 20, 20)}
    tex = G.latex_screening(parameter, hosts)
    for name in [r"$C_5$", r"$R_3$", r"$2C_5$", r"$2R_3$", r"folded $J(8,4)$", r"$R_{11}$", r"$\NO^-_6(2)$", r"$\VO^-_6(2)$"]:
        assert name in tex, name
    assert tex.count(r"\mathbf{35}") == 2
    assert tex.count(r"\mathbf{36}") == 2
    assert tex.count(r"\mathbf{64}") == 1
    print("Rank-3 parameter-screening table matches a direct two-orientation scan of the source table.")


if __name__ == "__main__":
    main()
