#!/usr/bin/env python3
"""Verify small_rank3_graphs.csv consistency and subconstituent isomorphism matches."""
from __future__ import annotations

import csv
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import generate_rank3_screening_table as G


def main():
    csv_path = ROOT / "data" / "rank3" / "small_rank3_graphs.csv"
    rows = list(csv.DictReader(csv_path.open(encoding="utf-8")))
    assert len(rows) == 274
    for r in rows:
        v, k, l, m = (int(r[x]) for x in ("v", "k", "lam", "mu"))
        assert k * (k - l - 1) == (v - k - 1) * m, (v, k, l, m)
        D = (l - m) ** 2 + 4 * (k - m)
        sd = math.isqrt(D)
        if sd * sd != D:
            assert v % 4 == 1 and k == (v - 1) // 2 and m == l + 1, (v, k, l, m, D)
        elif sd:
            num = (v - 1) * (m - l) - 2 * k
            assert num % sd == 0 and (v - 1 + num // sd) % 2 == 0, (v, k, l, m)

    idx = {(int(r["v"]), int(r["k"]), int(r["lam"]), int(r["mu"])): r for r in rows}
    assert idx[(10, 3, 0, 1)]["graph"] == "T(5)" and idx[(10, 3, 0, 1)]["complemented"] == "1"
    assert idx[(15, 6, 1, 3)]["graph"] == "T(6)" and idx[(15, 6, 1, 3)]["complemented"] == "1"
    assert idx[(27, 10, 1, 5)]["graph"] == "Schlaefli" and idx[(27, 10, 1, 5)]["complemented"] == "1"
    assert idx[(35, 16, 6, 8)]["folded"] == "1"
    assert idx[(64, 27, 10, 12)]["graph"] == "VO_6^-(2)" and idx[(64, 27, 10, 12)]["complemented"] == "1"

    parameter, hosts = G.make_parameter_rows(csv_path)
    verified = G.make_verification_rows(parameter, hosts)
    assert len(parameter) == 30
    assert all(r["constructed_hosts"] for r in parameter)
    matches = {(r["candidate"], r["position"], r["host"]) for r in verified if r["isomorphic_to_candidate"]}
    expected = {
        ("R3", "first", "complement R4"),
        ("R3", "second", "R4"),
        ("R3E2", "second", "folded J(8,4)"),
        ("Wagner", "first", "P17"),
        ("R4", "first", "folded J(8,4)"),
        ("R4", "second", "R5"),
        ("Clebsch", "second", "complement Schlaefli"),
        ("J63", "second", "NO6minus"),
        ("Schlaefli", "second", "complement VO6minus degree27"),
    }
    assert matches == expected, matches ^ expected
    assert len(verified) == 30

    reject = {(r["candidate"], r["position"], r["host"]) for r in verified if not r["isomorphic_to_candidate"]}
    assert ("Wagner", "first", "R5") in reject
    assert ("J63", "first", "R11") in reject
    assert ("TaylorC5", "second", "complement T7") in reject
    assert ("C5squareK2", "first", "complement T7") in reject
    print("All rank-3 CSV/generator tests passed.")


if __name__ == "__main__":
    main()

