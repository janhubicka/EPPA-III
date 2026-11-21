#!/usr/bin/env python3
"""Generate the exhaustive rank-3 parameter screen used in Lemma 7.1.

The main table records necessary parameter compatibility only: for every graph
listed in the lemma and for each subconstituent role, it lists every graph in
the small rank-3 reference table whose parameters satisfy the subconstituent
equations. Bold entries are the candidates not already disposed of by the
general cases of the classification theorem.

The script can additionally construct the finite named hosts and compare their
actual subconstituents with the proposed graph. That is a separate audit and
is not used to define the printed parameter-screening table.
"""
from __future__ import annotations

import argparse
import csv
import importlib.util
import itertools
import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

import networkx as nx

HERE = Path(__file__).resolve().parent
CSV_DEFAULT = HERE / "data" / "rank3" / "small_rank3_graphs.csv"
CLASSIFIER_DEFAULT = HERE / "classify_eppa_witness.py"


def load_classifier(path: Path):
    spec = importlib.util.spec_from_file_location("eppa_classifier", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load classifier from {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C = load_classifier(CLASSIFIER_DEFAULT)


def canonical_params(p: tuple[int, int, int, int]) -> tuple[tuple[int, int, int, int], bool]:
    v, k, lam, mu = p
    if k > (v - 1) / 2:
        return (v, v - 1 - k, v - 2 - 2 * k + mu, v - 2 * k + lam), True
    return p, False


def complement_params(p: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    v, k, lam, mu = p
    return (v, v - 1 - k, v - 2 - 2 * k + mu, v - 2 * k + lam)


def feasible_srg_params(k: int, lam: int) -> list[tuple[int, int, int, int]]:
    out = []
    if k % 2 == 0:
        mu = k // 2
        if lam == mu - 1:
            out.append((4 * mu + 1, k, lam, mu))
    for mu in range(1, k + 1):
        num = k * (k - 1 - lam)
        if num % mu:
            continue
        v = num // mu + k + 1
        delta = (lam - mu) ** 2 + 4 * (k - mu)
        sd = math.isqrt(delta)
        if sd == 0 or sd * sd != delta:
            continue
        numerator = (v - 1) * (mu - lam) - 2 * k
        if numerator % sd:
            continue
        term = numerator // sd
        if (v - 1 + term) % 2:
            continue
        f = (v - 1 + term) // 2
        g = (v - 1 - term) // 2
        if f >= 0 and g >= 0 and (v, k, lam, mu) not in out:
            out.append((v, k, lam, mu))
    return out


def derived_candidates(S: nx.Graph, position: str) -> list[tuple[int, int, int, int]]:
    S = C.normalise(S)
    degs = set(dict(S.degree()).values())
    if len(degs) != 1:
        return []
    n = len(S)
    d = next(iter(degs))
    if position == "first":
        return feasible_srg_params(n, d)
    if position != "second":
        raise ValueError(position)
    dc = n - 1 - d
    out = []
    for vc, kc, lc, mc in feasible_srg_params(n, dc):
        out.append((vc, vc - 1 - kc, vc - 2 - 2 * kc + mc, vc - 2 * kc + lc))
    return out


def load_rank3_index(path: Path):
    index = {}
    with path.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            p = tuple(int(row[x]) for x in ("v", "k", "lam", "mu"))
            if row.get("graph", "").strip():
                index.setdefault(p, []).append(row)
    return index


def source_label(row: dict[str, str]) -> str:
    name = row["graph"]
    v = int(row["v"])
    if name == "Paley":
        return f"P({v})"
    if name.startswith("R_"):
        return name
    if name.startswith("T("):
        return f"complement {name}" if row.get("complemented") == "1" else name
    if name == "Schlaefli":
        return "complement Schlaefli" if row.get("complemented") == "1" else "Schlaefli"
    if name.startswith("VO_"):
        return f"complement {name}" if row.get("complemented") == "1" else name
    if row.get("folded") == "1":
        return f"folded {name}"
    return name


@dataclass(frozen=True)
class Candidate:
    key: str
    latex: str
    graph: nx.Graph


@dataclass(frozen=True)
class Host:
    name: str
    latex: str
    graph_factory: Callable[[], nx.Graph]


def candidate_registry() -> list[Candidate]:
    C5 = nx.cycle_graph(5)
    R3 = C.rook(3)
    return [
        Candidate("C5", r"$C_5$", C5),
        Candidate("R3", r"$R_3$", R3),
        Candidate("2C5", r"$2C_5$", nx.disjoint_union(C5, C5)),
        Candidate("2R3", r"$2R_3$", nx.disjoint_union(R3, R3)),
        Candidate("TaylorC5", r"Taylor double of $C_5$", C.taylor_double(C5)),
        Candidate("C5E2", r"$C_5[E_2]$", C.normalise(nx.lexicographic_product(C5, nx.empty_graph(2)))),
        Candidate("TaylorR3", r"Taylor double of $R_3$", C.taylor_double(R3)),
        Candidate("R3E2", r"$R_3[E_2]$", C.normalise(nx.lexicographic_product(R3, nx.empty_graph(2)))),
        Candidate("Wagner", r"Wagner graph", C.wagner_graph()),
        Candidate("C5squareK2", r"$C_5\mathbin{\square}K_2$", C.normalise(nx.cartesian_product(C5, nx.complete_graph(2)))),
        Candidate("R3squareK2", r"$R_3\mathbin{\square}K_2$", C.normalise(nx.cartesian_product(R3, nx.complete_graph(2)))),
        Candidate("R3mixed", r"$R_3\mathbin{\dot\cup}\overline{R_3}$ + matching", C.r3_union_complement_matching()),
        Candidate("Icosahedron", r"icosahedron", nx.icosahedral_graph()),
        Candidate("R4", r"$R_4$", C.rook(4)),
        Candidate("Clebsch", r"Clebsch graph", C.clebsch_graph()),
        Candidate("J63", r"Johnson $J(6,3)$", C.johnson(6, 3)),
        Candidate("Schlaefli", r'Schl\"afli graph', C.schlaefli_graph()),
    ]


class GF:
    def __init__(self, q: int):
        self.q = q
        if q in (17, 37, 41):
            self.p = q
            self.m = 1
            self.c = None
        elif q == 25:
            self.p = 5
            self.m = 2
            self.c = 3
        else:
            raise ValueError(q)

    def elems(self):
        return list(range(self.q)) if self.m == 1 else [(a, b) for a in range(self.p) for b in range(self.p)]

    def add(self, a, b):
        return (a + b) % self.p if self.m == 1 else ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)

    def neg(self, a):
        return (-a) % self.p if self.m == 1 else ((-a[0]) % self.p, (-a[1]) % self.p)

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        return (
            a * b % self.p
            if self.m == 1
            else ((a[0] * b[0] + self.c * a[1] * b[1]) % self.p, (a[0] * b[1] + a[1] * b[0]) % self.p)
        )


def paley(q: int) -> nx.Graph:
    F = GF(q)
    E = F.elems()
    zero = 0 if F.m == 1 else (0, 0)
    squares = {F.mul(x, x) for x in E if x != zero}
    G = nx.Graph()
    G.add_nodes_from(E)
    for a, b in itertools.combinations(E, 2):
        if F.sub(a, b) in squares:
            G.add_edge(a, b)
    return C.normalise(G)


def folded_johnson_8_4() -> nx.Graph:
    def canonical(A):
        A = tuple(sorted(A))
        B = tuple(sorted(set(range(8)) - set(A)))
        return min(A, B)

    V = sorted({canonical(A) for A in itertools.combinations(range(8), 4)})
    G = nx.Graph()
    G.add_nodes_from(V)
    for A, B in itertools.combinations(V, 2):
        if len(set(A) & set(B)) in (1, 3):
            G.add_edge(A, B)
    return C.normalise(G)


def qform_minus_6(x: int) -> int:
    b = [(x >> i) & 1 for i in range(6)]
    return (b[0] & b[1]) ^ (b[2] & b[3]) ^ b[4] ^ b[5] ^ (b[4] & b[5])


def polar_minus_6(x: int, y: int) -> int:
    return qform_minus_6(x) ^ qform_minus_6(y) ^ qform_minus_6(x ^ y)


def no6minus() -> nx.Graph:
    V = [x for x in range(1, 64) if qform_minus_6(x) == 1]
    G = nx.Graph()
    G.add_nodes_from(V)
    for x, y in itertools.combinations(V, 2):
        if polar_minus_6(x, y) == 0:
            G.add_edge(x, y)
    return C.normalise(G)


def vo6minus_degree27() -> nx.Graph:
    G = nx.Graph()
    G.add_nodes_from(range(64))
    for x, y in itertools.combinations(range(64), 2):
        if qform_minus_6(x ^ y) == 0:
            G.add_edge(x, y)
    return C.normalise(G)


def host_registry() -> list[Host]:
    return [
        Host("R4", r"$R_4$", lambda: C.rook(4)),
        Host("complement R4", r"$\overline{R_4}$", lambda: nx.complement(C.rook(4))),
        Host("R5", r"$R_5$", lambda: C.rook(5)),
        Host("R6", r"$R_6$", lambda: C.rook(6)),
        Host("R7", r"$R_7$", lambda: C.rook(7)),
        Host("R10", r"$R_{10}$", lambda: C.rook(10)),
        Host("R11", r"$R_{11}$", lambda: C.rook(11)),
        Host("complement T6", r"$\overline{T(6)}$", lambda: nx.complement(C.triangular(6))),
        Host("complement T7", r"$\overline{T(7)}$", lambda: nx.complement(C.triangular(7))),
        Host("complement T8", r"$\overline{T(8)}$", lambda: nx.complement(C.triangular(8))),
        Host("complement T11", r"$\overline{T(11)}$", lambda: nx.complement(C.triangular(11))),
        Host("complement T12", r"$\overline{T(12)}$", lambda: nx.complement(C.triangular(12))),
        Host("P17", r"$P(17)$", lambda: paley(17)),
        Host("P25", r"$P(25)$", lambda: paley(25)),
        Host("P37", r"$P(37)$", lambda: paley(37)),
        Host("P41", r"$P(41)$", lambda: paley(41)),
        Host("folded J(8,4)", r"folded $J(8,4)$", folded_johnson_8_4),
        Host("Clebsch", r"Clebsch", C.clebsch_graph),
        Host("complement Clebsch", r"$\overline{\text{Clebsch}}$", lambda: nx.complement(C.clebsch_graph())),
        Host("complement Schlaefli", r'$\overline{\text{Schl\"afli}}$', lambda: nx.complement(C.schlaefli_graph())),
        Host("NO6minus", r"$\NO^-_6(2)$", no6minus),
        Host("VO6minus degree27", r"$\overline{\VO^-_6(2)}$", vo6minus_degree27),
        Host("complement VO6minus degree27", r"$\VO^-_6(2)$", lambda: nx.complement(vo6minus_degree27())),
    ]


def srg_params(G: nx.Graph) -> tuple[int, int, int, int] | None:
    return C.is_srg(G)


def subconstituent(H: nx.Graph, position: str) -> nx.Graph:
    H = C.normalise(H)
    v = 0
    N = set(H[v])
    vertices = N if position == "first" else set(H) - N - {v}
    return C.normalise(H.subgraph(vertices).copy())


def make_parameter_rows(csv_path: Path):
    index = load_rank3_index(csv_path)
    hosts = []
    for h in host_registry():
        G = C.normalise(h.graph_factory())
        p = srg_params(G)
        if p is None:
            raise RuntimeError(f"{h.name} did not construct an SRG")
        hosts.append((h, G, p))
    rows = []
    for cand in candidate_registry():
        for position in ("first", "second"):
            for actual in derived_candidates(cand.graph, position):
                canon, was_complemented = canonical_params(actual)
                source_rows = index.get(actual, [])
                source_was_complemented = False
                source_params = actual
                if not source_rows:
                    source_params = complement_params(actual)
                    source_rows = index.get(source_params, [])
                    source_was_complemented = bool(source_rows)
                if not source_rows:
                    continue
                source_labels = list(dict.fromkeys(source_label(r) for r in source_rows))
                if source_was_complemented:
                    source_labels = [f"complement of {name}" for name in source_labels]
                source = "; ".join(source_labels)
                exact_hosts = [h for h, G, p in hosts if p == actual]
                rows.append({
                    "candidate": cand.key,
                    "candidate_latex": cand.latex,
                    "candidate_order": len(cand.graph),
                    "candidate_degree": next(iter(set(dict(cand.graph.degree()).values()))),
                    "position": position,
                    "actual_params": actual,
                    "canonical_params": canon,
                    "canonicalised_by_complement": was_complemented,
                    "source_lookup_params": source_params,
                    "source_was_complemented": source_was_complemented,
                    "source_rank3_name": source,
                    "constructed_hosts": "; ".join(h.name for h in exact_hosts),
                })
    return rows, hosts


def make_verification_rows(parameter_rows, hosts):
    cmap = {c.key: c for c in candidate_registry()}
    hmap = {h.name: (h, G, p) for h, G, p in hosts}
    out = []
    for row in parameter_rows:
        for hname in filter(None, row["constructed_hosts"].split("; ")):
            h, H, p = hmap[hname]
            S = subconstituent(H, row["position"])
            cand = cmap[row["candidate"]]
            match = C.check_iso(S, cand.graph)
            out.append({
                **row,
                "host": hname,
                "host_latex": h.latex,
                "host_params": p,
                "actual_subconstituent_order": len(S),
                "actual_subconstituent_edges": S.number_of_edges(),
                "actual_subconstituent_graph6": C.graph6(S),
                "candidate_theorem_cases": " | ".join(C.classify_outer_graph(cand.graph)),
                "isomorphic_to_candidate": match,
            })
    return out


def tuple_tex(p):
    return "$(" + ",".join(map(str, p)) + ")$"


def latex_verified(rows) -> str:
    matches = [r for r in rows if r["isomorphic_to_candidate"]]
    lines = [
        r"\begin{table}[htbp]",
        r"\centering",
        r"\small",
        r"\begin{tabular}{|p{3.2cm}|c|p{3.2cm}|c|p{3.4cm}|}",
        r"\hline",
        r"candidate subconstituent $S$ & role & verified rank--3 host $H$ & parameters of $H$ & actual $H_\alpha$ \\",
        r"\hline",
    ]
    for r in matches:
        role = "first" if r["position"] == "first" else "second"
        lines.append(
            f"{r['candidate_latex']} & {role} & {r['host_latex']} & {tuple_tex(r['host_params'])} & $\\cong S$ \\\\"
        )
        lines.append(r"\hline")
    lines += [
        r"\end{tabular}",
        r"\caption{Verified rank--3 extensions of the finite candidate subconstituents. Every parameter-compatible rank--3 host from Table~11.8 of Brouwer--Van Maldeghem was constructed, and its indicated subconstituent was compared with $S$ by graph isomorphism.}",
        r"\label{tab:srg_extensions}",
        r"\end{table}",
    ]
    return "\n".join(lines)


def latex_parameter(rows) -> str:
    lines = [
        r"\begin{longtable}{|p{3cm}|c|c|c|p{3cm}|p{3cm}|}",
        r"\hline",
        r"$S$ & role & host parameters & canonical parameters & source-table name & constructed host \\",
        r"\hline",
    ]
    for r in rows:
        lines.append(
            f"{r['candidate_latex']} & {r['position']} & {tuple_tex(r['actual_params'])} & {tuple_tex(r['canonical_params'])} & {r['source_rank3_name']} & {r['constructed_hosts'] or '--'} \\\\"
        )
    lines += [r"\hline", r"\end{longtable}"]
    return "\n".join(lines)


SPECIAL_PARAMETER_SETS = {
    (35, 16, 6, 8),
    (36, 15, 6, 6),
    (64, 36, 20, 20),
}


def _param_fields(p: tuple[int, int, int, int], bold: bool) -> list[str]:
    if bold:
        return [f"$\\mathbf{{{x}}}$" for x in p]
    return [f"${x}$" for x in p]


def latex_screening(parameter_rows, hosts) -> str:
    candidate_order = candidate_registry()
    hlatex = {h.name: h.latex for h, _G, _p in hosts}

    groups: list[dict] = []
    by_key: dict[tuple[int, int], dict] = {}
    for cand in candidate_order:
        degs = set(dict(cand.graph.degree()).values())
        if len(degs) != 1:
            raise RuntimeError(f"{cand.key} is not regular")
        key = (len(cand.graph), next(iter(degs)))
        if key not in by_key:
            group = {"key": key, "names": [], "candidate_keys": []}
            by_key[key] = group
            groups.append(group)
        by_key[key]["names"].append(cand.latex)
        by_key[key]["candidate_keys"].append(cand.key)

    rows_by_group: dict[tuple[int, int], dict[str, list[dict]]] = {
        g["key"]: {"first": [], "second": []} for g in groups
    }
    seen: dict[tuple[int, int, str], set[tuple]] = {}
    for row in parameter_rows:
        key = (row["candidate_order"], row["candidate_degree"])
        role = row["position"]
        skey = (key[0], key[1], role)
        seen.setdefault(skey, set())
        host_names = tuple(filter(None, row["constructed_hosts"].split("; ")))
        signature = (row["actual_params"], host_names, row["source_rank3_name"])
        if signature in seen[skey]:
            continue
        seen[skey].add(signature)
        rows_by_group[key][role].append(row)

    def entry_cells(row: dict | None) -> list[str]:
        if row is None:
            return ["", "", "", "", "--"]
        p = row["actual_params"]
        bold = p in SPECIAL_PARAMETER_SETS
        host_names = list(filter(None, row["constructed_hosts"].split("; ")))
        if host_names:
            name = ", ".join(hlatex[n] for n in host_names)
        else:
            name = row["source_rank3_name"] or "--"
        return _param_fields(p, bold) + [name]

    lines = [
        r"\begin{table}[htbp]",
        r"\centering",
        r"\small",
        r"\setlength{\tabcolsep}{3pt}",
        r"\begin{tabular}{|p{4.0cm}|c|c|c c c c|p{1.75cm}|c c c c|p{1.75cm}|}",
        r"\hline",
        r"candidate & $|V|$ & deg & \multicolumn{5}{c|}{as first subconstituent} & \multicolumn{5}{c|}{as second subconstituent} \\",
        r"\cline{4-13}",
        r"subconstituent(s) & & & $v$ & $k$ & $\lambda$ & $\mu$ & rank--3 graph & $v$ & $k$ & $\lambda$ & $\mu$ & rank--3 graph \\",
        r"\hline",
    ]
    for group in groups:
        key = group["key"]
        first = rows_by_group[key]["first"]
        second = rows_by_group[key]["second"]
        names = group["names"]
        count = max(1, len(first), len(second), len(names))
        for i in range(count):
            f = first[i] if i < len(first) else None
            q = second[i] if i < len(second) else None

            def cells_or_blank(row, role_rows):
                if row is not None:
                    return entry_cells(row)
                if i == 0 and not role_rows:
                    return ["", "", "", "", "--"]
                return ["", "", "", "", ""]

            prefix = [
                names[i] if i < len(names) else "",
                str(key[0]) if i == 0 else "",
                str(key[1]) if i == 0 else "",
            ]
            lines.append(" & ".join(prefix + cells_or_blank(f, first) + cells_or_blank(q, second)) + r" \\")
        lines.append(r"\hline")
    lines += [
        r"\end{tabular}",
        r"\caption{Rank--3 graphs whose parameters are compatible with the indicated graph(s) as a first or second subconstituent. Bold parameter sets require separate treatment. Consecutive graph names with blank order and degree share the preceding order--degree pair and therefore the same parameter screen.}",
        r"\label{tab:srg_extensions}",
        r"\end{table}",
    ]
    return "\n".join(lines)


def serialise(row):
    return {k: (list(v) if isinstance(v, tuple) else v) for k, v in row.items()}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--csv-source", type=Path, default=CSV_DEFAULT)
    ap.add_argument(
        "--output",
        choices=("parameter-csv", "verification-csv", "json", "latex-parameter", "latex-verified", "latex-screening"),
        default="verification-csv",
    )
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    parameter, hosts = make_parameter_rows(args.csv_source)
    verified = make_verification_rows(parameter, hosts)
    if args.output == "latex-verified":
        text = latex_verified(verified)
    elif args.output == "latex-screening":
        text = latex_screening(parameter, hosts)
    elif args.output == "latex-parameter":
        text = latex_parameter(parameter)
    elif args.output == "json":
        text = json.dumps(
            {
                "parameter_rows": [serialise(r) for r in parameter],
                "verification_rows": [serialise(r) for r in verified],
            },
            indent=2,
        )
    else:
        rows = parameter if args.output == "parameter-csv" else verified
        import io
        buf = io.StringIO()
        w = csv.DictWriter(buf, fieldnames=list(rows[0]))
        w.writeheader()
        for row in rows:
            w.writerow(row)
        text = buf.getvalue()
    if args.out:
        args.out.write_text(text, encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

