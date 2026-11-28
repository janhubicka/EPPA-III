#!/usr/bin/env python3
"""Verify the structural cases of Theorem 1.2 in the EPPA-III manuscript.

Two levels are deliberately separated:

* classify_outer_graph(H): identifies theorem cases whose *outer graph* is H.
  This is what the rank-3 subconstituent-table audit needs.
* classify_pair(H, G): verifies the full theorem assertion for a particular
  induced subgraph G, including the |G| >= |H|/2 condition.

The theorem is stated up to complementation, so both functions also test the
complementary orientation and label it explicitly.

Supported inputs for CLI / load_graph:
  - Raw graph6 strings (e.g. 'IheA@GUAo')
  - .g6 / text files whose first line is a graph6 string
  - Solver metadata .txt files produced by eppa / eppa_transversal
    (containing GraphGraph6: and Graph6:)
  - Generated PDF reports (via pdftotext)
"""
from __future__ import annotations

import argparse
import itertools
import json
import re
import subprocess
from pathlib import Path
from typing import Iterable

import networkx as nx
from witness_io import read_witnesses

HERE = Path(__file__).resolve().parent
DEFAULT_TEMPLATES = HERE / "classification_templates.json"

DIAGONAL_CONNECTION_TYPES = ("0", "1", "M", "Mbar")
OFF_DIAGONAL_CONNECTION_TYPES = ("0", "1")


def normalise(G: nx.Graph) -> nx.Graph:
    if G.is_directed() or nx.number_of_selfloops(G):
        raise ValueError("Only finite simple undirected graphs are supported.")
    return nx.convert_node_labels_to_integers(nx.Graph(G))


_model_iso_backend = None  # Optional exact canonical-label backend for batch builds.

def check_iso(A: nx.Graph, B: nx.Graph) -> bool:
    if len(A) != len(B) or A.number_of_edges() != B.number_of_edges():
        return False
    if sorted(dict(A.degree()).values()) != sorted(dict(B.degree()).values()):
        return False
    if _model_iso_backend is not None and 0<len(A)<=62:
        return _model_iso_backend(A,B) is not None
    return nx.is_isomorphic(A, B)


def graph6(G: nx.Graph) -> str:
    return nx.to_graph6_bytes(normalise(G), header=False).decode("ascii").strip()


def union_of_equal_cliques(s: int, t: int) -> nx.Graph:
    return nx.disjoint_union_all([nx.complete_graph(t) for _ in range(s)])


def rook(n: int) -> nx.Graph:
    return normalise(nx.cartesian_product(nx.complete_graph(n), nx.complete_graph(n)))


def triangular(n: int) -> nx.Graph:
    return normalise(nx.line_graph(nx.complete_graph(n)))


def johnson(n: int, k: int) -> nx.Graph:
    vertices = list(itertools.combinations(range(n), k))
    G = nx.Graph()
    G.add_nodes_from(vertices)
    for a, b in itertools.combinations(vertices, 2):
        if len(set(a) & set(b)) == k - 1:
            G.add_edge(a, b)
    return normalise(G)


def taylor_double(G: nx.Graph) -> nx.Graph:
    G = normalise(G)
    H = nx.Graph()
    H.add_nodes_from((v, i) for v in G for i in range(2))
    for u, v in itertools.combinations(G, 2):
        if G.has_edge(u, v):
            H.add_edges_from([((u, 0), (v, 0)), ((u, 1), (v, 1))])
        else:
            H.add_edges_from([((u, 0), (v, 1)), ((u, 1), (v, 0))])
    return normalise(H)


def clique_extension(G: nx.Graph, r: int = 2) -> nx.Graph:
    return normalise(nx.lexicographic_product(normalise(G), nx.complete_graph(r)))


def wagner_graph() -> nx.Graph:
    G = nx.cycle_graph(8)
    G.add_edges_from((i, i + 4) for i in range(4))
    return G


def clebsch_graph() -> nx.Graph:
    # Even binary 5-vectors, adjacent at Hamming distance 4.
    V = [x for x in itertools.product([0, 1], repeat=5) if sum(x) % 2 == 0]
    G = nx.Graph()
    G.add_nodes_from(V)
    for a, b in itertools.combinations(V, 2):
        if sum(x != y for x, y in zip(a, b)) == 4:
            G.add_edge(a, b)
    return normalise(G)


def schlaefli_graph() -> nx.Graph:
    # Standard 27-line model.
    V = (
        [("E", i) for i in range(6)]
        + [("Q", i) for i in range(6)]
        + [("L", i, j) for i in range(6) for j in range(i + 1, 6)]
    )
    G = nx.Graph()
    G.add_nodes_from(V)
    for a, b in itertools.combinations(V, 2):
        ta, tb = a[0], b[0]
        adjacent = False
        if ta == tb == "E" or ta == tb == "Q":
            adjacent = True
        elif {ta, tb} == {"E", "Q"}:
            e = a if ta == "E" else b
            q = b if tb == "Q" else a
            adjacent = e[1] == q[1]
        elif ta in ("E", "Q") and tb == "L":
            adjacent = a[1] not in b[1:]
        elif ta == "L" and tb in ("E", "Q"):
            adjacent = b[1] not in a[1:]
        elif ta == tb == "L":
            adjacent = len(set(a[1:]) & set(b[1:])) == 1
        if adjacent:
            G.add_edge(a, b)
    return normalise(G)


def r3_union_complement_matching() -> nx.Graph:
    R = rook(3)
    C = nx.complement(R)
    H = nx.disjoint_union(R, C)
    H.add_edges_from((i, 9 + i) for i in range(9))
    return H


def two_cliques_with_matching(n: int) -> nx.Graph:
    H = nx.disjoint_union(nx.complete_graph(n), nx.complete_graph(n))
    H.add_edges_from((i, n + i) for i in range(n))
    return H


def generalised_cover_specs():
    """Yield the uniform connection types allowed for a generalised clique cover."""
    for X in DIAGONAL_CONNECTION_TYPES:
        for Y in OFF_DIAGONAL_CONNECTION_TYPES:
            yield X, Y


def canonical_cliques_are_maximal(s: int, t: int, X: str, Y: str) -> bool:
    """Stricter literal check of maximality in H itself (older pre-revision wording)."""
    del s, t
    return X != "1" and Y != "1"


def generalised_cover_model(s: int, t: int, X: str, Y: str) -> nx.Graph:
    """Construct the graph described by a uniform connection matrix.

    The specified C_i and D_i are the maximal cliques of the two induced
    halves G and H \\ G, matching Definition 1.6 of the manuscript.
    """
    H = nx.Graph()
    H.add_nodes_from((side, i, a) for side in (0, 1) for i in range(s) for a in range(t))
    for side in (0, 1):
        for i in range(s):
            for a, b in itertools.combinations(range(t), 2):
                H.add_edge((side, i, a), (side, i, b))
    for i in range(s):
        for j in range(s):
            entry = X if i == j else Y
            for a in range(t):
                for b in range(t):
                    if entry == "1" or (entry == "M" and a == b) or (entry == "Mbar" and a != b):
                        H.add_edge((0, i, a), (1, j, b))
    return normalise(H)


def iter_generalised_cover_matches(
    H: nx.Graph, *, parameters: tuple[int, int] | None = None,
    literal_maximal_cliques: bool = False, include_complement: bool = True,
):
    """Recognize Case 3(b), returning the model parameters AND isomorphism.

    Model labels 0..s*t-1 specify the first canonical half. Values of
    model_to_host are the original host labels (not renumbered labels).
    Each parameter/orientation match is reported once, not once per embedding.
    """
    n = len(H)
    if n < 2 or n % 2:
        return
    m = n // 2
    if parameters is None:
        choices = [(s, m//s) for s in range(1,m+1) if m%s == 0]
    else:
        s,t = parameters
        if s < 1 or t < 1 or s*t != m:
            return
        choices = [parameters]
    degrees = {d for _,d in H.degree()}
    if len(degrees) != 1:
        return
    degree = next(iter(degrees))
    for complement in ((False, True) if include_complement else (False,)):
        A = nx.complement(H) if complement else H
        target_degree = n-1-degree if complement else degree
        for s,t in choices:
            counts = {"0":0, "1":t, "M":1, "Mbar":t-1}
            for X,Y in generalised_cover_specs():
                if literal_maximal_cliques and not canonical_cliques_are_maximal(s,t,X,Y):
                    continue
                if target_degree != t-1+counts[X]+(s-1)*counts[Y]:
                    continue
                model = generalised_cover_model(s,t,X,Y)
                # VF2++ generally performs better on regular symmetric graphs;
                # retain the older NetworkX GraphMatcher fallback.
                vf2pp = getattr(nx, "vf2pp_isomorphism", None)
                if _model_iso_backend is not None and n<=62:
                    mapping = _model_iso_backend(model,A)
                    if mapping is None:
                        continue
                elif vf2pp is not None:
                    mapping = vf2pp(model,A)
                    if mapping is None:
                        continue
                else:
                    matcher = nx.algorithms.isomorphism.GraphMatcher(model,A)
                    if not matcher.is_isomorphic():
                        continue
                    mapping = matcher.mapping
                yield {"s":s, "t":t, "X":X, "Y":Y, "complement":complement,
                       "model_to_host":[mapping[v] for v in range(n)]}


def homogeneous_bases(n: int) -> list[tuple[str, nx.Graph]]:
    """All finite homogeneous graphs of order n (Gardiner's theorem)."""
    out: list[tuple[str, nx.Graph]] = []
    for s in range(1, n + 1):
        if n % s == 0:
            t = n // s
            G = union_of_equal_cliques(s, t)
            out.append((f"{s}K_{t}", G))
            out.append((f"complement of {s}K_{t}", nx.complement(G)))
    if n == 5:
        out.append(("C_5", nx.cycle_graph(5)))
    if n == 9:
        out.append(("R_3", rook(3)))
    unique: list[tuple[str, nx.Graph]] = []
    for name, G in out:
        G = normalise(G)
        if not any(check_iso(G, H) for _, H in unique):
            unique.append((name, G))
    return unique


def homogeneous_name(G: nx.Graph) -> str | None:
    return next((name for name, H in homogeneous_bases(len(G)) if check_iso(G, H)), None)


def is_vertex_transitive(G: nx.Graph) -> bool:
    """Exact vertex-transitivity test by rooted graph isomorphism."""
    G = normalise(G)
    if not G:
        return False
    if len(set(dict(G.degree()).values())) != 1:
        return False
    base = 0
    A = G.copy()
    nx.set_node_attributes(A, 0, "_root")
    A.nodes[base]["_root"] = 1
    node_match = nx.algorithms.isomorphism.categorical_node_match("_root", 0)
    for target in G:
        B = G.copy()
        nx.set_node_attributes(B, 0, "_root")
        B.nodes[target]["_root"] = 1
        if not nx.is_isomorphic(A, B, node_match=node_match):
            return False
    return True


def equal_clique_parameters(G: nx.Graph) -> tuple[int, int] | None:
    if not len(G):
        return None
    components = [G.subgraph(c) for c in nx.connected_components(G)]
    sizes = {len(c) for c in components}
    if len(sizes) != 1:
        return None
    t = next(iter(sizes))
    if all(c.number_of_edges() == t * (t - 1) // 2 for c in components):
        return len(components), t
    return None


def unequal_two_cliques(G: nx.Graph) -> tuple[int, int] | None:
    components = [G.subgraph(c) for c in nx.connected_components(G)]
    if len(components) != 2:
        return None
    a, b = map(len, components)
    if a == b:
        return None
    if all(C.number_of_edges() == len(C) * (len(C) - 1) // 2 for C in components):
        return a, b
    return None


def is_srg(G: nx.Graph) -> tuple[int, int, int, int] | None:
    G = normalise(G)
    degrees = set(dict(G.degree()).values())
    if len(degrees) != 1 or len(G) < 2:
        return None
    k = next(iter(degrees))
    adjacent, nonadjacent = set(), set()
    for u, v in itertools.combinations(G, 2):
        common = len(set(G[u]) & set(G[v]))
        (adjacent if G.has_edge(u, v) else nonadjacent).add(common)
    if len(adjacent) != 1 or len(nonadjacent) != 1:
        return None
    return len(G), k, next(iter(adjacent)), next(iter(nonadjacent))


def sporadic_hosts() -> list[tuple[str, str, nx.Graph]]:
    C5 = nx.cycle_graph(5)
    R3 = rook(3)
    return [
        ("4(a)", "Wagner graph", wagner_graph()),
        ("4(b)", "C_5 square K_2", normalise(nx.cartesian_product(C5, nx.complete_graph(2)))),
        ("4(c)", "complement of C_5[K_2]", nx.complement(clique_extension(C5))),
        ("4(d)", "R_3 square K_2", normalise(nx.cartesian_product(R3, nx.complete_graph(2)))),
        ("4(e)", "R_3 union complement R_3 plus matching", r3_union_complement_matching()),
        ("4(f)", "complement of R_3[K_2]", nx.complement(clique_extension(R3))),
        ("4(g)", "icosahedron", nx.icosahedral_graph()),
        ("4(h)", "R_4", rook(4)),
        ("4(i)", "Clebsch graph", clebsch_graph()),
        ("4(j)", "Johnson J(6,3)", johnson(6, 3)),
        ("4(k)", "Schlaefli graph", schlaefli_graph()),
    ]


def _outer_core(H: nx.Graph, literal_maximal_cliques: bool = False) -> list[str]:
    H = normalise(H)
    cases: list[str] = []
    hname = homogeneous_name(H)
    if hname:
        cases.append(f"Case 1: homogeneous outer graph ({hname})")

    for n in range(5, int((2 * len(H)) ** 0.5) + 3):
        if n * (n - 1) // 2 == len(H) and check_iso(H, triangular(n)):
            cases.append(f"Case 2: triangular graph T({n})")

    if len(H) % 2 == 0:
        m = len(H) // 2
        for name, G in homogeneous_bases(m):
            if check_iso(H, nx.disjoint_union(G, G)):
                cases.append(f"Case 3(a): 2G for homogeneous G={name}")
            if check_iso(H, taylor_double(G)):
                cases.append(f"Case 3(a): Taylor double of homogeneous G={name}")
        for match in iter_generalised_cover_matches(
            H, literal_maximal_cliques=literal_maximal_cliques, include_complement=False
        ):
            s,t,X,Y = (match[k] for k in ("s","t","X","Y"))
            cases.append(f"Case 3(b): generalised clique cover (s={s}, t={t}, X={X}, Y={Y})")
        if m >= 3 and check_iso(H, two_cliques_with_matching(m)):
            cases.append(f"Case 3(c) outer form: two K_{m} joined by a perfect matching")

    for number, name, model in sporadic_hosts():
        if check_iso(H, model):
            cases.append(f"Case {number}: {name}")
    return sorted(set(cases))


def classify_outer_graph(H: nx.Graph, literal_maximal_cliques: bool = False) -> list[str]:
    H = normalise(H)
    cases = _outer_core(H, literal_maximal_cliques=literal_maximal_cliques)
    for c in _outer_core(nx.complement(H), literal_maximal_cliques=literal_maximal_cliques):
        cases.append(f"Complement orientation of [{c}]")
    return sorted(set(cases))


def verify_outer_graph(
    H: nx.Graph,
    check_transitivity: bool = False,
    literal_maximal_cliques: bool = False,
) -> dict[str, object]:
    H = normalise(H)
    cases = classify_outer_graph(H, literal_maximal_cliques=literal_maximal_cliques)
    result: dict[str, object] = {
        "order": len(H),
        "edges": H.number_of_edges(),
        "regular": len(set(dict(H.degree()).values())) == 1,
        "transitivity_certified_by_exact_theorem_model": bool(cases),
        "cases": cases,
    }
    if check_transitivity:
        result["vertex_transitive_generic_check"] = is_vertex_transitive(H)
    return result


def is_induced_subgraph(H: nx.Graph, G: nx.Graph) -> bool:
    H, G = normalise(H), normalise(G)
    if len(G) > len(H):
        return False
    if len(G)==len(H):
        return check_iso(H,G)
    return nx.algorithms.isomorphism.GraphMatcher(H, G).subgraph_is_isomorphic()


def switched(G: nx.Graph, S: set[int]) -> nx.Graph:
    G = normalise(G)
    H = G.copy()
    T = set(H) - S
    for u in S:
        for v in T:
            if H.has_edge(u, v):
                H.remove_edge(u, v)
            else:
                H.add_edge(u, v)
    return H


def switching_equivalent(A: nx.Graph, B: nx.Graph) -> bool:
    A, B = normalise(A), normalise(B)
    if len(A) != len(B):
        return False
    vertices = list(range(1, len(A)))
    for mask in range(1 << len(vertices)):
        S = {vertices[i] for i in range(len(vertices)) if mask >> i & 1}
        if check_iso(switched(A, S), B):
            return True
    return False


def is_line_graph_of_triangle_free_on_at_most_n(G: nx.Graph, n: int) -> bool:
    G = normalise(G)
    total_root_vertices = 0
    for comp_nodes in nx.connected_components(G):
        C = normalise(G.subgraph(comp_nodes))
        if len(C) == 1:
            root = nx.path_graph(2)
        elif check_iso(C, nx.complete_graph(3)):
            root = nx.star_graph(3)
        else:
            try:
                root = normalise(nx.inverse_line_graph(C))
            except (nx.NetworkXError, nx.NetworkXNotImplemented):
                return False
        if any(len(cycle) == 3 for cycle in nx.cycle_basis(root)):
            return False
        if not check_iso(normalise(nx.line_graph(root)), C):
            return False
        total_root_vertices += len(root)
    return total_root_vertices <= n


def load_templates(path: Path | None = None) -> dict[str, list[nx.Graph]]:
    path = path or DEFAULT_TEMPLATES
    if not path.exists():
        return {}
    raw = json.loads(path.read_text(encoding="utf-8"))
    return {
        key: [normalise(nx.from_graph6_bytes(s.encode("ascii"))) for s in vals]
        for key, vals in raw.items()
    }


def induced_in_one_of(G: nx.Graph, templates: Iterable[nx.Graph]) -> bool:
    return any(is_induced_subgraph(T, G) for T in templates)


def _pair_core(
    H: nx.Graph,
    G: nx.Graph,
    templates: dict[str, list[nx.Graph]],
    literal_maximal_cliques: bool = False,
) -> list[str]:
    H, G = normalise(H), normalise(G)
    cases: list[str] = []
    hname = homogeneous_name(H)
    if hname and is_induced_subgraph(H, G):
        cases.append(f"Case 1: homogeneous H={hname}; arbitrary induced G")

    for n in range(5, int((2 * len(H)) ** 0.5) + 3):
        if n * (n - 1) // 2 == len(H) and check_iso(H, triangular(n)):
            if is_induced_subgraph(H, G) and is_line_graph_of_triangle_free_on_at_most_n(G, n):
                cases.append(f"Case 2: T({n}) with triangle-free line-graph G")

    gname = homogeneous_name(G)
    if len(H) == 2 * len(G) and gname:
        if check_iso(H, nx.disjoint_union(G, G)):
            cases.append(f"Case 3(a): H=2G, homogeneous G={gname}")
        if check_iso(H, taylor_double(G)):
            cases.append(f"Case 3(a): H is Taylor double of homogeneous G={gname}")
    st = equal_clique_parameters(G)
    if len(H) == 2 * len(G) and st:
        s, t = st
        for match in iter_generalised_cover_matches(
            H, parameters=st, literal_maximal_cliques=literal_maximal_cliques,
            include_complement=False
        ):
            X,Y = match["X"],match["Y"]
            cases.append(f"Case 3(b): generalised clique cover of {s}K_{t} (X={X}, Y={Y})")
    lk = unequal_two_cliques(G)
    if len(H) == 2 * len(G) and lk and check_iso(H, two_cliques_with_matching(sum(lk))):
        cases.append(f"Case 3(c): K_{lk[0]} union K_{lk[1]}, outer cliques joined by matching")

    C5, R3 = nx.cycle_graph(5), rook(3)
    models = {number: model for number, _, model in sporadic_hosts()}
    if check_iso(H, models["4(a)"]) and check_iso(
        G, nx.disjoint_union(nx.complete_graph(2), nx.complete_graph(2))
    ):
        cases.append("Case 4(a): Wagner / 2K_2")
    if check_iso(H, models["4(b)"]) and check_iso(G, C5):
        cases.append("Case 4(b): C_5 square K_2 / C_5")
    if check_iso(H, models["4(c)"]) and check_iso(G, C5):
        cases.append("Case 4(c): complement C_5[K_2] / C_5")
    if check_iso(H, models["4(d)"]) and check_iso(G, R3):
        cases.append("Case 4(d): R_3 square K_2 / R_3")
    if check_iso(H, models["4(e)"]) and check_iso(G, R3):
        cases.append("Case 4(e): R_3 union complement R_3 plus matching / R_3")
    if check_iso(H, models["4(f)"]) and check_iso(G, R3):
        cases.append("Case 4(f): complement R_3[K_2] / R_3")
    if (
        check_iso(H, models["4(g)"])
        and is_induced_subgraph(H, G)
        and switching_equivalent(G, nx.disjoint_union(C5, nx.empty_graph(1)))
    ):
        cases.append("Case 4(g): icosahedron / switching class of C_5 union K_1")
    if check_iso(H, models["4(h)"]) and induced_in_one_of(G, templates.get("R4", [])):
        cases.append("Case 4(h): R_4 / induced subgraph of a displayed maximal graph")
    if check_iso(H, models["4(i)"]) and induced_in_one_of(G, templates.get("Clebsch", [])):
        cases.append("Case 4(i): Clebsch / induced subgraph of a displayed maximal graph")
    if (
        check_iso(H, models["4(j)"])
        and is_induced_subgraph(H, G)
        and switching_equivalent(G, nx.petersen_graph())
    ):
        cases.append("Case 4(j): J(6,3) / Petersen switching class")
    if check_iso(H, models["4(k)"]) and induced_in_one_of(G, templates.get("Schlaefli", [])):
        cases.append("Case 4(k): Schlaefli / induced subgraph of a displayed maximal graph")
    return sorted(set(cases))


def classify_pair(
    H: nx.Graph,
    G: nx.Graph,
    templates_path: Path | None = None,
    literal_maximal_cliques: bool = False,
) -> list[str]:
    H, G = normalise(H), normalise(G)
    if len(G) * 2 < len(H):
        return []
    templates = load_templates(templates_path)
    cases = _pair_core(H, G, templates, literal_maximal_cliques=literal_maximal_cliques)
    for c in _pair_core(
        nx.complement(H),
        nx.complement(G),
        templates,
        literal_maximal_cliques=literal_maximal_cliques,
    ):
        cases.append(f"Complement orientation of [{c}]")
    return sorted(set(cases))


def parse_pdf(path: Path) -> tuple[nx.Graph, list[nx.Graph]]:
    text = subprocess.check_output(
        ["pdftotext", "-f", "1", "-l", "1", str(path), "-"],
        text=True,
        stderr=subprocess.DEVNULL,
    )
    host_matches = re.findall(r"GraphGraph6:\s*([^\n]+)", text)
    sub_matches = re.findall(r"Graph6 Code:\s*\n?([^\n]+)", text)
    H = nx.from_graph6_bytes(host_matches[0].strip().encode("ascii")) if host_matches else None
    Gs = []
    for value in sub_matches:
        try:
            Gs.append(nx.from_graph6_bytes(value.strip().encode("ascii")))
        except Exception:
            pass
    if H is None and Gs:
        H, Gs = Gs[0], Gs[1:]
    if H is None:
        raise ValueError(f"No graph6 host found in {path}")
    return normalise(H), [normalise(G) for G in Gs]


def parse_solver_metadata_txt(path: Path) -> tuple[nx.Graph, list[nx.Graph]]:
    """Parse solver certificate file (*_subgraph_*_v001.txt) containing GraphGraph6/Graph6."""
    text = path.read_text(encoding="utf-8")
    host_match = re.search(r"^GraphGraph6:\s*(\S+)", text, flags=re.M)
    sub_match = re.search(r"^Graph6:\s*(\S+)", text, flags=re.M)
    if not host_match:
        raise ValueError(f"No GraphGraph6 found in {path}")
    H = normalise(nx.from_graph6_bytes(host_match.group(1).strip().encode("ascii")))
    Gs = []
    if sub_match:
        Gs.append(normalise(nx.from_graph6_bytes(sub_match.group(1).strip().encode("ascii"))))
    return H, Gs


def load_graph(value: str) -> tuple[nx.Graph, list[nx.Graph]]:
    path = Path(value)
    if path.exists():
        if path.suffix.lower() == ".json":
            _, H, rows = read_witnesses(path)
            return H, [G for _, G in rows]
        if path.suffix.lower() == ".pdf":
            return parse_pdf(path)
        content = path.read_text(encoding="utf-8")
        if "GraphGraph6:" in content:
            return parse_solver_metadata_txt(path)
        first = content.strip().splitlines()[0].strip()
        return normalise(nx.from_graph6_bytes(first.encode("ascii"))), []
    return normalise(nx.from_graph6_bytes(value.strip().encode("ascii"))), []


def classify_witness_records(H, rows, templates_path=None, literal_maximal_cliques=False):
    result = []
    for row,G in rows:
        eligible = len(G)*2 >= len(H)
        cases = classify_pair(H,G,templates_path,literal_maximal_cliques) if eligible else []
        result.append({**row,"subgraph_order":len(G),"cases":cases,
                       "classification_status":("outside_half_threshold" if not eligible
                                                else "classified" if cases else "unclassified")})
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--outer", action="store_true", help="classify outer graph structure only")
    parser.add_argument("--generalised-cover", action="store_true",
                        help="report Case 3(b) parameters and model-to-host permutations only")
    parser.add_argument("--pair", nargs=2, metavar=("H", "G"), help="verify one explicit graph6/file pair")
    parser.add_argument("--templates", type=Path, default=DEFAULT_TEMPLATES)
    parser.add_argument(
        "--literal-maximal-cliques",
        action="store_true",
        help="use the stricter pre-revision Definition 1.5 check forbidding connection entry 1",
    )
    parser.add_argument(
        "--check-transitivity",
        action="store_true",
        help="also run a generic exact vertex-transitivity test (can be slow)",
    )
    parser.add_argument(
        "inputs",
        nargs="*",
        help="Witness JSON, legacy PDF/text metadata, .g6 files, or raw graph6 strings",
    )
    args = parser.parse_args()

    if args.generalised_cover:
        if args.pair or args.outer or not args.inputs:
            parser.error("--generalised-cover requires one or more host inputs")
        failures = 0
        for value in args.inputs:
            try:
                H,_ = load_graph(value)
                matches = list(iter_generalised_cover_matches(
                    H, literal_maximal_cliques=args.literal_maximal_cliques))
                print(json.dumps({"input":value, "host_graph6":graph6(H), "matches":matches},indent=2))
                failures += not bool(matches)
            except Exception as exc:
                print(json.dumps({"input":value,"error":str(exc)}))
                failures += 1
        return 1 if failures else 0

    if args.pair:
        H, _ = load_graph(args.pair[0])
        G, _ = load_graph(args.pair[1])
        cases = classify_pair(
            H,
            G,
            args.templates,
            literal_maximal_cliques=args.literal_maximal_cliques,
        )
        print(json.dumps({"outer_graph6": graph6(H), "subgraph_graph6": graph6(G), "cases": cases}, indent=2))
        return 0 if cases else 1
    if not args.inputs:
        parser.error("provide --pair H G or one or more inputs")

    failures = 0
    for value in args.inputs:
        try:
            if Path(value).is_file() and Path(value).suffix.lower() == ".json":
                data,H,rows = read_witnesses(value)
                if args.outer:
                    outer = verify_outer_graph(H,args.check_transitivity,args.literal_maximal_cliques)
                    print(json.dumps({"input":value,**outer},indent=2))
                    failures += not bool(outer["cases"])
                else:
                    pairs = classify_witness_records(H,rows,args.templates,args.literal_maximal_cliques)
                    print(json.dumps({"input":value,"host_graph6":data["host_graph6"],
                                      "search_status":data["status"],"method":data["method"],
                                      "threshold":data["threshold"],"pairs":pairs},indent=2))
                    failures += any(p["classification_status"]=="unclassified" for p in pairs)
                continue
            H, Gs = load_graph(value)
        except Exception as exc:
            print(json.dumps({"input": value, "error": str(exc)}))
            failures += 1
            continue
        outer = verify_outer_graph(
            H,
            check_transitivity=args.check_transitivity,
            literal_maximal_cliques=args.literal_maximal_cliques,
        )
        result: dict[str, object] = {"input": value, "outer_graph6": graph6(H), **outer}
        if not args.outer:
            result["pairs"] = [
                {
                    "subgraph_graph6": graph6(G),
                    "cases": classify_pair(
                        H,
                        G,
                        args.templates,
                        literal_maximal_cliques=args.literal_maximal_cliques,
                    ),
                }
                for G in Gs
            ]
            if Gs and any(not p["cases"] for p in result["pairs"]):  # type: ignore[index]
                failures += 1
        if not result["cases"]:
            failures += 1
        print(json.dumps(result, indent=2))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

