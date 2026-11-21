#!/usr/bin/env python3
"""Generate canonical diff SVGs for the 14 maximal Schlaefli EPPA subgraphs."""
import math
from pathlib import Path
import igraph as ig
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]


def build_schlafli():
    coords = []
    edges = []
    with open(ROOT / "schlafli.txt", encoding="utf-8") as f:
        for i, line in enumerate(f):
            parts = line.strip().split("[")
            xy = parts[0].strip().split()
            coords.append((float(xy[0]), float(xy[1])))
            if len(parts) > 1:
                nbrs_str = parts[1].rstrip("]").strip()
                if nbrs_str:
                    for n in [int(nn) for nn in nbrs_str.split()]:
                        if n > i:
                            edges.append((i, n))
    return ig.Graph(27, edges), coords


def read_subgraph_g6(idx):
    mapping = {}
    with open(ROOT / "cp-schlafli.sh", encoding="utf-8") as f:
        for line in f:
            if line.startswith("cp ") and "schlafli-" in line:
                parts = line.strip().split()
                idx_str = parts[2].split("schlafli-")[1].split(".svg")[0]
                if idx_str.isdigit():
                    mapping[int(idx_str)] = ROOT / parts[1].replace(".svg", ".txt")
    fname = mapping.get(idx)
    if not fname or not fname.exists():
        return None
    with open(fname, encoding="utf-8") as f:
        for line in f:
            if line.startswith("Graph6:"):
                return line.split(":", 1)[1].strip()
    return None


def best_automorphic_image(base_verts, auts, pole_verts, adj_matrix):
    best_v_overlap = -1
    best_e_overlap = -1
    best_image = None
    pole_vlist = sorted(pole_verts)
    pole_edges = {(u, v) for i, u in enumerate(pole_vlist) for v in pole_vlist[i + 1 :] if adj_matrix[u][v]}

    for aut in auts:
        image = {aut[v] for v in base_verts}
        v_overlap = len(image & pole_verts)
        if v_overlap < best_v_overlap:
            continue
        vlist = sorted(image)
        sub_edges = {(u, v) for i, u in enumerate(vlist) for v in vlist[i + 1 :] if adj_matrix[u][v]}
        e_overlap = len(sub_edges & pole_edges)
        if v_overlap > best_v_overlap or e_overlap > best_e_overlap:
            best_v_overlap = v_overlap
            best_e_overlap = e_overlap
            best_image = image
    return best_image


def generate_diff_svg(coords, pole_verts, sub_verts, output_path, adj_matrix):
    OFFSET = 11.2
    WIDTH = 222.4
    CENTER = (100.0 + OFFSET, 100.0 + OFFSET)
    center_verts = {24, 25, 26}

    common_v = pole_verts & sub_verts
    pole_only_v = pole_verts - sub_verts
    sub_only_v = sub_verts - pole_verts

    def edge_set(verts):
        vl = sorted(verts)
        return {(u, v) for i, u in enumerate(vl) for v in vl[i + 1 :] if adj_matrix[u][v]}

    pole_edges = edge_set(pole_verts)
    sub_edges = edge_set(sub_verts)
    all_edges = {(u, v) for u in range(27) for v in range(u + 1, 27) if adj_matrix[u][v]}

    common_e = pole_edges & sub_edges
    pole_only_e = pole_edges - sub_edges
    sub_only_e = sub_edges - pole_edges
    bg_edges_initial = all_edges - pole_edges - sub_edges

    ad_edges = set()
    bg_edges = set()
    for u, v in bg_edges_initial:
        if (u in pole_only_v and v in sub_only_v) or (v in pole_only_v and u in sub_only_v):
            ad_edges.add((u, v))
        else:
            bg_edges.add((u, v))

    def sc(v):
        x, y = coords[v]
        return x + OFFSET, y + OFFSET

    def edge_endpoint(v, other_v):
        sx, sy = sc(v)
        if v not in center_verts:
            return sx, sy
        ox, oy = sc(other_v)
        dx, dy = ox - sx, oy - sy
        dist = math.sqrt(dx * dx + dy * dy)
        if dist < 0.01:
            return sx, sy
        radius = {24: 0, 25: 6, 26: 9}[v]
        return sx + radius * dx / dist, sy + radius * dy / dist

    lines = [f'<svg width="{WIDTH}" height="{WIDTH}" xmlns="http://www.w3.org/2000/svg">']
    for edge_group, attrs in [
        (bg_edges, 'stroke="#E8E8E8" stroke-width="0.3"'),
        (ad_edges, 'stroke="#990099" stroke-width="1.5" stroke-dasharray="3,3"'),
        (common_e, 'stroke="black" stroke-width="0.8"'),
        (pole_only_e, 'stroke="#CC0000" stroke-width="1.0"'),
        (sub_only_e, 'stroke="#0044CC" stroke-width="1.0"'),
    ]:
        for u, v in edge_group:
            x1, y1 = edge_endpoint(u, v)
            x2, y2 = edge_endpoint(v, u)
            lines.append(f'  <line x1="{x1:.3f}" y1="{y1:.3f}" x2="{x2:.3f}" y2="{y2:.3f}" {attrs} />')

    for v in range(27):
        if v in center_verts:
            continue
        sx, sy = sc(v)
        if v in common_v:
            lines.append(f'  <circle cx="{sx:.3f}" cy="{sy:.3f}" r="3.0" fill="black" />')
        elif v in pole_only_v:
            lines.append(f'  <circle cx="{sx:.3f}" cy="{sy:.3f}" r="3.0" fill="#CC0000" />')
        elif v in sub_only_v:
            lines.append(f'  <circle cx="{sx:.3f}" cy="{sy:.3f}" r="3.0" fill="#0044CC" />')
        else:
            lines.append(f'  <circle cx="{sx:.3f}" cy="{sy:.3f}" r="2.0" fill="#D0D0D0" />')

    for cv, radius in [(24, 2.5), (25, 6), (26, 9)]:
        color = "black" if cv in common_v else ("#CC0000" if cv in pole_only_v else ("#0044CC" if cv in sub_only_v else "#D0D0D0"))
        cx, cy = CENTER
        if radius == 2.5:
            lines.append(f'  <circle cx="{cx:.3f}" cy="{cy:.3f}" r="2.5" fill="{color}" />')
        else:
            lines.append(f'  <circle cx="{cx:.3f}" cy="{cy:.3f}" r="{radius}" fill="none" stroke="{color}" stroke-width="1.5" />')

    lines.append("</svg>")
    output_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return len(common_e), len(pole_only_e), len(sub_only_e)


def main():
    G, coords = build_schlafli()
    adj = [[False] * 27 for _ in range(27)]
    for u, v in G.get_edgelist():
        adj[u][v] = adj[v][u] = True

    subgraphs_nx = {}
    for i in range(1, 15):
        g6 = read_subgraph_g6(i)
        if g6 is None:
            raise FileNotFoundError(f"Missing schlafli subgraph {i} metadata; run ./cp-schlafli.sh first.")
        subgraphs_nx[i] = nx.from_graph6_bytes(g6.encode("ascii"))

    auts = G.get_automorphisms_vf2()
    G_nx = nx.Graph(G.get_edgelist())
    base_embeddings = {}
    for i in range(1, 15):
        GM = nx.algorithms.isomorphism.GraphMatcher(G_nx, subgraphs_nx[i])
        base_embeddings[i] = set(next(GM.subgraph_isomorphisms_iter()).keys())

    pole_13_verts = set(G.neighbors(26))
    pics = ROOT / "Pictures"
    pics.mkdir(parents=True, exist_ok=True)

    best_images_13 = {}
    for i in range(1, 15):
        if i == 13:
            best_images_13[i] = pole_13_verts
            continue
        image = best_automorphic_image(base_embeddings[i], auts, pole_13_verts, adj)
        best_images_13[i] = image
        generate_diff_svg(coords, pole_13_verts, image, pics / f"schlafli-diff-{i}-vs-13.svg", adj)

    pole_10_verts = best_images_13[10]
    for i in range(1, 15):
        if i == 10:
            continue
        image = best_automorphic_image(base_embeddings[i], auts, pole_10_verts, adj)
        generate_diff_svg(coords, pole_10_verts, image, pics / f"schlafli-diff-{i}-vs-10.svg", adj)


if __name__ == "__main__":
    main()

