import math
import os
import re
import networkx as nx
import networkx.algorithms.isomorphism as iso


def resolve_input(filename):
    if os.path.exists(filename):
        return filename
    gdata_path = os.path.join("gdata", filename)
    if os.path.exists(gdata_path):
        return gdata_path
    raise FileNotFoundError(f"Could not find {filename} in '.' or 'gdata/'")


def parse_txt(filename):
    path = resolve_input(filename)
    g = nx.Graph()
    with open(path, "r") as f:
        for u, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            match = re.search(r"\[(.*?)\]", line)
            if match:
                neighbors = list(map(int, match.group(1).split()))
                for v in neighbors:
                    g.add_edge(u, v)
    return g


def write_layout(g, layout, filename, goodness=None):
    with open(filename, "w") as f:
        for u in sorted(list(g.nodes())):
            x, y = layout[u]
            w = goodness[u] if goodness is not None else 1.0
            neighbors = sorted(list(g.neighbors(u)))
            neighbor_str = " ".join(map(str, neighbors))
            f.write(f"{x:.3f} {y:.3f} {w:.1f} [{neighbor_str}]\n")
    print(f"Generated {filename}")


def layer_pos(col, row, layer):
    """Return 2D coordinates for R3 grid cell (col, row) in layer 0 or 1.

    Uses inward-shifted edge midpoints (d=7.5) and an asymmetric center shift
    (-5.5, -9.5) so all 6 triangles of R3 are visible, with layer 1 offset at
    22 degrees to separate matching edges and non-edge block lines from cross-edges.
    """
    S = 40.0
    d = 7.5
    cx, cy = -5.5, -9.5
    M = 25.0
    deg = 22.0

    x0 = 100.0 + (col - 1) * S
    y0 = 100.0 + (row - 1) * S
    if (col, row) == (1, 0):
        bx, by = x0, y0 + d
    elif (col, row) == (1, 2):
        bx, by = x0, y0 - d
    elif (col, row) == (0, 1):
        bx, by = x0 + d, y0
    elif (col, row) == (2, 1):
        bx, by = x0 - d, y0
    elif (col, row) == (1, 1):
        bx, by = 100.0 + cx, 100.0 + cy
    else:
        bx, by = x0, y0

    dx = M * math.cos(math.radians(deg))
    dy = M * math.sin(math.radians(deg))
    return (bx + layer * dx, by + layer * dy)


def build_r3():
    # Keep the node labels as (col, row)
    return nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(3))


def _write_matched_blocks(g, b1, b2, node_to_grid, out_file):
    phi = {}
    for u in b1:
        for v in b2:
            if g.has_edge(u, v):
                phi[u] = v

    layout = {}
    goodness = {}
    for u in b1:
        col, row = node_to_grid[u]
        layout[u] = layer_pos(col, row, 0)
        layout[phi[u]] = layer_pos(col, row, 1)
        goodness[u] = 20.0
        goodness[phi[u]] = 1.0

    write_layout(g, layout, out_file, goodness=goodness)


def generate_r3_1():
    g = parse_txt("g18-036.txt")
    b1 = {0, 2, 3, 4, 5, 14, 15, 16, 17}
    b2 = {1, 6, 7, 8, 9, 10, 11, 12, 13}
    iso_map = next(iso.GraphMatcher(g.subgraph(b1), build_r3()).isomorphisms_iter())
    _write_matched_blocks(g, b1, b2, iso_map, "r3_1.txt")


def generate_r3_2():
    g = parse_txt("g18-037.txt")
    b1 = {0, 2, 3, 4, 5, 14, 15, 16, 17}
    b2 = {1, 6, 7, 8, 9, 10, 11, 12, 13}
    iso_map = next(iso.GraphMatcher(g.subgraph(b1), build_r3()).isomorphisms_iter())
    _write_matched_blocks(g, b1, b2, iso_map, "r3_2.txt")


def generate_r3_3():
    g = parse_txt("g18-113.txt")
    b1 = {0, 2, 3, 4, 5, 6, 7, 16, 17}
    b2 = {1, 8, 9, 10, 11, 12, 13, 14, 15}

    comp_sub1 = nx.complement(g.subgraph(b1))
    components = sorted(sorted(list(c)) for c in nx.connected_components(comp_sub1))
    node_to_grid = {}
    for col_idx, comp in enumerate(components):
        for row_idx, u in enumerate(comp):
            node_to_grid[u] = (col_idx, row_idx)

    _write_matched_blocks(g, b1, b2, node_to_grid, "r3_3.txt")


def generate_r3_4():
    g = parse_txt("g18-172_parsed.txt")
    n = g.number_of_nodes()

    fibers = []
    visited = set()
    for u in range(n):
        if u in visited:
            continue
        for v in range(u + 1, n):
            if v in visited:
                continue
            if not g.has_edge(u, v) and set(g.neighbors(u)) == set(g.neighbors(v)):
                fibers.append((u, v))
                visited.add(u)
                visited.add(v)
                break

    fibers = sorted(fibers)
    print(f"Found fibers: {fibers}")

    quotient = nx.Graph()
    quotient.add_nodes_from(range(9))
    for i in range(9):
        u = fibers[i][0]
        for j in range(i + 1, 9):
            v = fibers[j][0]
            if g.has_edge(u, v):
                quotient.add_edge(i, j)

    iso_map = next(iso.GraphMatcher(quotient, build_r3()).isomorphisms_iter())

    layout = {}
    goodness = {}
    for i, (u, v) in enumerate(fibers):
        col, row = iso_map[i]
        layout[u] = layer_pos(col, row, 0)
        layout[v] = layer_pos(col, row, 1)
        goodness[u] = 20.0
        goodness[v] = 1.0

    write_layout(g, layout, "r3_4.txt", goodness=goodness)


def generate_r3_5():
    g = parse_txt("g18-171.txt")

    r3_orig = build_r3()
    r3 = nx.convert_node_labels_to_integers(r3_orig)
    mapping = dict(enumerate(r3_orig.nodes()))

    TD = nx.Graph()
    for u in r3.nodes():
        TD.add_node((u, 0))
        TD.add_node((u, 1))
    for u in r3.nodes():
        for v in r3.nodes():
            if u == v:
                continue
            if r3.has_edge(u, v):
                TD.add_edge((u, 0), (v, 0))
                TD.add_edge((u, 1), (v, 1))
            else:
                TD.add_edge((u, 0), (v, 1))
                TD.add_edge((u, 1), (v, 0))

    iso_map = next(iso.GraphMatcher(g, TD).isomorphisms_iter())

    layout = {}
    goodness = {}
    for g_node, (u, layer) in iso_map.items():
        col, row = mapping[u]
        layout[g_node] = layer_pos(col, row, layer)
        goodness[g_node] = 20.0 if layer == 0 else 1.0

    write_layout(g, layout, "r3_5.txt", goodness=goodness)


if __name__ == "__main__":
    generate_r3_1()
    generate_r3_2()
    generate_r3_3()
    generate_r3_4()
    generate_r3_5()
