import math
import networkx as nx

def save_srg(srg, filename):
    srg = nx.convert_node_labels_to_integers(srg)
    n_nodes = srg.number_of_nodes()
    with open(filename, "w") as f_out:
        for u in srg.nodes():
            # For C5, arrange in a circle
            if n_nodes == 5:
                angle = math.radians(-90 + u * (360.0 / n_nodes))
                x = 100.0 + 90.0 * math.cos(angle)
                y = 100.0 + 90.0 * math.sin(angle)
            # For R3 (3x3 grid), arrange in a visual grid
            elif n_nodes == 9:
                row = u // 3
                col = u % 3
                x = 50.0 + 50.0 * col
                y = 50.0 + 50.0 * row
            else:
                x, y = 100.0, 100.0
                
            neighbors = list(srg.neighbors(u))
            f_out.write(f"{x:.3f} {y:.3f} 1.0 [ {' '.join(map(str, neighbors))} ]\n")
    print(f"Saved: {filename}")

# Generate C5
c5 = nx.cycle_graph(5)
save_srg(c5, "c5.txt")

# Generate R3 (3x3 Rook's Graph / K_3 box K_3)
r3 = nx.Graph()
r3.add_nodes_from(range(9))
for i in range(9):
    for j in range(i+1, 9):
        r1, c1 = i // 3, i % 3
        r2, c2 = j // 3, j % 3
        if r1 == r2 or c1 == c2:
            r3.add_edge(i, j)

save_srg(r3, "r3.txt")

# Generate 2C5
two_c5 = nx.disjoint_union(c5, c5)
save_srg(two_c5, "2c5.txt")

# Generate 2R3
two_r3 = nx.disjoint_union(r3, r3)
save_srg(two_r3, "2r3.txt")
