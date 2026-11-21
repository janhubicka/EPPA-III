import math

# Petersen 1 nodes
P1_0 = (1, 2, 3)
P1_1 = (1, 3, 5)
P1_2 = (3, 5, 6)
P1_3 = (3, 4, 6)
P1_4 = (2, 3, 4)

P1_5 = (1, 2, 6)
P1_6 = (1, 4, 5)
P1_7 = (2, 5, 6)
P1_8 = (1, 4, 6)
P1_9 = (2, 4, 5)

P1_nodes = [P1_0, P1_1, P1_2, P1_3, P1_4, P1_5, P1_6, P1_7, P1_8, P1_9]

# P2 nodes (complements)
def comp(s):
    return tuple(sorted(set(range(1, 7)) - set(s)))

P2_nodes = [comp(n) for n in P1_nodes]

all_nodes = P1_nodes + P2_nodes

# Generate coordinates
layout = {}
cx, cy = 100.0, 100.0

# P1: standard Petersen graph
# Outer pentagon (0..4)
r_out1 = 50.0
for i in range(5):
    angle = math.radians(-90 + i * 72 + 180)  # Rotated by 180 degrees
    layout[P1_nodes[i]] = (cx + r_out1 * math.cos(angle), cy + r_out1 * math.sin(angle))

# Inner pentagram (5..9)
# Reduced size to 2/3 (was 25.0, now 16.666)
r_in1 = 16.666
for i in range(5):
    angle = math.radians(-90 + i * 72 + 180)  # Rotated by 180 degrees
    layout[P1_nodes[i+5]] = (cx + r_in1 * math.cos(angle), cy + r_in1 * math.sin(angle))

# P2: another Petersen graph
# Let's draw it outside
r_in2 = 75.0
for i in range(5):
    # Offset angle for P2 to make it interleaved
    angle = math.radians(-90 + i * 72 + 36)
    layout[P2_nodes[i+5]] = (cx + r_in2 * math.cos(angle), cy + r_in2 * math.sin(angle))

r_out2 = 100.0
for i in range(5):
    angle = math.radians(-90 + i * 72 + 36)
    layout[P2_nodes[i]] = (cx + r_out2 * math.cos(angle), cy + r_out2 * math.sin(angle))


def connected(u, v):
    return len(set(u).intersection(set(v))) == 2

with open("johnson-petersen-rot180.txt", "w") as f:
    for i, node_u in enumerate(all_nodes):
        neighbors = []
        for j, node_v in enumerate(all_nodes):
            if i != j and connected(node_u, node_v):
                neighbors.append(j)
        
        neighbors.sort()
        x, y = layout[node_u]
        
        # Give goodness of 1.2 to the inner Petersen graph vertices (nodes 0 to 9)
        goodness = 1.2 if i < 10 else 1.0
        
        neighbor_str = " ".join(map(str, neighbors))
        if goodness != 1.0:
            f.write(f"{x:.3f} {y:.3f} {goodness:.1f} [{neighbor_str}]\n")
        else:
            f.write(f"{x:.3f} {y:.3f} [{neighbor_str}]\n")

print("Generated johnson-petersen-rot180.txt")
