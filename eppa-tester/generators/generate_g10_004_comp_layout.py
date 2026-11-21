import networkx as nx
import math
import re

def parse_txt(filename):
    g = nx.Graph()
    with open(filename, 'r') as f:
        for u, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            match = re.search(r'\[(.*?)\]', line)
            if match:
                neighbors = list(map(int, match.group(1).split()))
                for v in neighbors:
                    g.add_edge(u, v)
    return g

def main():
    g = parse_txt("g10-004_comp.txt")
    
    # Outer clique: {0, 6, 7, 8, 9}
    # Inner clique: {1, 2, 3, 4, 5}
    # Matching: 0-5, 6-4, 7-3, 8-2, 9-1
    c1 = [0, 6, 7, 8, 9]
    c2 = [5, 4, 3, 2, 1]
    
    cx, cy = 100.0, 100.0
    r_out = 50.0
    r_in = 25.0
    
    layout = {}
    goodness = {}
    
    for i in range(5):
        angle = math.radians(-90 + i * 72)
        u = c1[i]
        v = c2[i]
        layout[u] = (cx + r_out * math.cos(angle), cy + r_out * math.sin(angle))
        layout[v] = (cx + r_in * math.cos(angle), cy + r_in * math.sin(angle))
        goodness[u] = 20.0
        goodness[v] = 1.0
        
    with open("g10-004_comp.txt", "w") as f:
        for u in sorted(list(g.nodes())):
            x, y = layout[u]
            wt = goodness[u]
            neighbors = sorted(list(g.neighbors(u)))
            neighbor_str = " ".join(map(str, neighbors))
            f.write(f"{x:.3f} {y:.3f} {wt:.1f} [{neighbor_str}]\n")
            
    print("Rewrote g10-004_comp.txt with concentric pentagons layout")

if __name__ == "__main__":
    main()
