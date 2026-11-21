import re

def parse_txt_with_coords(filename):
    vertices = {}
    with open(filename, 'r') as f:
        for u, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            # Parse line format: x y goodness [neighbors]
            parts = line.split('[')
            coords_part = parts[0].strip().split()
            x = float(coords_part[0])
            y = float(coords_part[1])
            goodness = float(coords_part[2])
            
            neighbors_str = parts[1].replace(']', '').strip()
            if neighbors_str:
                neighbors = list(map(int, neighbors_str.split()))
            else:
                neighbors = []
            vertices[u] = {
                'x': x,
                'y': y,
                'goodness': goodness,
                'neighbors': set(neighbors)
            }
    return vertices

def main():
    vertices = parse_txt_with_coords("g10-004_comp.txt")
    num_vertices = len(vertices)
    
    with open("g10-004-pretty.txt", "w") as f:
        for u in sorted(vertices.keys()):
            x = vertices[u]['x']
            y = vertices[u]['y']
            wt = vertices[u]['goodness']
            
            # Compute complement neighbors
            comp_neighbors = []
            for v in range(num_vertices):
                if v != u and v not in vertices[u]['neighbors']:
                    comp_neighbors.append(v)
            
            neighbor_str = " ".join(map(str, sorted(comp_neighbors)))
            f.write(f"{x:.3f} {y:.3f} {wt:.1f} [{neighbor_str}]\n")
            
    print("Successfully generated g10-004-pretty.txt as the complement of g10-004_comp.txt")

if __name__ == "__main__":
    main()
