import math

def generate_petersen():
    cx, cy = 100.0, 100.0
    r_out = 75.0
    r_in = 37.5
    
    vertices = []
    
    # Outer pentagon (0 to 4)
    # Start angle at -pi/2 (pointing straight up)
    for i in range(5):
        angle = -math.pi / 2 + i * 2 * math.pi / 5
        x = cx + r_out * math.cos(angle)
        y = cy + r_out * math.sin(angle)
        vertices.append((x, y))
        
    # Inner star (5 to 9)
    for i in range(5):
        angle = -math.pi / 2 + i * 2 * math.pi / 5
        x = cx + r_in * math.cos(angle)
        y = cy + r_in * math.sin(angle)
        vertices.append((x, y))
        
    # Define adjacency list
    adj = {i: [] for i in range(10)}
    
    # Outer cycle
    for i in range(5):
        adj[i].append((i + 1) % 5)
        adj[i].append((i - 1) % 5)
        
    # Spokes connecting outer to inner
    for i in range(5):
        adj[i].append(i + 5)
        adj[i + 5].append(i)
        
    # Inner star connections
    for i in range(5):
        # i + 5 is connected to (i + 2)%5 + 5 and (i - 2)%5 + 5
        adj[i + 5].append(((i + 2) % 5) + 5)
        adj[i + 5].append(((i - 2) % 5) + 5)
        
    # Format and save to petersen.txt
    lines = []
    for i in range(10):
        # Sort neighbors for consistency
        neighbors = sorted(list(set(adj[i])))
        neighbors_str = " ".join(map(str, neighbors))
        lines.append(f"{vertices[i][0]:.3f} {vertices[i][1]:.3f} 1.0 [{neighbors_str}]")
        
    with open("petersen.txt", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("petersen.txt generated successfully!")

if __name__ == "__main__":
    generate_petersen()
