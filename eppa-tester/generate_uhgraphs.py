#!/usr/bin/env python3
"""Generate the three finite homogeneous-graph panels (C_5, R_3, 4K_4)."""
import math


def write_svg(coords, edges, filename):
    """Write a graph SVG matching the stroke and radius styling of eppa.cpp."""
    xs = [x for x, _ in coords]
    ys = [y for _, y in coords]
    min_x, max_x = min(xs), max(xs)
    min_y, max_y = min(ys), max(ys)
    width = max_x - min_x + 40.0
    height = max_y - min_y + 40.0

    def tx(x):
        return f"{x - min_x + 20.0:.6g}"

    def ty(y):
        return f"{y - min_y + 20.0:.6g}"

    lines = [
        f'<svg width="{width:.6g}" height="{height:.6g}" xmlns="http://www.w3.org/2000/svg">'
    ]
    for u, v in edges:
        x1, y1 = coords[u]
        x2, y2 = coords[v]
        lines.append(
            f'  <line x1="{tx(x1)}" y1="{ty(y1)}" x2="{tx(x2)}" y2="{ty(y2)}" '
            'stroke="black" stroke-width="1.0" />'
        )
    for x, y in coords:
        lines.append(
            f'  <circle cx="{tx(x)}" cy="{ty(y)}" r="3.0" fill="black" />'
        )
    lines.append("</svg>")
    with open(filename, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"Generated {filename} ({width:.6g}x{height:.6g})")


def generate_c5(filename="uhgraphs-1.svg"):
    r = 45.0
    coords = []
    for k in range(5):
        ang = -math.pi / 2.0 + 2.0 * math.pi * k / 5.0
        coords.append((100.0 + r * math.cos(ang), 100.0 + r * math.sin(ang)))
    edges = [(k, (k + 1) % 5) for k in range(5)]
    write_svg(coords, edges, filename)


def generate_r3(filename="uhgraphs-2.svg"):
    S = 40.0
    d = 8.0
    cx, cy = -8.0, -8.0
    coords = []
    grid = []
    for row in range(3):
        for col in range(3):
            x0 = 100.0 + (col - 1) * S
            y0 = 100.0 + (row - 1) * S
            if (col, row) == (1, 0):
                p = (x0, y0 + d)
            elif (col, row) == (1, 2):
                p = (x0, y0 - d)
            elif (col, row) == (0, 1):
                p = (x0 + d, y0)
            elif (col, row) == (2, 1):
                p = (x0 - d, y0)
            elif (col, row) == (1, 1):
                p = (100.0 + cx, 100.0 + cy)
            else:
                p = (x0, y0)
            coords.append(p)
            grid.append((col, row))

    edges = [
        (i, j)
        for i in range(9)
        for j in range(i + 1, 9)
        if grid[i][0] == grid[j][0] or grid[i][1] == grid[j][1]
    ]
    write_svg(coords, edges, filename)


def generate_4k4(filename="uhgraphs-3.svg"):
    centers = [(70.0, 100.0), (100.0, 70.0), (130.0, 100.0), (100.0, 130.0)]
    rc = 16.0
    coords = []
    edges = []
    for bi, (cx, cy) in enumerate(centers):
        base = bi * 4
        coords.extend([
            (cx - rc, cy),
            (cx, cy - rc),
            (cx + rc, cy),
            (cx, cy + rc),
        ])
        for i in range(4):
            for j in range(i + 1, 4):
                edges.append((base + i, base + j))
    write_svg(coords, edges, filename)


if __name__ == "__main__":
    generate_c5()
    generate_r3()
    generate_4k4()

