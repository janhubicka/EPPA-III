#!/usr/bin/env python3
"""Extract a graph with 2D coordinates from a vector PDF page via pdftocairo."""
import math
import re
import subprocess
import sys
import xml.etree.ElementTree as ET


def parse_transform(transform_str):
    if not transform_str:
        return lambda x, y: (x, y)
    match = re.search(r"matrix\(([^)]+)\)", transform_str)
    if match:
        a, b, c, d, e, f = map(float, match.group(1).split(","))
        return lambda x, y: (a * x + c * y + e, b * x + d * y + f)
    return lambda x, y: (x, y)


def get_points_from_d(d):
    return list(map(float, re.findall(r"[-+]?\d*\.\d+|\d+", d)))


def get_center(points):
    if not points:
        return None
    xs = points[0::2]
    ys = points[1::2]
    return (sum(xs) / len(xs), sum(ys) / len(ys))


def parse_svg(svg_content):
    root = ET.fromstring(svg_content)
    for el in root.iter():
        if "}" in el.tag:
            el.tag = el.tag.split("}", 1)[1]

    vertices = []
    edges = []

    def process_element(el, _current_transform):
        transform_str = el.get("transform")
        local_transform = parse_transform(transform_str)

        if el.tag == "path":
            d = el.get("d")
            fill = el.get("fill", "none").lower()
            stroke = el.get("stroke", "none").lower()
            points = get_points_from_d(d)
            if not points:
                return

            if fill != "none" and "c" in d.lower():
                center = get_center(points)
                tx, ty = local_transform(center[0], center[1])
                vertices.append({"x": tx, "y": ty})
            elif stroke != "none":
                transformed_points = []
                for i in range(0, len(points), 2):
                    px, py = local_transform(points[i], points[i + 1])
                    transformed_points.append((px, py))
                if len(transformed_points) >= 2:
                    edges.append({"points": transformed_points})

        for child in el:
            process_element(child, local_transform)

    process_element(root, lambda x, y: (x, y))
    return vertices, edges


def main():
    if len(sys.argv) < 3:
        print("Usage: python3 parse_pdf_graph.py <pdf_file> <page_number>", file=sys.stderr)
        sys.exit(1)

    pdf_file = sys.argv[1]
    page_num = sys.argv[2]

    try:
        svg_content = subprocess.check_output(
            ["pdftocairo", "-svg", "-f", page_num, "-l", page_num, pdf_file, "-"],
            stderr=subprocess.STDOUT,
        )
    except subprocess.CalledProcessError as e:
        print(f"Error converting PDF: {e.output.decode()}", file=sys.stderr)
        sys.exit(1)

    vertices, raw_edges = parse_svg(svg_content)

    unique_vertices = []
    for v in vertices:
        if not any(math.hypot(v["x"] - uv["x"], v["y"] - uv["y"]) < 1.0 for uv in unique_vertices):
            unique_vertices.append(v)

    graph_edges = []
    for e in raw_edges:
        for i in range(len(e["points"]) - 1):
            p_start = e["points"][i]
            p_end = e["points"][i + 1]
            start_idx = -1
            end_idx = -1
            for j, v in enumerate(unique_vertices):
                if math.hypot(p_start[0] - v["x"], p_start[1] - v["y"]) < 4.0:
                    start_idx = j
                if math.hypot(p_end[0] - v["x"], p_end[1] - v["y"]) < 4.0:
                    end_idx = j
            if start_idx != -1 and end_idx != -1 and start_idx != end_idx:
                v1, v2 = min(start_idx, end_idx), max(start_idx, end_idx)
                graph_edges.append((v1, v2))

    unique_edges = set(graph_edges)
    adj = {i: [] for i in range(len(unique_vertices))}
    for v1, v2 in unique_edges:
        adj[v1].append(v2)
        adj[v2].append(v1)

    new_vertices = []
    old_to_new = {}
    for i, v in enumerate(unique_vertices):
        if len(adj[i]) > 0:
            old_to_new[i] = len(new_vertices)
            new_vertices.append(v)

    for i, v in enumerate(new_vertices):
        orig_idx = [k for k, val in old_to_new.items() if val == i][0]
        targets = []
        for neighbor_orig in adj[orig_idx]:
            if neighbor_orig in old_to_new:
                new_neighbor = old_to_new[neighbor_orig]
                if new_neighbor > i:
                    targets.append(new_neighbor)
        targets.sort()
        neighbor_str = " ".join(map(str, targets))
        print(f"{v['x']:.2f} {v['y']:.2f} [{neighbor_str}]")


if __name__ == "__main__":
    main()

