#!/usr/bin/env python3
"""Build schlafli.txt from the 2_{21} polytope SVG projection in data/base_figures/schafli.svg."""
import math
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def generate_schlafli(svg_path=None, out_path=None):
    svg_path = Path(svg_path) if svg_path else ROOT / "data" / "base_figures" / "schafli.svg"
    out_path = Path(out_path) if out_path else ROOT / "schlafli.txt"

    tree = ET.parse(svg_path)
    root = tree.getroot()
    ns = {"svg": "http://www.w3.org/2000/svg"}

    v_pos = []
    for circle in root.findall(".//svg:circle", ns):
        v_pos.append((float(circle.get("cx")), float(circle.get("cy"))))

    all_vertices = [{"pos": v_pos[i], "neighbors": set()} for i in range(24)]
    center_pos = v_pos[24]
    for _ in range(3):
        all_vertices.append({"pos": center_pos, "neighbors": set()})

    coord_to_idx = {pos: i for i, pos in enumerate(v_pos)}

    def find_closest(p):
        for v in v_pos:
            if abs(p[0] - v[0]) < 1 and abs(p[1] - v[1]) < 1:
                return v
        return p

    outer_to_center = set()
    for line in root.findall(".//svg:line", ns):
        p1 = (float(line.get("x1")), float(line.get("y1")))
        p2 = (float(line.get("x2")), float(line.get("y2")))
        u_idx = coord_to_idx[find_closest(p1)]
        v_idx = coord_to_idx[find_closest(p2)]
        if u_idx < 24 and v_idx < 24:
            if u_idx != v_idx:
                all_vertices[u_idx]["neighbors"].add(v_idx)
                all_vertices[v_idx]["neighbors"].add(u_idx)
        elif u_idx == 24:
            outer_to_center.add(v_idx)
        elif v_idx == 24:
            outer_to_center.add(u_idx)

    print(f"Outer vertices with center connections: {len(outer_to_center)}")

    outer_meta = []
    for i in range(24):
        dx = all_vertices[i]["pos"][0] - center_pos[0]
        dy = all_vertices[i]["pos"][1] - center_pos[1]
        outer_meta.append({"idx": i, "angle": math.atan2(dy, dx), "dist": math.hypot(dx, dy)})
    outer_meta.sort(key=lambda x: (round(x["dist"], 1), x["angle"]))

    for ring in (outer_meta[:12], outer_meta[12:]):
        for i, m in enumerate(ring):
            u = m["idx"]
            c1 = 24 + (i % 3)
            c2 = 24 + ((i + 1) % 3)
            all_vertices[u]["neighbors"].update((c1, c2))
            all_vertices[c1]["neighbors"].add(u)
            all_vertices[c2]["neighbors"].add(u)

    degrees = [len(v["neighbors"]) for v in all_vertices]
    print(f"Degrees: {degrees}")

    with open(out_path, "w", encoding="utf-8") as f:
        for i, v in enumerate(all_vertices):
            ns_upper = sorted(n for n in v["neighbors"] if n > i)
            ns_str = " ".join(map(str, ns_upper))
            f.write(f"{v['pos'][0]:.3f} {v['pos'][1]:.3f} [{ns_str}]\n")


if __name__ == "__main__":
    generate_schlafli()

