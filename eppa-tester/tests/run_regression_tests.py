#!/usr/bin/env python3
"""Comprehensive adversarial + paper-baseline + alltrans regression suite."""
from __future__ import annotations

import glob
import json
import os
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import classify_eppa_witness as cew
import get_gens

REF_SOFIA_EPPA = Path("/home/jan/overleaf/sofia/eppa-tester")
REF_SOFIA_PICS = Path("/home/jan/overleaf/sofia/Pictures")


def run(cmd, cwd=ROOT, env=None):
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    proc = subprocess.run(cmd, cwd=cwd, env=merged_env, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(map(str, cmd))}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def read_svg_graph(svg_path: Path) -> tuple[int, set[tuple[int, int]], set[int], set[tuple[int, int]]]:
    """Reconstruct (n_verts, all_edges, highlighted_verts, highlighted_edges) from solver SVG."""
    root = ET.fromstring(svg_path.read_text(encoding="utf-8"))
    ns = {"svg": "http://www.w3.org/2000/svg"}

    centers: list[tuple[float, float]] = []
    highlighted: set[int] = set()
    for circle in root.findall(".//svg:circle", ns):
        cx = round(float(circle.get("cx")), 3)
        cy = round(float(circle.get("cy")), 3)
        fill = (circle.get("fill") or "").lower()
        stroke = (circle.get("stroke") or "").lower()
        is_hi = (fill == "black") or (stroke == "black") or (
            fill.startswith("hsl(") and "35%)" in fill
        ) or (
            stroke.startswith("hsl(") and "35%)" in stroke
        )
        idx = len(centers)
        centers.append((cx, cy))
        if is_hi:
            highlighted.add(idx)

    # Note: concentric circles at center share (cx, cy); match endpoints within radius tolerance.
    # For structural comparison across SVGs, check counts of circles and lines by color.
    all_lines = root.findall(".//svg:line", ns)
    gray_lines = sum(1 for ln in all_lines if ln.get("stroke") == "#D3D3D3")
    black_lines = sum(1 for ln in all_lines if ln.get("stroke") == "black")
    red_lines = sum(1 for ln in all_lines if ln.get("stroke") == "red")
    return len(centers), {(gray_lines, black_lines, red_lines)}, highlighted, set()


def test_cpp_adversarial_unit():
    print("[1/6] Running C++ adversarial unit tests (eppa_common.h)...")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "test_eppa_common"
        run(["g++", "-O2", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pedantic",
             str(ROOT / "tests" / "test_eppa_common.cpp"), "-o", str(exe)])
        proc = run([str(exe)])
        print(" ", proc.stdout.strip())


def test_cli_edge_cases():
    print("[2/6] Testing CLI edge cases (--format g6, asymmetric Frucht graph, fixing n-1)...")
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)

        # 1. --format g6 on Petersen ('IheA@GUAo') agrees with petersen.txt
        p_g6 = tmp_path / "pet.g6"
        p_g6.write_text("IheA@GUAo\n", encoding="utf-8")
        run([str(ROOT / "eppa"), "--format", "g6", "--half", "--best", "1",
             "--base", str(tmp_path / "petg6"), str(p_g6)])
        metas = sorted(tmp_path.glob("petg6_subgraph_*_v001.txt"))
        assert len(metas) == 2, f"Expected 2 Petersen maximal subgraphs, got {len(metas)}"
        for m in metas:
            H, Gs = cew.parse_solver_metadata_txt(m)
            assert Gs and cew.classify_pair(H, Gs[0]), f"Unclassified Petersen g6 pair in {m}"

        # 2. Frucht graph (12 vertices, asymmetric, trivial automorphism group '[]')
        F = nx.frucht_graph()
        fg_txt = tmp_path / "frucht.txt"
        with fg_txt.open("w", encoding="utf-8") as fh:
            for u in range(len(F)):
                nbrs = " ".join(map(str, sorted(F.neighbors(u))))
                fh.write(f"{100.0 + u:.1f} 100.0 1.0 [{nbrs}]\n")
        fg_gens = tmp_path / "frucht_gens.txt"
        get_gens.generate_generators(str(fg_txt), str(fg_gens))
        assert fg_gens.read_text(encoding="utf-8").strip() == "[]"
        proc = run([str(ROOT / "eppa"), "--format", "new", "--half", "--best", "1",
                    "--base", str(tmp_path / "frucht"), str(fg_txt), str(fg_gens)])
        assert "Automorphism group: non-transitive" in proc.stderr

        # 3. Graph where vertex n-1 is fixed by all generators (path P_3 + isolated vertex 3: K_2 + 2K_1?
        # Wait: P_3 with vertex 3 isolated, aut swaps 0 and 2, fixes 1 and 3 -> max index in cycles is 2 < 3!)
        p3_iso = tmp_path / "p3iso.txt"
        p3_iso.write_text("0 0 [1]\n10 0 [0 2]\n20 0 [1]\n30 0 []\n", encoding="utf-8")
        p3_gens = tmp_path / "p3iso_gens.txt"
        p3_gens.write_text("[(0,2)]", encoding="utf-8")
        run([str(ROOT / "eppa"), "--format", "new", "--best", "1",
             "--base", str(tmp_path / "p3iso"), str(p3_iso), str(p3_gens)])


def test_solver_agreement():
    print("[3/6] Testing agreement between eppa and eppa_transversal...")
    graphs = [
        ("wagner", ROOT / "wagner.txt"),
        ("g8-002", ROOT / "g8-002.txt"),
        ("petersen", ROOT / "petersen.txt"),
        ("c5-1", ROOT / "c5-1.txt"),
        ("c5-2", ROOT / "c5-2.txt"),
        ("c5-3", ROOT / "c5-3.txt"),
        ("taylor-double", ROOT / "taylor-double.txt"),
        ("g10-004_comp", ROOT / "g10-004_comp.txt"),
        ("g10-004-pretty", ROOT / "g10-004-pretty.txt"),
        ("johnson-petersen", ROOT / "johnson-petersen.txt"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        for name, txt in graphs:
            gens = tmp_path / f"{name}_gens.txt"
            get_gens.generate_generators(str(txt), str(gens))
            run([str(ROOT / "eppa"), "--format", "new", "--half", "--best", "1",
                 "--base", str(tmp_path / f"{name}_orig"), str(txt), str(gens)])
            run([str(ROOT / "eppa_transversal"), "--format", "new", "--half", "--best", "1",
                 "--base", str(tmp_path / f"{name}_trans"), str(txt), str(gens)])
            orig_metas = sorted(tmp_path.glob(f"{name}_orig_subgraph_*_v001.txt"))
            trans_metas = sorted(tmp_path.glob(f"{name}_trans_subgraph_*_v001.txt"))
            assert len(orig_metas) == len(trans_metas) > 0, (
                f"{name}: orig={len(orig_metas)} vs trans={len(trans_metas)}"
            )
            orig_gs = [cew.parse_solver_metadata_txt(m)[1][0] for m in orig_metas]
            trans_gs = [cew.parse_solver_metadata_txt(m)[1][0] for m in trans_metas]
            used = set()
            for go in orig_gs:
                match = next((j for j, gt in enumerate(trans_gs) if j not in used and cew.check_iso(go, gt)), None)
                assert match is not None, f"{name}: subgraph class mismatch between eppa and eppa_transversal"
                used.add(match)

        # Also check Clebsch and Icosahedron PDF inputs against both solvers
        for pdf_name in ("clebsch", "icosahedron"):
            pdf_file = ROOT / "data" / "base_figures" / f"{pdf_name}.pdf"
            parsed = tmp_path / f"{pdf_name}_parsed.txt"
            proc = run(["python3", str(ROOT / "parse_pdf_graph.py"), str(pdf_file), "1"])
            parsed.write_text(proc.stdout, encoding="utf-8")
            gens = tmp_path / f"{pdf_name}_gens.txt"
            get_gens.generate_generators(str(parsed), str(gens))
            run([str(ROOT / "eppa"), "--format", "new", "--half", "--best", "1",
                 "--base", str(tmp_path / f"{pdf_name}_orig"), str(parsed), str(gens)])
            run([str(ROOT / "eppa_transversal"), "--format", "new", "--half", "--best", "1",
                 "--base", str(tmp_path / f"{pdf_name}_trans"), str(parsed), str(gens)])
            orig_metas = sorted(tmp_path.glob(f"{pdf_name}_orig_subgraph_*_v001.txt"))
            trans_metas = sorted(tmp_path.glob(f"{pdf_name}_trans_subgraph_*_v001.txt"))
            assert len(orig_metas) == len(trans_metas) > 0
            orig_gs = [cew.parse_solver_metadata_txt(m)[1][0] for m in orig_metas]
            trans_gs = [cew.parse_solver_metadata_txt(m)[1][0] for m in trans_metas]
            used = set()
            for go in orig_gs:
                match = next((j for j, gt in enumerate(trans_gs) if j not in used and cew.check_iso(go, gt)), None)
                assert match is not None, f"{pdf_name}: solver mismatch"
                used.add(match)


def test_paper_figures_and_schlafli():
    print("[4/6] Running cp-all.sh --svg-only and verifying all paper figures + Schlaefli...")
    with tempfile.TemporaryDirectory() as tmp_pics:
        run([str(ROOT / "cp-all.sh"), "--svg-only"], env={"PICTURES_DIR": tmp_pics})
        pics_dir = Path(tmp_pics)

        expected_svgs = [
            "uhgraphs-1.svg", "uhgraphs-2.svg", "uhgraphs-3.svg", "taylor_double.svg",
            "wagner.svg", "c5-1.svg", "c5-2.svg", "c5-3.svg",
            "r3-1.svg", "r3-2.svg", "r3-3.svg", "r3-4.svg", "r3-5.svg",
            "petersen-1.svg", "petersen-2.svg",
            "g10-1.svg", "g10-2.svg", "g10-3.svg", "g10-comp-1.svg", "g10-comp-2.svg", "g10-comp-3.svg",
            "g8-002.svg",
            "icosahedron-1.svg", "icosahedron-2.svg", "icosahedron-3.svg", "icosahedron-4.svg",
            "clebsch-1.svg", "clebsch-2.svg", "clebsch-3.svg", "clebsch-4.svg", "clebsch-5.svg",
            *[f"johnson-{i}.svg" for i in range(1, 11)],
            *[f"schlafli-{i}.svg" for i in range(1, 15)],
            "schlafli-failure-1.svg",
        ]
        for fname in expected_svgs:
            assert (pics_dir / fname).is_file(), f"Missing generated SVG: {fname}"

        # Compare generated SVGs with reference SVGs in /home/jan/overleaf/sofia/Pictures if available
        if REF_SOFIA_PICS.is_dir():
            for fname in expected_svgs:
                ref_svg = REF_SOFIA_PICS / fname
                if not ref_svg.is_file():
                    continue
                new_sig = read_svg_graph(pics_dir / fname)
                ref_sig = read_svg_graph(ref_svg)
                assert new_sig[0] == ref_sig[0] and new_sig[1] == ref_sig[1] and len(new_sig[2]) == len(ref_sig[2]), (
                    f"SVG structural mismatch for {fname}: new={new_sig[:2]}({len(new_sig[2])}) vs ref={ref_sig[:2]}({len(ref_sig[2])})"
                )

        # Verify Schlaefli exact invariants (14 maximal EPPA classes + 2 minimal strict forbidden subgraphs)
        sch_metas = sorted(ROOT.glob("schlafli_orig_subgraph_*_v001.txt"))
        assert len(sch_metas) == 14, f"Expected 14 Schlaefli maximal subgraphs, got {len(sch_metas)}"
        templates = cew.load_templates()["Schlaefli"]
        sch_gs = [cew.parse_solver_metadata_txt(m)[1][0] for m in sch_metas]
        assert sorted(len(g) for g in sch_gs) == [14] * 7 + [15] * 5 + [16] * 2
        matched_t = set()
        for gs in sch_gs:
            H_sch = cew.schlaefli_graph()
            assert cew.classify_pair(H_sch, gs), "Schlaefli subgraph failed Theorem 1.2 classification"
            idx = next((j for j, t in enumerate(templates) if j not in matched_t and cew.check_iso(gs, t)), None)
            assert idx is not None, "Schlaefli subgraph did not match classification_templates.json"
            matched_t.add(idx)

        sch_fails = sorted(ROOT.glob("schlafli_orig_failure_*_v001.txt"))
        assert len(sch_fails) == 2, f"Expected 2 Schlaefli minimal failure classes, got {len(sch_fails)}"
        fail_records = [p.read_text(encoding="utf-8") for p in sch_fails]
        assert "Vertices: 6\nEdges: 14\n" in fail_records[0]
        assert "ForbiddenEmbeddings: 2160\nForbiddenFailed: 2160\nIsStrictForbidden: true" in fail_records[0]
        assert "Vertices: 10\nEdges: 26\n" in fail_records[1]
        assert "ForbiddenEmbeddings: 4320\nForbiddenFailed: 4320\nIsStrictForbidden: true" in fail_records[1]

        # Also classify every generated metadata file from cp-all.sh!
        for base in [
            "taylor-double_orig", "wagner_orig", "c5-1_orig", "c5-2_orig", "c5-3_orig",
            "r3_1_orig", "r3_2_orig", "r3_4_orig", "r3_5_orig",
            "petersen_orig", "g10-004-pretty_orig", "g10-004_comp_orig", "g8-002_orig",
            "icosahedron", "clebsch", "johnson-petersen_orig", "schlafli_orig",
        ]:
            metas = sorted(ROOT.glob(f"{base}_subgraph_*_v001.txt"))
            assert metas, f"No metadata emitted for {base}"
            for m in metas:
                H, Gs = cew.parse_solver_metadata_txt(m)
                assert Gs and cew.classify_pair(H, Gs[0]), f"Unclassified pair in {m.name}"
                if REF_SOFIA_EPPA.is_dir():
                    ref_m = REF_SOFIA_EPPA / m.name
                    if ref_m.is_file():
                        ref_H, ref_Gs = cew.parse_solver_metadata_txt(ref_m)
                        assert cew.check_iso(H, ref_H), f"Host mismatch vs reference on {m.name}"
                        assert cew.check_iso(Gs[0], ref_Gs[0]), f"Subgraph mismatch vs reference on {m.name}"

    # Clean solver scratch files created by cp-all.sh in ROOT
    for pattern in [
        "*_parsed.txt", "*_gens.txt", "*_time.err",
        "*_subgraph_*.svg", "*_subgraph_*.txt",
        "*_failure_*.svg", "*_failure_*.txt",
        "uhgraphs-*.svg",
    ]:
        for p in ROOT.glob(pattern):
            p.unlink(missing_ok=True)


def test_alltrans_subset():
    print("[5/6] Running alltrans catalogue subset regression (orders 4-15 + order 12 disconnected)...")
    run(["python3", str(ROOT / "run_alltrans_catalogue.py"), "--orders", "4-15", "--backend", "bliss"])
    run(["python3", str(ROOT / "run_alltrans_catalogue.py"), "--orders", "12", "--include-disconnected", "--backend", "bliss"])


def test_alltrans_schlafli():
    print("[6/6] Running alltrans order-27 Schlaefli catalogue check...")
    alltrans27 = ROOT / "data" / "alltrans" / "alltrans27.g6"
    sch_g6 = None
    sch = cew.schlaefli_graph()
    for line in alltrans27.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        G = cew.normalise(nx.from_graph6_bytes(s.encode("ascii")))
        if G.number_of_edges() == 135 and cew.check_iso(G, nx.complement(sch)):
            sch_g6 = s
            break
    assert sch_g6 is not None, "Could not locate complement-Schlaefli in alltrans27.g6"
    run(["python3", str(ROOT / "run_alltrans_catalogue.py"), "--orders", "27", "--backend", "bliss",
         "--filter-g6", sch_g6, "--include-complements"])


def main():
    test_cpp_adversarial_unit()
    test_cli_edge_cases()
    test_solver_agreement()
    test_paper_figures_and_schlafli()
    test_alltrans_subset()
    test_alltrans_schlafli()
    print("\nALL REGRESSION TESTS PASSED.")


if __name__ == "__main__":
    main()

