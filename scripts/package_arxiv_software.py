#!/usr/bin/env python3
"""Create separate, deterministic candidate source archives from exact Git objects.

No build caches, unpublished manuscript sources, historical review notes,
web data or third-party publication PDFs are included. Data licence review
is a separate release gate. The computational source archive includes
the checked-in numerical model/census inputs and the authors' confirmed
original graphical inputs. Other binary inputs remain subject to review.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import zipfile


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


COMMON = {"LICENSE", "THIRD-PARTY.md", "README.md", "CITATION.cff"}
REQUIRED_CERTIFICATE = "checks/section8_binary_negative_certificate.txt.gz"
# Original project artwork, provenance confirmed by Jan Hubička.
APPROVED_GRAPHICAL_INPUTS = {
    "eppa-tester/data/base_figures/clebsch.pdf",
    "eppa-tester/data/base_figures/fourgrid.pdf",
    "eppa-tester/data/base_figures/icosahedron.pdf",
    "eppa-tester/data/base_figures/schafli.svg",
}
RELEASE_DOCS = {
    "docs/arxiv-catalogue-packaging.md", "docs/arxiv-release-checklist.md",
    "docs/arxiv-marker-crosswalk.md", "docs/arxiv-pre-review-markers.txt",
    "docs/arxiv-strict-audit-evidence.json", "docs/arxiv-release-provenance-evidence.json",
    "docs/arxiv-ancillary-candidate-evidence.json", "docs/arxiv-catalogue-producers.md",
    "docs/arxiv-catalogue-producer-provenance.json", "docs/arxiv-computation-reproduction.md",
    "docs/arxiv-corrected-software-evidence.json", "docs/arxiv-graphical-input-attribution.json",
}
LEAN_ROOT = {"EPPAIII.lean", "CheckAxioms.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
TEXT = {".py", ".sh", ".lean", ".cpp", ".cc", ".c", ".h", ".hpp", ".json", ".jsonl",
        ".csv", ".tsv", ".g6", ".txt", ".md", ".toml", ".yml", ".yaml", ".gap", ".gp"}


def groups(path):
    p = PurePosixPath(path)
    suffix = p.suffix.lower()
    if path in COMMON or path in {"CITATION.cff"}:
        return {"lean", "computation"}
    if path in LEAN_ROOT or (path.startswith("EPPAIII/") and suffix == ".lean"):
        return {"lean"}
    if path == REQUIRED_CERTIFICATE or (path.startswith("checks/") and suffix in TEXT):
        return {"lean", "computation"}
    if path.startswith("scripts/") and suffix in {".py", ".sh", ".lean", ".json"}:
        # Website deployment assets/scripts are not needed for this archive.
        if p.name in {"eppa_site_storage.py", "prepare_eppa_mascot.py"}:
            return set()
        return {"lean", "computation"}
    if path.startswith("docs/wiki/") and suffix == ".md":
        return {"lean", "computation"}
    if path in RELEASE_DOCS:
        return {"lean", "computation"}
    if path in APPROVED_GRAPHICAL_INPUTS:
        return {"computation"}
    if path.startswith("eppa-tester/") and (
        suffix in TEXT or p.name in {"Makefile", "LICENSE", "NOTICE", "COPYING"}
    ):
        return {"computation"}
    return set()


def member(name, mode="100644"):
    z = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    z.compress_type = zipfile.ZIP_DEFLATED
    z.create_system = 3
    z.external_attr = int(mode, 8) << 16
    return z


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("outdir", type=Path)
    p.add_argument("--commit", default="HEAD")
    a = p.parse_args()
    rev = git(a.checkout, "rev-parse", "--verify", a.commit + "^{commit}").decode().strip()
    tree = git(a.checkout, "ls-tree", "-r", "-z", rev)
    members = {"lean": [], "computation": []}
    excluded = []
    for row in tree.split(b"\0"):
        if not row:
            continue
        metadata, raw_path = row.split(b"\t", 1)
        mode, kind, blob = metadata.decode().split()
        path = raw_path.decode("utf-8")
        g = groups(path)
        if g:
            if kind != "blob" or mode not in {"100644", "100755"}:
                raise ValueError("unexpected selected file type: " + path)
            for k in g:
                members[k].append((path, mode, blob))
        elif path.startswith(("checks/", "eppa-tester/")):
            excluded.append(path)
    if not (LEAN_ROOT | COMMON | {REQUIRED_CERTIFICATE}) <= {x[0] for x in members["lean"]}:
        raise ValueError("missing essential Lean archive source")
    if not (COMMON | APPROVED_GRAPHICAL_INPUTS | {REQUIRED_CERTIFICATE, "eppa-tester/Makefile", "eppa-tester/eppa.cpp", "eppa-tester/eppa_transversal.cpp",
                      "checks/primitive_figure_panels.json", "checks/section9_rebuild.cpp",
                      "eppa-tester/data/rank3/small_rank3_graphs.csv",
                      "eppa-tester/schlafli.txt"}) <= {x[0] for x in members["computation"]}:
        raise ValueError("missing essential computation archive source")
    a.outdir.mkdir(parents=True, exist_ok=True)
    results = {}
    for k in members:
        target = a.outdir / f"eppa-{k}-source.zip"
        if target.exists():
            raise ValueError("refusing to replace " + str(target))
        inventory = []
        with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED) as z:
            for path, mode, blob in sorted(members[k]):
                raw = git(a.checkout, "cat-file", "blob", blob)
                z.writestr(member(path, mode), raw)
                inventory.append({"path": path, "git_blob": blob, "bytes": len(raw), "sha256": digest(raw)})
            instructions = (
                "EPPA III pre-review source archive\n"
                f"Repository revision: {rev}\n"
                "Original software: Apache-2.0. Preserve all third-party licences and attribution.\n"
                "For the full strict release audit, clone the exact revision into a clean Git checkout.\n"
                "The Lean archive itself supports lake exe cache get, lake build EPPAIII,\n"
                "and lake env lean CheckAxioms.lean. Do not run lake update.\n"
                "The independent solver code and graph inputs are in the computation archive.\n"
                "The exact compressed Section 8 finite certificate is included.\n"
                "The original project graphical inputs (including Sofia's fourgrid drawing)\n"
                "are included in the computation archive; final Clebsch and icosahedron panels are solver-generated. See the attribution record.\n"
                "The manuscript and ancillary catalogue are independent of these source archives.\n"
            ).encode("utf-8")
            z.writestr(member("README-ARCHIVE.txt"), instructions)
            z.writestr(member("archive-inventory.json"), (json.dumps({
                "schema": "eppa-software-source-v1", "repository_revision": rev, "archive": k,
                "files": inventory, "excluded_computation_paths": excluded,
                "licence_review": "Candidate; original graphical input authorship confirmed. Preserve upstream licences and attribution."
            }, indent=2) + "\n").encode())
        with zipfile.ZipFile(target) as z:
            if z.testzip() is not None:
                raise ValueError("archive CRC failure")
            for e in inventory:
                if digest(z.read(e["path"])) != e["sha256"]:
                    raise ValueError("archive member mismatch: " + e["path"])
        h = digest(target.read_bytes())
        target.with_name(target.name + ".sha256").write_text(f"{h}  {target.name}\n", encoding="ascii")
        results[k] = {"files": len(inventory), "bytes": target.stat().st_size, "sha256": h}
        print(k, json.dumps(results[k]), flush=True)
    (a.outdir / "software-packaging.json").write_text(json.dumps({
        "revision": rev, "archives": results, "excluded_computation_paths": excluded
    }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
