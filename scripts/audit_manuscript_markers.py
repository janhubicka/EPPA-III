#!/usr/bin/env python3
"""Resolve every pre-review manuscript margin marker against the audited sources.

The input inventory records locations only, not private manuscript text.
This checks exact blobs and declaration names; it does not establish
mathematical equivalence between the paper and Lean theorem statements.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from check_project_axiom_inventory import check_inventory


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def parse_manifest(path):
    sha = rev = None
    items = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("# SHA256 "):
            sha = line.split()[-1]
        elif line.startswith("# Certified source "):
            rev = line.split()[-1]
        elif line and not line.startswith("#"):
            module, markers = line.split(":")
            if not re.fullmatch(r"[A-Za-z0-9_/]+", module):
                raise ValueError("bad module: " + module)
            for s in markers.split(","):
                m = re.fullmatch(r"(\d+)([VRP])@(\d+)", s)
                if m is None:
                    raise ValueError("bad marker: " + s)
                items.append(("EPPAIII/" + module + ".lean", int(m[1]), m[2], int(m[3])))
    if not sha or not rev or not items:
        raise ValueError("incomplete marker manifest")
    if len(items) != len(set(items)):
        raise ValueError("duplicate marker location")
    return sha, rev, items


def manuscript_markers(raw):
    pat = re.compile(r"\\lean(verified|interface|partial)at\{([^{}]+)\}\{(\d+)\}")
    kinds = {"verified": "V", "interface": "R", "partial": "P"}
    result = []
    for i, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        # The current source uses line comments for inactive annotations.
        # Fail closed if the optional manuscript digest no longer matches.
        if line.lstrip().startswith("%"):
            continue
        for m in pat.finditer(line):
            result.append((m[2], int(m[3]), kinds[m[1]], i))
    return result


def run(a):
    texhash, proof, items = parse_manifest(a.markers)
    if a.manuscript:
        raw = a.manuscript.read_bytes()
        if hashlib.sha256(raw).hexdigest() != texhash:
            raise ValueError("manuscript changed: regenerate and review its marker inventory")
        if Counter(manuscript_markers(raw)) != Counter(items):
            raise ValueError("manuscript marker inventory mismatch")
    rev = git(a.checkout, "rev-parse", "--verify", a.audit_commit + "^{commit}").decode().strip()
    source = git(a.checkout, "rev-parse", "--verify", proof + "^{commit}").decode().strip()
    inventory = None
    if a.inventory:
        inventory = check_inventory(a.inventory.read_text(encoding="utf-8"))
    files = {}
    records = []
    declpat = re.compile(
        r"^\s*(?:(?:public|private|protected|noncomputable|local|scoped)\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s({:\[⦃]+)"
    )
    for path, line, kind, texline in items:
        module = path.removesuffix(".lean").replace("/", ".")
        if path not in files:
            expected = git(a.checkout, "rev-parse", f"{source}:{path}").decode().strip()
            actual = git(a.checkout, "rev-parse", f"{rev}:{path}").decode().strip()
            if actual != expected:
                raise ValueError("marked proof file changed: " + path)
            files[path] = (actual, git(a.checkout, "show", f"{rev}:{path}").decode().splitlines())
        blob, source_lines = files[path]
        if not 1 <= line <= len(source_lines):
            raise ValueError(f"invalid source line {path}:{line}")
        match = declpat.match(source_lines[line-1])
        if match is None:
            raise ValueError(f"not a declaration at {path}:{line}: {source_lines[line-1]}")
        name = match[1].removeprefix("_root_.")
        resolved = None
        if inventory is not None:
            candidates = sorted(n for n in inventory.get(module, ())
                                if n == name or n.endswith("." + name))
            if len(candidates) != 1:
                raise ValueError(f"{module}:{name} resolves to {candidates}")
            resolved = candidates[0]
        records.append({"path": path, "blob": blob, "module": module, "line": line,
                        "declaration": name, "resolved": resolved, "marker": kind, "tex_line": texline})
    report = {"schema": "eppa-manuscript-marker-audit-v1", "manuscript_sha256": texhash,
              "certified_source": source, "audited_source": rev, "marker_count": len(records),
              "distinct_anchors": len(set((r["path"], r["line"]) for r in records)),
              "file_count": len(files), "marker_types": dict(Counter(r["marker"] for r in records)),
              "direct_inventory_checked": inventory is not None, "records": records}
    a.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("MARKER SOURCE CHECK PASSED:", len(records), "markers in", len(files), "files")
    print("Direct compiled inventory checked:", inventory is not None)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path, help="Git checkout containing certified and audited source commits")
    p.add_argument("--markers", type=Path,
                   default=Path(__file__).resolve().parents[1] / "docs/arxiv-pre-review-markers.txt")
    p.add_argument("--audit-commit", required=True)
    p.add_argument("--inventory", type=Path, help="complete project-axioms.log from exact audited commit")
    p.add_argument("--manuscript", type=Path, help="optional exact patched pre-review TeX")
    p.add_argument("--report", type=Path, required=True)
    run(p.parse_args())
