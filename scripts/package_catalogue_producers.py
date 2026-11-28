#!/usr/bin/env python3
"""Preserve exact historical EPPA catalogue producer sources and checkpoint metadata.

Use a Git repository containing the frozen catalogue commit, its baseline
producer revision, and the full history of the cited expansion checkpoint
commits. --fetch may obtain missing producer revisions from the same origin.
This archives provenance, not a fresh computation of the census.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import zipfile


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def show(root, rev, path):
    return git(root, "show", rev + ":" + path)


def ensure_revision(root, rev, fetch):
    require(re.fullmatch("[0-9a-f]{40}", rev) is not None, "non-exact revision")
    check = subprocess.run(["git", "-C", str(root), "cat-file", "-e", rev + "^{commit}"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if check.returncode:
        require(fetch, "missing revision " + rev)
        git(root, "fetch", "--no-tags", "--depth=1", "origin", rev)
    require(git(root, "rev-parse", rev + "^{commit}").decode().strip() == rev,
            "revision mismatch")


TEXT = {".py", ".cpp", ".cc", ".c", ".h", ".hpp", ".sh", ".json", ".md", ".txt", ".csv", ".tsv", ".g6"}
WORKFLOWS = {".github/workflows/eppa-catalogue.yml", ".github/workflows/eppa-expand-order.yml",
             ".github/workflows/eppa-publish-expansion.yml", ".github/workflows/eppa-tools.yml"}


def source_tree(root, rev):
    rows = git(root, "ls-tree", "-r", "-z", rev, "eppa-tester", ".github/workflows")
    out = []
    for row in rows.split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        mode, kind, blob = meta.decode().split()
        path = path.decode("utf-8")
        p = PurePosixPath(path)
        if path in WORKFLOWS or (path.startswith("eppa-tester/") and
                (p.suffix.lower() in TEXT or p.name in {"Makefile", "LICENSE", "NOTICE", "COPYING"})):
            # The census input is already preserved by its source DOI and
            # the exact catalogue records. Avoid copying large g6 files.
            if path.startswith("eppa-tester/data/alltrans/") and p.suffix == ".g6":
                continue
            require(kind == "blob" and mode in {"100644", "100755"}, "unsafe source entry " + path)
            out.append((path, mode, blob))
    out.sort()
    names = {p for p, _, _ in out}
    require({"eppa-tester/Makefile", "eppa-tester/eppa.cpp", "eppa-tester/eppa_common.h",
             "eppa-tester/build_eppa_catalogue.py", "eppa-tester/query_eppa_catalogue.py"} <= names,
            "missing essential producer source at " + rev)
    return out


def history(root, checkpoint, order, fetch):
    path = f"expansion/order{order}.json"
    rows = git(root, "log", "--full-history", "--format=%H%x09%s", checkpoint, "--", path).decode().splitlines()
    require(rows, f"missing checkpoint history for order {order}")
    result = []
    for line in rows:
        data_rev, subject = line.split("\t", 1)
        match = re.fullmatch(rf"Bounded EPPA census pass for order {order} from ([0-9a-f]{{40}})", subject)
        raw = show(root, data_rev, path)
        meta = json.loads(raw)
        require(meta["order"] == order, "checkpoint order mismatch")
        producer = match[1] if match else None
        if producer:
            ensure_revision(root, producer, fetch)
        result.append({"data_commit": data_rev, "producer_commit": producer,
                       "commit_subject": subject, "metadata_sha256": digest(raw),
                       "metadata": meta})
    require(result[-1]["metadata"].get("previous_complete") == 0,
            f"order {order}: earliest recovered checkpoint already reused results; fetch complete history")
    return result


def put(z, name, raw, mode="100644"):
    info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.compress_type = zipfile.ZIP_DEFLATED
    info.create_system = 3
    info.external_attr = int(mode, 8) << 16
    z.writestr(info, raw)


def jbytes(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--provenance", type=Path, default=Path(__file__).resolve().parents[1] /
                   "docs/arxiv-catalogue-producer-provenance.json")
    p.add_argument("--fetch", action="store_true")
    a = p.parse_args()
    record = json.loads(a.provenance.read_text())
    cat = record["catalogue_commit"]
    ensure_revision(a.checkout, cat, a.fetch)
    index_raw = show(a.checkout, cat, "catalogue/index.json")
    idx = json.loads(index_raw)
    baseline = record["baseline"]["index_source_commit"]
    require(idx["source_commit"] == baseline, "baseline source differs from index")
    ensure_revision(a.checkout, baseline, a.fetch)
    revisions = {baseline}
    all_passes = {}
    for order in record["expanded_orders"]:
        n = order["order"]
        e = next(x for x in idx["orders"] if x["order"] == n)
        checkpoint = order["data_commit"]
        ensure_revision(a.checkout, checkpoint, a.fetch)
        require(e["expansion_data_commit"] == checkpoint, "wrong checkpoint")
        raw = show(a.checkout, checkpoint, f"expansion/order{n}.json")
        meta = json.loads(raw)
        require(meta == order["metadata"] and meta["sha256"] == e["sha256"]
                and meta["hosts"] == e["hosts"] and meta["complete"], "final checkpoint mismatch")
        passes = history(a.checkout, checkpoint, n, a.fetch)
        require(passes[0]["metadata"] == meta, "latest checkpoint history mismatch")
        require(any(r["producer_commit"] for r in passes), "no recorded producer pass")
        all_passes[str(n)] = passes
        revisions.update(r["producer_commit"] for r in passes if r["producer_commit"])
        print(f"order {n}: {len(passes)} historical checkpoint(s), {len(set(r['producer_commit'] for r in passes if r['producer_commit']))} recorded source revision(s)")
    # Multiple request commits may have the same file tree. Keep one copy
    # of an identical source tree; preserve exact revision-to-tree mapping.
    trees = {}
    mapping = {}
    for rev in sorted(revisions):
        rows = source_tree(a.checkout, rev)
        key = digest(jbytes(rows))
        mapping[rev] = key
        trees.setdefault(key, rows)
    require(not a.output.exists(), "refusing to overwrite an existing archive")
    a.output.parent.mkdir(parents=True, exist_ok=True)
    inventory = []
    with zipfile.ZipFile(a.output, "w", compression=zipfile.ZIP_DEFLATED) as z:
        # Preserve the release's original-software licence and upstream notice.
        release_root = Path(__file__).resolve().parents[1]
        for notice in ("LICENSE", "THIRD-PARTY.md"):
            put(z, notice, (release_root / notice).read_bytes())
        put(z, "provenance/catalogue-index.json", index_raw)
        put(z, "provenance/final-checkpoints.json", jbytes(record))
        put(z, "provenance/checkpoint-history.json", jbytes(all_passes))
        put(z, "provenance/revision-trees.json", jbytes(mapping))
        put(z, "README.txt", (
            "EPPA III catalogue producer source candidate\n"
            "Frozen catalogue: " + cat + "\n"
            "Original code is licensed under Apache-2.0; preserve upstream notices.\n"
            "Each source revision maps to its exact archived selected source tree.\n"
            "Use the source tree's own CATALOGUE.md / ORDER-EXPANSION.md instructions.\n"
            "Host census: Holt–Royle, https://doi.org/10.5281/zenodo.4010122 (CC BY 4.0).\n"
            "Bulk g6 inputs are omitted; recover them from the cited source or catalogue.\n"
            "The index baseline is the publication revision, not a per-row provenance claim.\n"
            "Resumed passes reuse earlier complete results. Unmatched checkpoint subjects\n"
            "are retained with null producer identifiers, not invented provenance.\n"
            "This is not a byte-identical binary reconstruction or a rerun of EPPA.\n"
        ).encode())
        for key, rows in sorted(trees.items()):
            for path, mode, blob in rows:
                raw = git(a.checkout, "cat-file", "blob", blob)
                name = "sources/" + key + "/" + path
                put(z, name, raw, mode)
                inventory.append({"path": name, "git_blob": blob, "sha256": digest(raw)})
        put(z, "provenance/source-inventory.json", jbytes(inventory))
    with zipfile.ZipFile(a.output) as z:
        require(z.testzip() is None, "ZIP CRC failure")
        for item in inventory:
            require(digest(z.read(item["path"])) == item["sha256"], "archived source mismatch")
    h = digest(a.output.read_bytes())
    a.output.with_name(a.output.name + ".sha256").write_text(h + "  " + a.output.name + "\n")
    print(json.dumps({"archive": str(a.output), "bytes": a.output.stat().st_size,
                      "sha256": h, "source_revisions": len(mapping), "source_trees": len(trees),
                      "historical_checkpoints": sum(map(len, all_passes.values()))}, indent=2))


if __name__ == "__main__":
    main()
