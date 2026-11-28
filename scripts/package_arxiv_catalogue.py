#!/usr/bin/env python3
"""Create a deterministic, size-budgeted catalogue ancillary archive.

Read the authoritative, uncompressed catalogue from an exact Git revision
of the catalogue-data branch. Never use website search/analysis caches.
The archive is supplemental: paper-specific certificates must be retained
separately regardless of the chosen general-census cutoff.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import zipfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def sha256(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def json_bytes(obj):
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()


def prepare_order(root, revision, entry, staging):
    n = entry["order"]
    filename = f"eppa{n:02d}.jsonl"
    require(entry["file"] == filename, f"unexpected file name at order {n}")
    require(entry["statuses"] == {"complete": entry["hosts"]}, f"incomplete order {n}")
    require(entry["min_vertices"] == [1], f"thresholded order {n}")
    target = staging / filename
    with target.open("wb") as f:
        subprocess.run(["git", "-C", str(root), "show", f"{revision}:catalogue/{filename}"],
                       stdout=f, check=True)
    require(sha256(target) == entry["sha256"], f"checksum mismatch for order {n}")
    count = 0
    seen = set()
    with target.open("rb") as f:
        for line in f:
            r = json.loads(line)
            require(r["schema"] == "eppa-catalogue-v1" and r["order"] == n,
                    f"wrong record schema/order in {filename}")
            require(r["status"] == "complete" and r["minimum_vertices"] == 1
                    and isinstance(r["witnesses"], list), f"incomplete record in {filename}")
            code = r["host_graph6"]
            require(code not in seen, f"duplicate host in {filename}")
            seen.add(code)
            count += 1
    require(count == entry["hosts"], f"record count mismatch for order {n}")
    return target


def member(name):
    info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.compress_type = zipfile.ZIP_DEFLATED
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    return info


def make_archive(target, revision, source_index, original, source_readme, entries, staged):
    cutoff = entries[-1]["order"]
    subset = dict(original)
    subset.update(orders=entries, complete=True, complete_through=cutoff, missing_orders=[])
    metadata = {
        "schema": "eppa-arxiv-catalogue-v1",
        "source_repository": "https://github.com/janhubicka/EPPA-III",
        "catalogue_commit": revision,
        "original_index_sha256": hashlib.sha256(source_index).hexdigest(),
        "complete_through": cutoff,
        "hosts": sum(e["hosts"] for e in entries),
        "scope": "Complete general census prefix, both complement orientations, minimum_vertices=1.",
        "licence_note": "Source census: Holt–Royle, DOI 10.5281/zenodo.4010122, CC BY 4.0.",
    }
    readme = (
        f"EPPA witness catalogue: complete orders 1–{cutoff}\n"
        f"Catalogue revision: {revision}\n"
        f"Hosts: {metadata['hosts']:,}\n\n"
        "Extract the ZIP and use the ordinary catalogue query tools on catalogue/.\n"
        "Each JSONL file is byte-identical to the frozen authoritative file.\n"
        "The index describes this complete prefix, not the full live website.\n"
        "provenance/full-index.json retains the original index; release.json records the source.\n"
        "The original source README is included for attribution and reproduction context.\n"
        "Source census: Gordon Royle and Derek Holt, Vertex-transitive Graphs On Fewer Than 48\n"
        "Vertices, Zenodo (2020), https://doi.org/10.5281/zenodo.4010122, CC BY 4.0\n"
        "(https://creativecommons.org/licenses/by/4.0/). These data are transformed into\n"
        "labelled EPPA witness records. Original notices and source terms remain applicable.\n"
        "Paper-specific computation certificates are distributed independently of this cutoff.\n"
    ).encode()
    with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED, allowZip64=True) as z:
        z.writestr(member("README.txt"), readme)
        z.writestr(member("catalogue/index.json"), json_bytes(subset))
        z.writestr(member("provenance/full-index.json"), source_index)
        z.writestr(member("provenance/release.json"), json_bytes(metadata))
        z.writestr(member("provenance/source-README.md"), source_readme)
        for entry in entries:
            filename = entry["file"]
            with staged[entry["order"]].open("rb") as src, \
                    z.open(member("catalogue/" + filename), "w", force_zip64=True) as dest:
                shutil.copyfileobj(src, dest)
    # Check every archived data file against the original source digest.
    with zipfile.ZipFile(target) as z:
        require(z.testzip() is None, "ZIP CRC failure")
        for entry in entries:
            h = hashlib.sha256()
            with z.open("catalogue/" + entry["file"]) as f:
                for chunk in iter(lambda: f.read(1024 * 1024), b""):
                    h.update(chunk)
            require(h.hexdigest() == entry["sha256"], f"archive mismatch at order {entry['order']}")
    return metadata


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path, help="Git checkout containing catalogue-data objects")
    p.add_argument("output", type=Path, help="output ZIP")
    p.add_argument("--commit", default="HEAD", help="catalogue commit/ref (resolved and recorded)")
    p.add_argument("--max-order", type=int, default=27)
    p.add_argument("--min-order", type=int, default=1, help="minimum acceptable cutoff, not starting order")
    p.add_argument("--budget-mib", type=float, default=10, help="maximum ZIP size, in MiB")
    a = p.parse_args()
    require(1 <= a.min_order <= a.max_order and a.budget_mib > 0, "invalid bounds")
    budget = int(a.budget_mib * 1024 * 1024)
    revision = git(a.checkout, "rev-parse", "--verify", a.commit + "^{commit}").decode().strip()
    source_index = git(a.checkout, "show", f"{revision}:catalogue/index.json")
    original = json.loads(source_index)
    require(original["schema"] == "eppa-catalogue-index-v1", "unexpected catalogue schema")
    entries = [e for e in original["orders"] if e["order"] <= a.max_order]
    require([e["order"] for e in entries] == list(range(1, a.max_order + 1)),
            "requested prefix contains missing orders")
    source_readme = git(a.checkout, "show", f"{revision}:README.md")
    a.output.parent.mkdir(parents=True, exist_ok=True)
    checksum = a.output.with_name(a.output.name + ".sha256")
    require(not a.output.exists() and not checksum.exists(), "refusing to overwrite an existing archive")
    with tempfile.TemporaryDirectory(prefix="eppa-release-", dir=a.output.parent) as temp:
        stage = Path(temp)
        staged = {}
        for entry in entries:
            staged[entry["order"]] = prepare_order(a.checkout, revision, entry, stage)
        candidate = stage / "candidate.zip"
        for cutoff in range(a.max_order, a.min_order - 1, -1):
            metadata = make_archive(candidate, revision, source_index, original,
                                    source_readme, entries[:cutoff], staged)
            size = candidate.stat().st_size
            print(f"orders 1–{cutoff}: {size:,} bytes")
            if size <= budget:
                digest = sha256(candidate)
                candidate.replace(a.output)
                checksum.write_text(f"{digest}  {a.output.name}\n", encoding="ascii")
                print(json.dumps(dict(metadata, archive_bytes=size, archive_sha256=digest), indent=2))
                return
        raise SystemExit("No requested complete prefix fits the budget. No archive published.")


if __name__ == "__main__":
    main()
