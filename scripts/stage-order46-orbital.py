"""Append the audited order-46 semantic archive without duplicating its 1.5 GB pair archive."""
import json
import shutil
import sys
from pathlib import Path

site, orbital, audit_path, pair_report_path = map(Path, sys.argv[1:5])


def read(path):
    return json.loads(path.read_text())


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def size(path):
    return sum(item.stat().st_size for item in path.rglob("*") if item.is_file())


root = site / "compact-catalogue"
registry = read(root / "index.json")
report = read(root / "report.json")
meta = read(site / "site-meta.json")
whole = read(site / "whole-orbital-report.json")
extension = read(site / "large-ordinary.json")
manifest = read(orbital / "manifest.json")
orbital_report = read(orbital / "report.json")
audit = read(audit_path)
pair_report = read(pair_report_path)

n = 46
source_commit = "88f43f90d5e1732a1805324aa2bfd94fc4c94685"
assert manifest["schema"] == "eppa-orbital-recipes-v1"
assert manifest["scope"] == "complete-semantic"
assert manifest["order"] == n and manifest["records"] == 34_333_800
assert manifest["groups"] == pair_report["pairs"] == 17_166_900
assert manifest["source_commit"] == pair_report["source_commit"] == source_commit
assert manifest["source_sha256"] == pair_report["source_sha256"] == audit["source"]
assert orbital_report["full"] is True and orbital_report["graphs"] == manifest["records"]
assert audit["order"] == n and audit["graphs"] == manifest["records"]
assert audit["verifiedBothOrientations"] and audit["allFiveIndexBytesEqual"]
assert audit["allSourceOrdinalsUnique"]
assert pair_report['verified_full_release_restore'] is True and pair_report['records']==manifest['records']
assert audit['allActionMasksEqual'] and audit['allWitnessSetsEqual']
assert pair_report['both_connected']==audit['bothConnected'] and 0<=audit['bothConnected']<=manifest['records']

folder = "order46"
destination = root / folder
assert str(n) not in registry["orders"] and not destination.exists()
assert not any(row["order"] == n for row in extension["orders"])
assert not any(row["order"] == n for row in report["orders"])
shutil.copytree(orbital, destination)
archive_bytes = size(destination)

registry["orders"][str(n)] = {
    "order": n,
    "records": manifest["records"],
    "source_sha256": manifest["source_sha256"],
    "file": folder + "/manifest.json",
    "scope": "ordinary-eppa-complete",
    "source_commit": source_commit,
    "format": "orbital-v1",
    "exactLookup": "wasm-v1",
}
extension["orders"].append({
    "order": n,
    "hosts": manifest["records"],
    "complete": True,
    "scope": "ordinary-eppa-complete",
    "sha256": manifest["source_sha256"],
    "source_commit": source_commit,
    "both_connected": pair_report["both_connected"],
    "classification": "unavailable",
    "obstacles": "unavailable",
})
extension["orders"].sort(key=lambda row: row["order"])
report["orders"].append({
    "order": n,
    "graphs": manifest["records"],
    "scope": "ordinary-eppa-complete",
    "source_commit": source_commit,
    "format": "orbital-v1",
    "archiveBytes": archive_bytes,
})
report["orders"].sort(key=lambda row: row["order"])

assert n not in meta["orbital_orders"] and "order46_commit" not in meta
meta["orbital_orders"] = sorted(meta["orbital_orders"] + [n])
meta["order46_commit"] = source_commit
meta["order46_orbital_audit"] = audit["semanticSha256"] if "semanticSha256" in audit else orbital_report["verifiedSemanticSha256"]

assert whole["schema"] == "eppa-whole-orbital-publication-v1"
assert whole["records"] == sum(row["records"] for key, row in registry["orders"].items() if key != str(n))
assert whole["orders"] == len(registry["orders"]) - 1
whole["records"] += manifest["records"]
whole["orders"] += 1
whole["newArchiveBytes"] += archive_bytes
whole["changes"].append({
    "order": n,
    "format": "orbital-v1",
    "before": 0,
    "after": archive_bytes,
    "graphs": manifest["records"],
    "audit": audit,
    "exactLookup": "wasm-v1",
})

write(root / "index.json", registry)
write(root / "report.json", report)
write(site / "large-ordinary.json", extension)
write(site / "site-meta.json", meta)
whole["siteBytes"] = size(site)
assert whole["siteBytes"] < 800_000_000
write(site / "whole-orbital-report.json", whole)
print("STAGED_AUDITED_ORBITAL_ORDER46", whole["records"], archive_bytes, whole["siteBytes"])
