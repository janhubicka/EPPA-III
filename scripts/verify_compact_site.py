#!/usr/bin/env python3
"""Check the optional compact overlay and actual publication capacity."""
import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def read(p):
    return json.loads(p.read_text())

def verify(site, complete=False):
    root = site / "compact-catalogue"
    if root.exists():
        legacy = {str(o["order"]): o for o in read(site / "catalogue/index.json")["orders"]}
        extra_path = site / "large-ordinary.json"
        extra = {}
        if extra_path.exists():
            e = read(extra_path)
            require(e["schema"] == "eppa-ordinary-extension-v1", "ordinary extension schema")
            for x in e["orders"]:
                n = str(x["order"])
                require(n not in legacy and n not in extra and x["complete"] is True and
                        x["scope"] == "ordinary-eppa-complete" and x["classification"] == x["obstacles"] == "unavailable",
                        "ordinary scope")
                require(type(x["hosts"]) is int and x["hosts"] > 0 and 0 <= x["both_connected"] <= x["hosts"],
                        "ordinary count")
                extra[n] = x
            legacy.update(extra)
        registry = read(root / "index.json")
        require(set(extra) <= set(registry["orders"]), "ordinary extension missing from registry")
        require(registry["schema"] == "eppa-compact-registry-v1", "registry schema")
        require(set(registry["orders"]) <= set(legacy), "unknown compact order")
        if complete:
            require(set(registry["orders"]) == set(legacy), "incomplete compact coverage")
        inventory = {"index.json", "report.json"}
        graphs = 0
        for n, s in registry["orders"].items():
            folder = f"order{int(n):02d}"
            require(s["file"] == folder + "/manifest.json", "invalid manifest path")
            inventory.add(s["file"])
            m = read(root / s["file"])
            count = legacy[n]["hosts"]
            paired = n in extra
            if s.get("format") == "orbital-v1" and m.get("schema") == "eppa-orbital-recipes-v2":
                require(n == "49" and paired and m["scope"] == "complete-semantic" and
                        m["order"] == 49 and count == m["records"] == s["records"] == 2*m["groups"]-m["singletons"] and
                        (m["groups"],count,m["singletons"]) == (408410,816730,90) and
                        m["source_sha256"] == s["source_sha256"] == legacy[n]["sha256"] and
                        m["source_commit"] == s["source_commit"] == extra[n]["source_commit"] and
                        s["scope"] == "ordinary-eppa-complete" and s["exactLookup"] == "wasm-v1", "mixed orbital identity")
                original = (root/folder/"audited-manifest.json").read_bytes()
                om = json.loads(original)
                require({k:v for k,v in m.items() if k != "source_commit"} == om, "audited manifest changed")
                audit = read(root/folder/"independent-audit.json")
                require(hashlib.sha256(original).hexdigest() == audit["manifestSha256"] and
                        (audit["groups"],audit["records"],audit["singletons"]) == (408410,816730,90) and
                        all(audit[k] is True for k in ("allSourceOrdinalsUnique","allLabelsAndSelectionsVerified","allComplementOrientationsVerified","allBrowseCoreFactsVerified")), "mixed orbital audit")
                br = read(root/folder/"report.json")
                require((br["groups"],br["records"],br["singletons"],br["actions"]) ==
                        (m["groups"],count,90,m["actions"]) and br["allDecodedWitnessListsEqual"], "mixed build report")
                inventory.update(folder+"/"+x for x in ("report.json","audited-manifest.json","independent-audit.json"))
                require(m["browse"]["file"] == "search.bin.gz" and m["browse"]["bytes"] == 5*count and
                        m["groupKinds"]["bytes"] == (m["groups"]+7)//8, "mixed layout")
                specs = [m["browse"],m["dictionary"],m["sourceOrdinals"],m["groupKinds"]]
                first, action, last_hi, local = 0,-1,-1,0
                actions = set()
                for c in m["chunks"]:
                    require(type(c["action"]) is int and 0 <= c["action"] < m["actions"] and c["action"] >= action and
                            c["first"] == first and 1 <= c["groups"] <= 4096, "mixed chunk ordering")
                    lo,hi = int(c["firstMask"],16),int(c["lastMask"],16)
                    if c["action"] != action: local,last_hi = 0,-1
                    require(0 <= lo <= hi < 2**48 and lo > last_hi and
                            c["file"] == f'blocks/{c["action"]:05d}/{local:05d}.bin.gz', "mixed chunk range")
                    actions.add(c["action"]); action,last_hi = c["action"],hi
                    first += c["groups"]; local += 1; specs.append(c)
                require(first == m["groups"] and len(actions) == m["actions"], "mixed chunk coverage")
                for x in specs:
                    name = folder+"/"+x["file"]
                    require(name not in inventory, "duplicate mixed payload")
                    inventory.add(name); p=root/name
                    require(p.is_file() and not p.is_symlink() and p.stat().st_size == x["packedBytes"], "mixed packed size")
                    packed=p.read_bytes()
                    require(hashlib.sha256(packed).hexdigest() == x["packedSha256"], "mixed packed checksum")
                    raw=gzip.decompress(packed)
                    require(len(raw) == x["bytes"] and hashlib.sha256(raw).hexdigest() == x["sha256"], "mixed checksum")
                graphs += count
                continue
            if s.get("format") == "orbital-v1":
                require(paired and m["schema"] == "eppa-orbital-recipes-v1" and m["scope"] == "complete-semantic" and
                        m["order"] == int(n) and count == m["records"] == s["records"] == 2*m["groups"] and
                        m["source_sha256"] == s["source_sha256"] == legacy[n]["sha256"] and
                        m["source_commit"] == s["source_commit"] == extra[n]["source_commit"] and
                        s["scope"] == extra[n]["scope"] == "ordinary-eppa-complete" and
                        (re.fullmatch(r"[0-9a-f]{40}", s.get("legacyPages", "")) or
                         (s.get("exactLookup") == "wasm-v1" and "legacyPages" not in s)), "orbital source/coverage")
                require(m["browse"]["file"] == "search.bin.gz" and m["browse"]["bytes"] == 5*count and
                        m["dictionary"]["file"] == "actions.bin.gz" and m["sourceOrdinals"]["file"] == "source-ordinals.bin.gz",
                        "orbital payload names and browse size")
                report = read(root/folder/"report.json")
                require(report["full"] is True and report["graphs"] == count and report["actions"] == m["actions"], "orbital report identity")
                inventory.add(folder+"/report.json")
                specs = [m["browse"],m["dictionary"],m["sourceOrdinals"]]
                first = 0
                action = -1
                last_hi = -1
                actions = set()
                local = 0
                for c in m["chunks"]:
                    require(type(c["action"]) is int and 0 <= c["action"] < m["actions"] and c["action"] >= action and
                            c["first"] == first and 1 <= c["groups"] <= 4096, "orbital chunk ordering")
                    lo, hi = int(c["firstMask"],16), int(c["lastMask"],16)
                    require(0 <= lo <= hi < 2**(int(n)-1), "orbital mask range")
                    if c["action"] != action:
                        local = 0
                        last_hi = -1
                    require(lo > last_hi and c["file"] == f'blocks/{c["action"]:05d}/{local:05d}.bin.gz', "orbital chunk path/range")
                    actions.add(c["action"])
                    action, last_hi = c["action"], hi
                    local += 1
                    first += c["groups"]
                    specs.append(c)
                require(first == m["groups"] and len(actions) == m["actions"], "orbital chunk coverage")
                for x in specs:
                    name = folder + "/" + x["file"]
                    require(name not in inventory, "duplicate orbital payload")
                    inventory.add(name)
                    p = root / name
                    require(p.is_file() and not p.is_symlink() and p.stat().st_size == x["packedBytes"], "orbital packed size " + name)
                    raw = gzip.decompress(p.read_bytes())
                    require(len(raw) == x["bytes"] and hashlib.sha256(raw).hexdigest() == x["sha256"], "orbital checksum " + name)
                graphs += count
                continue
            mixed = m["schema"] == "eppa-compact-groups-v3"
            require(m["schema"] in (("eppa-compact-pairs-v2","eppa-compact-groups-v3") if paired else ("eppa-compact-pilot-v1",)) and m["order"] == int(n), "manifest schema")
            if paired:
                require(m["scope"] == s["scope"] == extra[n]["scope"] and m["source_commit"] == s["source_commit"] == extra[n]["source_commit"], "ordinary source")
                require(m["chunkSize"] % 2 == 0 and (mixed or count % 2 == 0), "pair dimensions")
                if mixed:
                    require(type(m["singletons"]) is int and 0 < m["singletons"] <= count and m["pairRecords"] == count-m["singletons"] and m["pairRecords"] % 2 == 0, "mixed group dimensions")
                inventory.update([folder+"/archive.json",folder+"/report.json"])
                a = read(root / folder / "archive.json")
                require(a["schema"] == ("eppa-group-archive-v3" if mixed else "eppa-pair-archive-v2") and a["sample"] is False and a["source_commit"] == m["source_commit"] and a["source_sha256"] == m["source_sha256"], "archive provenance")
                summary_raw = a["source_meta"]["summary.json"]
                summary = json.loads(summary_raw)
                require(hashlib.sha256(summary_raw.encode()).hexdigest() == m["source_summary_sha256"] and
                        summary["complete"] is True and summary["complete_graphs"] == summary["source_graphs"] == count,
                        "source checkpoint completion")
                if mixed:
                    require(summary["schema"] == "eppa-odd-sharded-v1" and summary["self_complementary"] == m["singletons"] and sum(x["groups"] for x in a["source_shards"]) == summary["complete_groups"] == summary["source_groups"] and sum(x["records"] for x in a["source_shards"]) == count, "mixed archive source coverage")
                    require(all(x["groups"] <= x["records"] <= 2*x["groups"] for x in a["source_shards"]), "invalid source group sizes")
                else:
                    require(sum(x["pairs"] for x in a["source_shards"])*2 == count, "archive source coverage")
            require(s["source_sha256"] == m["source_sha256"] == legacy[n]["sha256"], "source mismatch")
            require(s["records"] == m["records"] == count, "record count")
            require(m["index"]["file"] == "search.bin.gz" and m["index"]["bytes"] == 5*count, "index size")
            chunks, lookup = m["chunks"], m["lookup"]
            require(m["chunkSize"] > 0 and len(chunks) == (count+m["chunkSize"]-1)//m["chunkSize"], "chunk dimensions")
            require(lookup["buckets"] == len(lookup["files"]) > 0, "lookup dimensions")
            require(sum(x["rows"] for x in chunks) == count == sum(x["rows"] for x in lookup["files"]), "detail coverage")
            specs = [m["index"]]
            if s.get("format") == "orbital-labelled-v2":
                label = m["orbitalLabels"]
                require(label["schema"] == "eppa-labelled-orbits-v1" and label["dictionary"]["file"] == "labelled-actions.json.gz", "labelled orbital schema")
                audit = read(root/folder/"labelled-report.json")
                require(audit["graphs"] == count and audit["exactRows"] and audit["exactAnnotations"] and audit["allFiveIndexBytesEqual"] and audit["source_sha256"] == m["source_sha256"], "labelled orbital audit")
                inventory.add(folder+"/labelled-report.json")
                specs.append(label["dictionary"])
            else:
                require("orbitalLabels" not in m, "unregistered labelled orbital format")
            if "packedManifest" in s:
                require(paired, "packed manifest only for paired orders")
                pm = s["packedManifest"]
                require(pm["file"] == "manifest.json.gz", "packed manifest path")
                raw_manifest = (root / s["file"]).read_bytes()
                require(pm["bytes"] == len(raw_manifest) and pm["sha256"] == hashlib.sha256(raw_manifest).hexdigest(), "packed manifest differs from readable manifest")
                specs.append(pm)
            width = m.get("detailDirectoryWidth", 0)
            require(type(width) is int and width in (0, 512) and (not width or paired), "detail directory width")
            require(width or len(chunks) <= 3000, "too many files in detail directory")
            for j,c in enumerate(chunks):
                suffix = ".pairs.jsonl.gz" if paired else ".jsonl.gz"
                prefix = f"details/{j//width:03d}/" if width else "details/"
                require(c["file"] == prefix+f"{j:06d}"+suffix, "detail path")
                require(c["rows"] == min(m["chunkSize"],count-j*m["chunkSize"]), "chunk rows")
                if paired:
                    require("facts" not in c and (mixed or c["rows"] % 2 == 0), "pair chunk")
                    specs.append(c)
                else:
                    require(c["facts"]["file"] == f"facts/{j:06d}.json.gz", "facts path")
                    specs.extend([c,c["facts"]])
            for j,x in enumerate(lookup["files"]):
                require(x["file"] == f"lookup/{j:03d}.bin.gz" and x["bytes"] == 8*x["rows"], "lookup path/size")
                specs.append(x)
            for x in specs:
                name = folder + "/" + x["file"]
                require(name not in inventory, "duplicate payload")
                inventory.add(name)
                p = root / name
                require(p.is_file() and not p.is_symlink() and p.stat().st_size == x["packedBytes"], "packed size " + name)
                raw = gzip.decompress(p.read_bytes())
                require(len(raw) == x["bytes"] and hashlib.sha256(raw).hexdigest() == x["sha256"], "checksum " + name)
            graphs += count
        actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
        require(actual == inventory, "compact inventory mismatch")
        require(sum(o["graphs"] for o in read(root / "report.json")["orders"]) == graphs, "report coverage")
        compact = sum((root / p).stat().st_size for p in actual)
    else:
        require(not complete, "compact overlay missing")
        graphs = compact = 0
    files = [p for p in site.rglob("*") if p.is_file()]
    require(all(not p.is_symlink() for p in files), "unexpected symlink")
    total = sum(p.stat().st_size for p in files)
    largest = max((p.stat().st_size for p in files),default=0)
    print(json.dumps(dict(graphs=graphs,site_bytes=total,compact_bytes=compact,largest_file_bytes=largest,warning=total>=700_000_000,hard_cap=800_000_000)))
    require(largest < 100*1024*1024, "GitHub file size gate")
    require(total < 800_000_000, "Pages capacity gate; no publication")
    return total

if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("site",type=Path)
    p.add_argument("--complete",action="store_true")
    a=p.parse_args()
    verify(a.site,a.complete)

