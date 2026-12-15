#!/usr/bin/env python3
"""Create an exact fast-forward candidate from independently merged shards.

No worktree refresh or fetching of omitted unchanged blobs. The candidate's
entire path/mode/blob map is checked against the predecessor plus the precise
verified updates, before the caller can push it. No ref is changed here.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def candidate(root, request_path, base, source_commit):
    root = root.resolve()
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")

    def git(*args, data=None):
        return subprocess.check_output(["git", "-C", str(root), *args], input=data, env=env)

    def tree(commit):
        entries = {}
        for record in git("ls-tree", "-r", "-z", commit).split(b"\0"):
            if not record:
                continue
            meta, path = record.split(b"\t", 1)
            mode, kind, oid = meta.decode().split()
            require(kind == "blob" and mode == "100644", "unexpected data tree mode/type")
            entries[path.decode()] = (mode, oid)
        return entries

    require(git("rev-parse", "HEAD").decode().strip() == base, "worktree HEAD mismatch")
    require(git("write-tree", "--missing-ok").strip() == git("rev-parse", base + "^{tree}").strip(), "initial index differs from base")
    q = json.loads(request_path.read_text())
    s = json.loads((root / "order44/summary.json").read_text())
    require(q["order"] == s["order"] == 44 and q["checkpoint"] == s["base_commit"] == base
            and s["pass"] == q["pass"] and len(q["parts"]) == len(s["parallel_workers"]) == 2,
            "summary/request checkpoint mismatch")

    assigned = [tuple(x) for part in q["parts"] for x in part]
    require(len(assigned) == len(set(assigned)) and all(type(d) is int and 0 <= d < 22 and
            type(i) is int and i >= 0 for d, i in assigned), "invalid assignments")
    allowed = {"order44/summary.json"}
    for k, report in enumerate(s["parallel_workers"]):
        updates = [(u["degree"], u["id"]) for u in report["updated"]]
        require(report["part"] == k and report["request"] == q and report["base"] == base
                and updates == [tuple(x) for x in q["parts"][k][:len(updates)]], "unexpected worker update")
        for d, i in updates:
            allowed.add(f"order44/degree{d:02d}/summary.json")
            allowed.add(f"order44/degree{d:02d}/shard{i:04d}.jsonl.gz")

    old = tree(base)
    expected = old.copy()
    seen = set()
    # Every restored file must either be an independently verified update or
    # have exactly its previous blob ID. Unmaterialized old paths stay intact.
    staged = []
    for path in sorted((root / "order44").rglob("*")):
        require(not path.is_symlink(), "unexpected symlink")
        if path.is_dir():
            continue
        require(path.is_file(), "unexpected nonregular data path")
        name = path.relative_to(root).as_posix()
        oid = git("hash-object", "--no-filters", str(path)).decode().strip()
        entry = ("100644", oid)
        seen.add(name)
        if entry == old.get(name):
            continue
        require(name in allowed, "unverified data modification: " + name)
        require(git("hash-object", "-w", "--no-filters", str(path)).decode().strip() == oid,
                "file changed during staging")
        expected[name] = entry
        staged.append(f"100644 {oid}\t{name}\0".encode())
    require(allowed <= seen and staged and expected["order44/summary.json"] != old.get("order44/summary.json"),
            "missing verified update or unchanged summary")
    git("update-index", "-z", "--index-info", data=b"".join(staged))
    t = git("write-tree", "--missing-ok").decode().strip()
    require(tree(t) == expected, "candidate tree differs from exact predecessor plus verified updates")
    c = git("-c", "user.name=github-actions[bot]", "-c",
            "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit-tree", t, "-p", base,
            "-m", f"Verified bounded order-44 multi-valency census pass from {source_commit}").decode().strip()
    require(git("rev-parse", c+"^").decode().strip() == base and
            git("rev-parse", c+"^{tree}").decode().strip() == t, "candidate commit identity")
    return c


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--root", type=Path, required=True)
    p.add_argument("--request", type=Path, required=True)
    p.add_argument("--base", required=True)
    p.add_argument("--source-commit", required=True)
    args = p.parse_args()
    print(candidate(args.root, args.request, args.base, args.source_commit))
