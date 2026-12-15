#!/usr/bin/env python3
"""Independent partial-clone regression: preserve omitted blobs and reject unverified edits."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from importlib.machinery import SourceFileLoader

candidate = SourceFileLoader("fast_commit", str(Path(__file__).with_name("order44-fast-commit.py"))).load_module().candidate

def git(root, *args, env=None):
    return subprocess.check_output(["git", "-C", str(root), *args], env=env).decode().strip()

def put(root, name, data):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data)

def main():
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        orig = t / "origin.git"
        source = t / "source"
        source.mkdir()
        git(source, "init", "-b", "master")
        git(source, "config", "user.email", "test@example.invalid")
        git(source, "config", "user.name", "test")
        initial = {
            "order44/summary.json": "old",
            "order44/degree20/summary.json": "untouched",
            "order44/degree20/shard0000.jsonl.gz": "untouched blob",
            "order44/degree21/summary.json": "old degree 21",
            "order44/degree21/shard0000.jsonl.gz": "partial",
            "order44/degree21/shard0009.jsonl.gz": "restored but unchanged",
        }
        for name, data in initial.items():
            put(source, name, data)
        git(source, "add", ".")
        git(source, "commit", "-m", "initial")
        base = git(source, "rev-parse", "HEAD")
        # Model actions checkout of an unrelated source branch with the
        # checkpoint fetched as a separate shallow, blobless commit.
        git(source, "checkout", "--orphan", "compute")
        git(source, "rm", "-rf", ".")
        put(source,"script.py","print('source branch')")
        git(source,"add",".")
        git(source,"commit","-m","source branch")
        git(source,"checkout","master")
        git(t, "clone", "--bare", str(source), str(orig))
        git(orig, "config", "uploadpack.allowFilter", "true")
        git(orig, "config", "uploadpack.allowAnySHA1InWant", "true")
        runner = t / "runner"
        git(t, "clone", "--branch=compute", "--filter=blob:none", "--no-checkout", "--depth=1", orig.as_uri(), str(runner))
        git(runner,"fetch","--filter=blob:none","--depth=1","origin",base)
        data = t / "data"
        git(runner, "worktree", "add", "--detach", "--no-checkout", str(data), base)
        git(data, "read-tree", base)
        q = dict(order=44, checkpoint=base, pass_=60, parts=[[[21, 0], [21, 9]], [[21, 1]]])
        q["pass"] = q.pop("pass_")
        req = t / "request.json"
        req.write_text(json.dumps(q))
        s = {"order": 44, "base_commit": base, "pass":60, "parallel_workers":[
            {"part":0,"request":q,"base":base,"updated":[{"degree":21,"id":0}]},
            {"part":1,"request":q,"base":base,"updated":[{"degree":21,"id":1}]}]}
        changes = {
            "order44/summary.json": json.dumps(s),
            "order44/degree21/summary.json":"new degree 21",
            "order44/degree21/shard0000.jsonl.gz":"completed",
            "order44/degree21/shard0001.jsonl.gz":"new exact",
        }
        for name, content in {**changes, "order44/degree21/shard0009.jsonl.gz":initial["order44/degree21/shard0009.jsonl.gz"]}.items():
            put(data, name, content)
        missing = git(source, "rev-parse", base+":order44/degree20/shard0000.jsonl.gz")
        env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
        assert subprocess.run(["git","-C",str(data),"cat-file","-e",missing], env=env, capture_output=True).returncode !=0
        # Unassigned or assigned-but-unupdated changed paths must fail before staging.
        for name in ["order44/degree20/shard0000.jsonl.gz","order44/degree21/shard0009.jsonl.gz"]:
            p=data/name
            original=p.read_text() if p.exists() else None
            put(data, name, "bad")
            try:
                candidate(data, req, base, "test")
                raise AssertionError("accepted unverified edit")
            except ValueError as e:
                assert "unverified data modification" in str(e), str(e)
            if original is None:
                p.unlink()
            else:
                p.write_text(original)
        c = candidate(data, req, base, "test")
        assert git(data,"rev-parse",c+"^")==base
        assert subprocess.run(["git","-C",str(data),"cat-file","-e",missing], env=env, capture_output=True).returncode !=0
        # Push is an ordinary fast-forward, with no missing-blob lazy retrieval.
        git(data,"-c","pack.useSparse=true","-c","pack.window=0","push","origin",c+":refs/heads/master", env=env)
        assert git(orig,"rev-parse","master")==c
        for name, value in {**initial, **changes}.items():
            assert git(orig,"show",f"{c}:{name}")==value
        # Pushing a divergent candidate from an old base may not overwrite.
        git(data,"read-tree",base)
        put(data,"order44/degree21/shard0000.jsonl.gz","different")
        divergent=candidate(data,req,base,"test")
        assert subprocess.run(["git","-C",str(data),"push","origin",divergent+":refs/heads/master"],env=env,capture_output=True).returncode!=0
        assert git(orig,"rev-parse","master")==c
        print("ORDER44_FAST_COMMIT_REGRESSION_OK")

if __name__=="__main__":
    main()
