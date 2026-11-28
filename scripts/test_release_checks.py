"""Release checker regression tests (no Lean runtime required)."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import hashlib
import zipfile

from check_axiom_report import axiom_commands, check_report
from check_project_axiom_inventory import check_inventory
from check_project_source_integrity import findings
from package_arxiv_catalogue import prepare_order, make_archive


class ReleaseChecks(unittest.TestCase):
    def test_comments_and_literals(self):
        source = '/- outer /- sorry -/ -/\ndef x := "axiom"\n#print axioms A.x\n'
        self.assertEqual(axiom_commands(source), ['A.x'])
        self.assertEqual(findings(source), [])
        self.assertEqual(findings('theorem x : True := by sorry\n'), [(1, 'sorry')])

    def test_missing_duplicate_and_forbidden_axioms(self):
        source = '#print axioms A.x\n#print axioms A.y\n'
        good = "'A.x' depends on axioms: [propext]\n'A.y' does not depend on any axioms\n"
        check_report(source, good)
        for bad in [good.splitlines()[0], good + good, good.replace("propext", "sorryAx")]:
            with self.assertRaises(ValueError):
                check_report(source, bad)

    def test_inventory_completion(self):
        row = "PROJECT_AXIOMS\tEPPAIII.Test\tEPPAIII.test\tpropext\n"
        good = row + "PROJECT_AXIOMS_DONE\t1\t2\t3\n"
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(check_inventory(good), {"EPPAIII.Test": {"EPPAIII.test"}})
            for bad in [row, good + row, good.replace("1\t2\t3", "1\t2\t4"),
                        good.replace("propext", "sorryAx")]:
                with self.assertRaises(ValueError):
                    check_inventory(bad)


class CataloguePackaging(unittest.TestCase):
    def test_exact_record_and_deterministic_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "git"
            root.mkdir()
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args])
            git("config", "user.email", "release-test@example.invalid")
            git("config", "user.name", "Release test")
            (root / "catalogue").mkdir()
            r = {"schema": "eppa-catalogue-v1", "order": 1,
                 "host_graph6": "@", "status": "complete", "minimum_vertices": 1,
                 "witnesses": [{"selected_vertices": [0], "subgraph_graph6": "@"}]}
            raw = (json.dumps(r) + "\n").encode()
            (root / "catalogue/eppa01.jsonl").write_bytes(raw)
            entry = {"order": 1, "hosts": 1, "file": "eppa01.jsonl",
                     "sha256": hashlib.sha256(raw).hexdigest(),
                     "statuses": {"complete": 1}, "min_vertices": [1]}
            index = {"schema": "eppa-catalogue-index-v1", "orders": [entry],
                     "complete": True, "complete_through": 1, "missing_orders": []}
            original = (json.dumps(index) + "\n").encode()
            (root / "catalogue/index.json").write_bytes(original)
            readme = b"Fixture only\n"
            (root / "README.md").write_bytes(readme)
            git("add", ".")
            git("commit", "-qm", "fixture")
            revision = git("rev-parse", "HEAD").decode().strip()
            stage = Path(tmp) / "stage"
            stage.mkdir()
            path = prepare_order(root, revision, entry, stage)
            a, b = stage / "a.zip", stage / "b.zip"
            for archive in (a, b):
                make_archive(archive, revision, original, index, readme, [entry], {1: path})
            self.assertEqual(a.read_bytes(), b.read_bytes())
            with zipfile.ZipFile(a) as z:
                self.assertEqual(z.read("catalogue/eppa01.jsonl"), raw)
                self.assertEqual(z.read("provenance/full-index.json"), original)
                self.assertIsNone(z.testzip())
            with self.assertRaises(ValueError):
                prepare_order(root, revision, dict(entry, sha256="0" * 64), stage)
            with self.assertRaises(ValueError):
                prepare_order(root, revision, dict(entry, min_vertices=[2]), stage)
            with self.assertRaises(ValueError):
                prepare_order(root, revision, dict(entry, hosts=2, statuses={"complete": 2}), stage)


if __name__ == "__main__":
    unittest.main()
