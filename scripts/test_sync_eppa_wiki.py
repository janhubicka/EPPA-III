#!/usr/bin/env python3
"""Check wiki overlay link conversion and preservation of pre-existing pages."""
from pathlib import Path
from tempfile import TemporaryDirectory
from sync_eppa_wiki import overlay, render

base = "https://github.com/janhubicka/EPPA-III/blob/example/"
assert render("[Home](README.md) [Other](Other.md) [Code](../../EPPAIII/Foo.lean#L1) [arXiv:2612.19397](https://arxiv.org/abs/2612.19397)\n", {"README.md", "Other.md"}, base) == "[Home](Home) [Other](Other) [Code](" + base + "EPPAIII/Foo.lean#L1) [arXiv:2612.19397](https://arxiv.org/abs/2612.19397)\n"
code = "```lean\n[not a link](README.md)\n```\n"
assert render(code, {"README.md"}, base) == code
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    src, dst = root / "src", root / "wiki"
    src.mkdir(); dst.mkdir()
    (src / "README.md").write_text("[Article](https://arxiv.org/abs/2612.19397)", encoding="utf-8")
    (src / "_Sidebar.md").write_text("[Home](README.md)", encoding="utf-8")
    (dst / "Unrelated.md").write_text("Preserve me", encoding="utf-8")
    overlay(src, dst, base)
    assert (dst / "Home.md").read_text(encoding="utf-8") == "[Article](https://arxiv.org/abs/2612.19397)"
    assert (dst / "_Sidebar.md").read_text(encoding="utf-8") == "[Home](Home)"
    assert (dst / "Unrelated.md").read_text(encoding="utf-8") == "Preserve me"
    assert not (dst / "README.md").exists()
print("EPPA Wiki overlay tests passed")
