#!/usr/bin/env python3
"""Regression for the source-bound article presentation overlay."""
from pathlib import Path
from tempfile import TemporaryDirectory
from eppa_paper_links import load_citation, update_home, update_lessons

c = load_citation(Path(__file__).resolve().parents[1] / "web-assets")
assert c["arxiv"] == "2612.19397"
url = "https://arxiv.org/abs/2612.19397"
pdf = "https://arxiv.org/pdf/2612.19397"
footer = "<footer><p>Companion to <em>Graphs with small EPPA witnesses</em>, by the authors.</p></footer>"
nav = '<nav class="catalogue-nav" aria-label="Main navigation"><a href="#catalogueSearch">Search</a></nav>'
prefix = '<header class="catalogue-header">' + nav + '</header><main><input id="unchanged"></main>'
html = "<head></head>" + prefix + footer
updated = update_home(html, c)
assert update_home(updated, c) == updated
assert updated.count(url) == 2 and updated.count(pdf) == 1
assert updated.count('<meta name="eppa-arxiv-id" content="2612.19397">') == 1
assert '<meta name="eppa-arxiv-id" content="2612.19397">' in update_home(updated.replace('content="2612.19397"', 'content="0000.00000"'), c)
assert '<main><input id="unchanged"></main>' in updated
assert '<a href="#catalogueSearch">Search</a>' in updated
legacy = '<header><p>Companion to <em>Graphs with small EPPA witnesses</em> (forthcoming), by the authors.</p></header>'
new_legacy = update_home(legacy, c)
assert "forthcoming" not in new_legacy and url in new_legacy and pdf in new_legacy
assert new_legacy == update_home(new_legacy, c)
with TemporaryDirectory() as folder:
    site = Path(folder)
    (site / "classification.html").write_text('<p>Companion to the forthcoming paper by the authors.</p>', encoding="utf-8")
    for name in ("coverage.html", "tours.html"):
        (site / name).write_text('<footer>Companion to <em>Graphs with small EPPA witnesses</em> · <a href="index.html">Return</a></footer>', encoding="utf-8")
    (site / "graph-data.json").write_bytes(b"unchanged")
    update_lessons(site, c)
    before = {p.name:p.read_bytes() for p in site.iterdir()}
    update_lessons(site, c)
    assert before == {p.name:p.read_bytes() for p in site.iterdir()}
    assert before["graph-data.json"] == b"unchanged"
    assert all(url.encode() in before[name] and pdf.encode() in before[name] and b"forthcoming" not in before[name] for name in ("classification.html", "coverage.html", "tours.html"))
print("EPPA article presentation tests passed")
