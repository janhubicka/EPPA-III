"""Targeted presentation-only update: do not change the search application."""
from pathlib import Path
import re, sys, shutil
root=Path(sys.argv[1]); assets=Path("webapp/landing-refresh")
p=root/"index.html";s=p.read_text()
assert '<section class="landing-explore" id="landingExplore"' in s
s=re.sub(r'<header>.*?</header>',(assets/"header.html").read_text().strip(),s,count=1,flags=re.S)
s=re.sub(r'<section class="landing-explore" id="landingExplore".*?</section>\s*','',s,count=1,flags=re.S)
s=s.replace('<body data-notation="GH">','<body class="catalogue-home" data-notation="GH">',1)
s=s.replace('</head>','<link rel="stylesheet" href="landing.css?v=20261205-1">\n</head>',1)
s=s.replace('<h2>Catalogue search</h2>','<h2>Find a witness</h2>',1)
s=s.replace('Browse all published EPPA witnesses, search for an induced subgraph G, or look up a particular graph H.','Choose a search mode, then add limits only if you need them.',1)
s=s.replace('Search help — how to use the catalogue and read the results','Search help',1)
# Preserve all controls and their IDs; keep examples compact in a disclosure.
s=s.replace('<div class="example-queries landing-quick-searches" aria-label="Quick searches">','<details class="example-queries landing-quick-searches" aria-label="Quick searches"><summary>Try an example <span class="small muted">· one click runs a search</span></summary>',1)
s=s.replace('<div class="section-head"><h3>Quick searches</h3><span class="muted small">One click replaces the filters and runs a search.</span></div>','',1)
s=s.replace('22-vertex crown</button></div>\n    </div>','22-vertex crown</button></div>\n    </details>',1)
assert '22-vertex crown</button></div>\n    </details>' in s
# Primary action precedes secondary controls in both visual and keyboard order.
primary='<button class="primary" type="submit">Search catalogue</button>'
assert s.count(primary)==1
s=s.replace(' '+primary,'',1).replace('<div><button type="button" id="copySearchLink"','<div>'+primary+' <button type="button" id="copySearchLink"',1)
s=s.replace('<footer>',''+(assets/"learning.html").read_text()+'\n<footer><p>Companion to <em>Graphs with small EPPA witnesses</em>, by David Bradley-Williams, Sofia Brenner, Peter J. Cameron and Jan Hubička. AI-assisted interface by Řehořek. <a href="https://github.com/janhubicka/EPPA-III">Source on GitHub</a>.</p>',1)
p.write_text(s)
for name in ["landing.css","compression.html","compression.mjs"]:
    source=Path("webapp")/name
    if source.resolve()!=(root/name).resolve():shutil.copyfile(source,root/name)

coverage=root/"coverage.html"
if coverage.exists():
    c=coverage.read_text()
    target='<a href="tours.html">Guided tours</a>'
    if 'href="compression.html"' not in c:
        assert target in c
        c=c.replace(target,target+'<a href="compression.html">Catalogue compression</a>',1)
        coverage.write_text(c)
