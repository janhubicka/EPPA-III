#!/usr/bin/env python3
"""Apply a trusted, presentation-only mascot update to the tested static site.

The deployment checks the original data snapshot first. This script changes
only presentation markup and links, and installs static assets from the
pinned default-branch checkout. It never executes site code. The loader
observes existing status elements without changing the search engine.
"""
from pathlib import Path
import hashlib
import json
import re
import shutil
import sys

from eppa_paper_links import load_citation, update_home, update_lessons
from eppa_catalogue_pause import install_catalogue_pause

site=Path(sys.argv[1])
assets=Path(sys.argv[2])
art=assets/"rehorek.webp"
assert hashlib.sha256(art.read_bytes()).hexdigest()=="77b596d472d8dd7b66e3629d203a42e80bbf933dc75c4dbb3d5c618f075ff505"
search_art=assets/"rehorek-search.png"
assert hashlib.sha256(search_art.read_bytes()).hexdigest()=="ae6e5c837fda919df553f37a4455f3078acbc5fcf35b08c6a240a5c9d216a323"
hd_search_art=assets/"rehorek-search-hd-d0da3b7de9c9.webp"
assert hashlib.sha256(hd_search_art.read_bytes()).hexdigest()=="d0da3b7de9c97ceeedcc856a2a9a8c9d0e4ee290ff8b86c638d716d7c5076f75"
page=site/"index.html"
html=page.read_text(encoding="utf-8")
citation=load_citation(assets)

def install_launch_celebration(html):
    """Install the launch module after data validation; never modify data."""
    # Resolve local imports bottom-up so the transitive referee dependency
    # is also content-addressed; old cached entrypoints remain usable.
    stems=("eppa-catalogue-activity","eppa-archive-worker","eppa-catalogue-client","eppa-launch-referee","eppa-launch-research","eppa-launch-snow","eppa-launch-cabaret","eppa-launch-christmas","eppa-launch-sound","eppa-launch")
    dependencies={}
    def compile_module(stem):
        asset=assets/(stem+".mjs")
        source=asset.read_bytes()
        for other in stems:
            for quote in ('"', "'"):
                dependency=(quote+"./"+other+".mjs"+quote).encode("ascii")
                if dependency in source:
                    if other not in dependencies:
                        raise ValueError("unexpected launch dependency "+other)
                    source=source.replace(dependency,(quote+"./"+dependencies[other][0]+quote).encode("ascii"))
        name=stem+"-"+hashlib.sha256(source).hexdigest()[:12]+".mjs"
        dependencies[stem]=(name,source)
        return name
    for stem in stems:
        name=compile_module(stem)
    clean=re.sub(r'<script type="module" src="eppa-launch-[0-9a-f]{12}\.mjs"></script>\n?', '', html)
    for dependency_name,module_source in dependencies.values():
        (site/dependency_name).write_bytes(module_source)
    return install_catalogue_pause(site,clean,dependencies)

# The refreshed catalogue header is already part of the tested snapshot.
# Preserve it and install only the original search animation, scoped to the
# existing aria-busy progress indicator. No static mascot or JS is needed.
if '<header class="catalogue-header">' in html:
    matches=re.findall(r'<header\b[^>]*>[\s\S]*?</header>',html)
    if len(matches)!=1 or not matches[0].startswith('<header class="catalogue-header">'):
        raise ValueError("expected exactly one refreshed catalogue header")
    for marker in ('id="jumpToCatalogue"', 'href="#catalogueSearch"', 'class="catalogue-nav"', 'href="compression.html"'):
        if marker not in matches[0]:
            raise ValueError("missing refreshed header marker: "+marker)
    for marker in ('id="catalogueSearch"', 'id="catalogueResults"', 'id="landingExplore"', '<h2>Find a witness</h2>', 'href="landing.css?'):
        if marker not in html:
            raise ValueError("missing refreshed landing marker: "+marker)
    for filename in ('landing.css','compression.html','compression.mjs'):
        if not (site/filename).is_file():
            raise ValueError("missing refreshed landing asset: "+filename)
    if html.count('id="searchProgressBox"')!=1:
        raise ValueError("expected exactly one search progress indicator")
    # Install only the small loading sprite and its dedicated stylesheet.
    # The application already sets aria-busy for running, complete, stopped
    # and error states, on both the indexed and worker search paths.
    css=assets/"search-mascot.css"
    css_name="search-mascot-"+hashlib.sha256(css.read_bytes()).hexdigest()[:12]+".css"
    link=f'<link rel="stylesheet" href="{css_name}">'
    clean=re.sub(r'<link rel="stylesheet" href="search-mascot-[0-9a-f]{12}\.css">\n?', '', html)
    if clean.count("</head>")!=1:
        raise ValueError("expected exactly one head")
    result=clean.replace("</head>",link+"\n</head>",1)
    assert result.replace(link+"\n","",1)==clean
    assert result.count(link)==1
    assert matches[0] in result
    shutil.copyfile(css,site/css_name)
    shutil.copyfile(hd_search_art,site/hd_search_art.name)
    page.write_text(update_home(install_launch_celebration(result),citation),encoding="utf-8")
    update_lessons(site,citation)
    print("Preserved refreshed catalogue; restored original active-search sprite only.")
    sys.exit(0)

figure="""<figure class="mascot">
  <a href="rehorek.webp" target="_blank" rel="noopener" aria-label="See Řehořek's EPPA cataloguing lab at full size">
    <img src="rehorek.webp" width="800" height="800" alt="Řehořek the robot catalogues EPPA witnesses: green successes, red obstacles, a broken extension cord and a BANANA paperweight.">
  </a>
  <figcaption>Catalogued with Řehořek<br><span>Click to inspect the lab</span></figcaption>
</figure>"""
# Obtain the actual published coverage, rather than hard-code a census bound.
manifest=json.loads((site/"catalogue/index.json").read_text())
orders=sorted(r["order"] for r in manifest["orders"])
spans=[]
for n in orders:
    if spans and spans[-1][1]+1==n:
        spans[-1][1]=n
    else:
        spans.append([n,n])
coverage=", ".join(str(a) if a==b else f"{a}–{b}" for a,b in spans)
gaps=sorted(set(range(1,max(orders)+1))-set(orders))
coverage_note=f"Complete at the published orders {coverage}."
if gaps:
    coverage_note+=" Not yet published: "+", ".join(map(str,gaps))+"."
# Derive the default connectivity scope from the actual form, including
# older snapshots. Do not infer a restriction merely from the control ID.
def checked_control(name):
    tag=re.search(r'<input\b[^>]*\bid="'+re.escape(name)+r'"[^>]*>',html)
    return bool(tag and re.search(r'\schecked(?:\s|=|/?>)',tag.group()))
# Retain notation in an older deployed snapshot when replaying its build.
if 'data-notation="GH"' in html:
    scope=f"Explore pairs (G, H), where H is a vertex-transitive EPPA witness for its induced subgraph G. {coverage_note}"
else:
    scope=f"Explore pairs (A, B), where B is a vertex-transitive EPPA witness for the graph A. {coverage_note}"
if checked_control("connected") and checked_control("coconnected"):
    scope+=" By default B and its complement are connected; change the filters to include the remaining witnesses."
else:
    scope+=" Both complement orientations and disconnected witnesses are included."
base="https://github.com/janhubicka/EPPA-III/wiki/"
guide='<a href="#userGuide">User guide</a>' if 'id="userGuide"' in html else ''
intro_link="eppa.html" if (site/"eppa.html").is_file() else base+"EPPA-Witness-Database#eppa-and-eppa-witnesses"
theorem_link="classification.html" if (site/"classification.html").is_file() else base+"Small-Witness-Classification"
ratio_label="Size ratio" if 'data-notation="GH"' in html else "Occupancy"
ratio_link="half-size.html" if (site/"half-size.html").is_file() else base+"EPPA-Witness-Database#occupancy"
obstacle_link="obstacles.html" if (site/"obstacles.html").is_file() else base+"EPPA-Witness-Database#eppa-obstacles"
tours_link='<a href="tours.html">Guided tours</a>' if (site/"tours.html").is_file() else ""
coverage_link='<a href="coverage.html">Census coverage</a>' if (site/"coverage.html").is_file() else ""
header=f"""<header>{figure}<div class="header-copy">
  <p class="eyebrow">EPPA III · Research companion</p>
  <h1>EPPA witness database</h1>
  <p class="lede">{scope}</p>
  <nav class="reference-links" aria-label="Mathematical background">
    {guide}
    <a href="{intro_link}">What is EPPA?</a>
    <a href="{theorem_link}">Theorem 1.2</a>
    <a href="{ratio_link}">{ratio_label}</a>
    <a href="{obstacle_link}">EPPA obstacles</a>
    {tours_link}
    {coverage_link}
    <a href="https://github.com/janhubicka/EPPA-III">Source on GitHub</a>
  </nav>
  <p class="small muted">Companion to <em>Graphs with small EPPA witnesses</em> (forthcoming), by David Bradley-Williams, Sofia Brenner, Peter J. Cameron and Jan Hubička.</p>
  <p class="small muted">Web interface prepared with ChatGPT, a.k.a. Řehořek.</p>
</div></header>"""
html,n=re.subn(r"<header>[\s\S]*?</header>",lambda _:header,html)
if n!=1: raise ValueError("expected exactly one site header")
html,n=re.subn(r"<title>[^<]*</title>", "<title>EPPA witness database · Graphs with small EPPA witnesses</title>",html)
if n!=1: raise ValueError("expected exactly one site title")
# Put a stable 64px indicator at the top of the search controls, including
# before the catalogue index has loaded and after a very short search.
heading='<h2>Catalogue search</h2>'
indicator='<span id="rehorekSearchMascot" class="rehorek-search-indicator" data-working="true" aria-hidden="true"></span>'
if 'id="rehorekSearchMascot"' not in html:
    if html.count(heading)!=1: raise ValueError("expected exactly one catalogue heading")
    html=html.replace(heading,'<div class="rehorek-search-heading">'+indicator+heading+'</div>')
# Content-addressed filenames invalidate cached presentation assets on reload.
css=assets/"mascot.css"
loader=assets/"mascot-loader.mjs"
css_name="mascot-"+hashlib.sha256(css.read_bytes()).hexdigest()[:12]+".css"
loader_name="mascot-loader-"+hashlib.sha256(loader.read_bytes()).hexdigest()[:12]+".mjs"
link=f'<link rel="stylesheet" href="{css_name}">'
script=f'<script type="module" src="{loader_name}"></script>'
html=re.sub(r'<link rel="stylesheet" href="mascot(?:-[0-9a-f]{12})?\.css(?:\?[^"]*)?">\n?', '', html)
html=re.sub(r'<script type="module" src="mascot-loader(?:-[0-9a-f]{12})?\.mjs(?:\?[^"]*)?"></script>\n?', '', html)
if html.count("</head>")!=1: raise ValueError("expected exactly one head")
html=html.replace("</head>",link+"\n"+script+"\n</head>")
page.write_text(update_home(install_launch_celebration(html),citation),encoding="utf-8")
update_lessons(site,citation)
shutil.copyfile(art,site/"rehorek.webp")
shutil.copyfile(search_art,site/"rehorek-search.png")  # legacy cached pages
shutil.copyfile(hd_search_art,site/hd_search_art.name)
shutil.copyfile(css,site/"mascot.css")  # compatibility with cached older HTML
shutil.copyfile(css,site/css_name)
shutil.copyfile(loader,site/loader_name)
assert html.count('id="rehorekSearchMascot"')==1
assert html.count(script)==1
assert html.count('src="rehorek.webp"')==1
assert html.count(link)==1
assert html.index('<figure class="mascot">') < html.index('<div class="header-copy">')
print("Applied verified Řehořek header and search sprite; data and search code unchanged.")


