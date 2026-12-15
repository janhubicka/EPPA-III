#!/usr/bin/env python3
"""Add the article links to existing EPPA presentation pages, not data."""
from html import escape
from pathlib import Path
import json
import re

def load_citation(assets):
    c = json.loads((assets / "paper-citation.json").read_text(encoding="utf-8"))
    if not re.fullmatch(r"\d{4}\.\d{5}", c["arxiv"]):
        raise ValueError("Invalid arXiv identifier")
    return c

def article_links(c):
    ident = c["arxiv"]
    return (f'<a href="https://arxiv.org/abs/{ident}">arXiv:{ident}</a>'
            f' · <a href="https://arxiv.org/pdf/{ident}">PDF</a>')

def paper_title(c):
    return '<em>' + escape(c["title"]) + '</em>'

def with_title_links(c):
    return paper_title(c) + ' (' + article_links(c) + ')'

def update_home(html, c):
    # All replacements are strictly presentation text, not search controls.
    title = paper_title(c)
    old = "Companion to " + title
    new = "Companion to " + with_title_links(c)
    html = html.replace(old + " (forthcoming)", new)
    html = html.replace(old + ",", new + ",")
    if '<header class="catalogue-header">' in html:
        marker = '<nav class="catalogue-nav" aria-label="Main navigation">'
        if html.count(marker) != 1:
            raise ValueError("Expected one catalogue navigation")
        link = f'<a href="https://arxiv.org/abs/{c["arxiv"]}">Read the paper · arXiv:{c["arxiv"]}</a>'
        html = html.replace("\n      " + link, "")
        primary = re.search(r'<a\b[^>]*\bid="jumpToCatalogue"[^>]*>[\s\S]*?</a>', html)
        if primary:
            html = html[:primary.end()] + "\n      " + link + html[primary.end():]
        else:
            html = html.replace(marker, marker + "\n      " + link, 1)
    if f'arXiv:{c["arxiv"]}' not in html:
        raise ValueError("Article link missing from catalogue")
    # Use the same validated citation metadata for the Canvas launch HUD.
    # No extra network request or hard-coded duplicate identifier is needed.
    meta = f'<meta name="eppa-arxiv-id" content="{c["arxiv"]}">'
    html = re.sub(r'<meta name="eppa-arxiv-id" content="[^"]*">\n?', "", html)
    if "</head>" in html:
        if html.count("</head>") != 1:
            raise ValueError("Expected one catalogue head")
        html = html.replace("</head>", meta + "\n</head>", 1)
    return html

def update_lessons(site, c):
    classification = site / "classification.html"
    if classification.is_file():
        html = classification.read_text(encoding="utf-8")
        old = 'Companion to the forthcoming paper by '
        new = 'Companion to the paper (' + article_links(c) + ') by '
        html = html.replace(old, new)
        if f'arXiv:{c["arxiv"]}' not in html:
            raise ValueError("Classification article link missing")
        classification.write_text(html, encoding="utf-8")
    for filename in ("coverage.html", "tours.html"):
        page = site / filename
        if not page.is_file():
            continue
        html = page.read_text(encoding="utf-8")
        old = "Companion to " + paper_title(c) + " ·"
        new = "Companion to " + with_title_links(c) + " ·"
        page.write_text(html.replace(old, new), encoding="utf-8")
