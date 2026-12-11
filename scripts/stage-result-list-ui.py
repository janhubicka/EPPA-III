#!/usr/bin/env python3
"""Apply only the result-card/scroll presentation patch to the current Pages tree."""
from pathlib import Path
import hashlib
import re
import shutil
import sys

site = Path(sys.argv[1])
source = Path("webapp")

def result_function(s):
    start = s.index("function renderResults(){")
    end = s.index("// Unchecked limits are semantically absent", start)
    return start, end, s[start:end]

app = site / "app.mjs"
s = app.read_text()
start, end, old = result_function(s)
new = old
replacements = [
    ("const text=document.createElement('div'),name=document.createElement('strong'),code=document.createElement('code'),detail=document.createElement('span');",
     "const text=document.createElement('div'),name=document.createElement('strong'),detail=document.createElement('span');\n    text.className='result-copy';detail.className='result-size';"),
    ("    code.textContent=r.host_graph6;code.title=r.host_graph6;\n", ""),
    ("+' · max '+Math.max(...sizes)+(item.partial?", "+' · max '+Math.max(...sizes)+' vertices'+(item.partial?"),
    ("text.append(name);if(info){const stats=document.createElement('span');stats.textContent=counts;text.append(stats);}text.append(code,detail);",
     "text.append(name);if(info){const stats=document.createElement('span');stats.className='result-counts';stats.textContent=counts;text.append(stats);}text.append(detail);"),
]
for before, after in replacements:
    assert new.count(before) == 1, before
    new = new.replace(before, after)
assert new == result_function((source / "app.mjs").read_text())[2], "Source and deployed result renderer differ"
app.write_text(s[:start] + new + s[end:])
style = site / "style.css"
raw = style.read_bytes()
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == "b336bcb48e80615bb329568ce01012a332bcffd2", "Unexpected deployed stylesheet"
shutil.copyfile(source / "style.css", style)
html = site / "index.html"
s = html.read_text()
for asset in ("app.mjs", "style.css"):
    s, count = re.subn(re.escape(asset) + r'\?v=[^"]+', asset + "?v=results-scroll-1", s)
    assert count == 1, asset
html.write_text(s)
print("STAGED_RESULT_UI: removed graph6 from cards, separated metadata rows, restored bounded pane scrolling")
