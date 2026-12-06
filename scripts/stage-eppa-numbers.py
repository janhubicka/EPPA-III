import sys,shutil
from pathlib import Path
site=Path(sys.argv[1]);source=Path("webapp")
for n in ("eppa-numbers.html","eppa-numbers.css","eppa-numbers.mjs","eppa-numbers-model.mjs"):
    shutil.copyfile(source/n,site/n)
for name,needle in [("index.html",'<a href="eppa.html">Learn EPPA</a>'),("coverage.html",'<a href="classification.html">Theorem 1.2</a>')]:
    p=site/name;s=p.read_text()
    assert s.count(needle)==1 and 'href="eppa-numbers.html"' not in s
    s=s.replace(needle,needle+'<a href="eppa-numbers.html">EPPA numbers</a>')
    p.write_text(s)
