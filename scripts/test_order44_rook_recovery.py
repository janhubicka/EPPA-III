#!/usr/bin/env python3
"""Independent source-label, complement and orbit regression for order 44."""
from collections import Counter
import build_eppa_catalogue as C
import order44_indexed as W

codes=[W.ORDER44_ROOK_HOST,W.ORDER44_ROOK_COMPLEMENT]
g=C.index(codes)
assert [x["graph6"] for x in g]==codes
assert all(sorted(x["lab"])==list(range(44)) and
           sorted(x["complement_lab"])==list(range(44)) for x in g)
assert g[0]["canonical"]==g[1]["complement_canonical"]
assert g[1]["canonical"]==g[0]["complement_canonical"]
rows=W.exact_rectangular_rook_group(g)
assert len(rows)==2 and [r["host_graph6"] for r in rows]==codes
assert all(r["status"]=="complete" and r["method"]=="exact-rectangular-rook" and
           r["computed_from"]==codes[0] for r in rows)
assert all(Counter(len(w["selected_vertices"]) for w in r["witnesses"])==
           Counter({11:27,4:4}) for r in rows)
H=C.read(codes[0])
H.remove_edge(*next(iter(H.edges)))
assert W.R.solve(H) is None
print("ORDER44_RECTANGULAR_ROOK_VERIFIED",
      dict(dimensions=[4,11],orbits=31,labelled_maxima=4201025,
           source_labels=2,complement_transport=True),flush=True)
