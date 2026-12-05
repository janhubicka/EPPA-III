"""Read graph6-only queries; use the frozen ordinary solver, never reference data."""
import json
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
import sys, time
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import build_eppa_catalogue as C

args = SimpleNamespace(threshold=Fraction(0), timeout=int(sys.argv[2]) if len(sys.argv)>2 else 8, solver="eppa",
                       skip_disconnected=False, family_shortcuts=True)
deadline = time.monotonic() + 360
for q in json.load(sys.stdin):
    if time.monotonic() >= deadline:
        print(json.dumps({"id": q["id"], "status": "budget"}), flush=True)
        continue
    code = q["graph6"]
    row = C.safe_group(C.index([code]), args)[0]
    status = row["status"]
    result = {"id": q["id"], "status": status, "method": row.get("method")}
    if status == "complete":
        result["selections"] = [w["selected_vertices"] for w in row["witnesses"]]
    print(json.dumps(result), flush=True)
