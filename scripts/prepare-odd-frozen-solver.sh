#!/usr/bin/env bash
# Run the certified solver, with only explicitly checked Python extensions.
set -euo pipefail
gate=1d2b46c74aae8343dac3fc66bebd38a9e78d2cba
mkdir -p "$1"
frozen=$(realpath "$1")
test ! -e "$frozen/eppa-tester"
git fetch --depth=1 origin "$gate"
git archive "$gate" eppa-tester | tar -x -C "$frozen"
python - "$frozen" <<'PY'
import shutil,sys
from pathlib import Path

frozen=Path(sys.argv[1])

# Previously independently tested order-41 source pin extension.
old=frozen/"eppa-tester/odd_census.py"
new=Path("eppa-tester/odd_census.py")
needle='PINNED_SHA={39:"cf310576e168afbe8db8e12d51dc3bea0e7e18eca41c98772b54fae2e745554f"}'
replacement='PINNED_SHA={39:"cf310576e168afbe8db8e12d51dc3bea0e7e18eca41c98772b54fae2e745554f",41:"794e6d747f3ceb2c576fc99cb8c79084957c1e21e2773382c8a1c8c7a2e326c0"}'
s=old.read_text()
assert s.count(needle)==1 and s.replace(needle,replacement)==new.read_text(), \
       'Worker differs from independently tested exact revision'
old.write_text(s.replace(needle,replacement))

# Exact rectangular-rook reduction.  The C++ solver remains byte-for-byte at
# the frozen gate; this only inserts the separately proved and tested Python
# family recognizer before the generic search.
rook=Path("eppa-tester/exact_rook.py")
assert rook.is_file() and Path("scripts/test_exact_rook.py").is_file()
shutil.copyfile(rook,frozen/"eppa-tester/exact_rook.py")
catalogue=frozen/"eppa-tester/build_eppa_catalogue.py"
s=catalogue.read_text()
import_needle="import exact_triangular\nimport exact_double_families\n"
import_replacement="import exact_triangular\nimport exact_rook\nimport exact_double_families\n"
solve_needle='    structural=exact_triangular.solve(H,index) if family_shortcuts else None\n'
solve_replacement=(solve_needle+
    '    if structural is None and family_shortcuts:\n'
    '        structural=exact_rook.solve(H,index)\n')
assert s.count(import_needle)==1 and s.count(solve_needle)==1
s=s.replace(import_needle,import_replacement).replace(solve_needle,solve_replacement)
catalogue.write_text(s)
assert 'exact_rook.solve(H,index)' in catalogue.read_text()

# Pinned generalized cocktail-prism reduction for the one persistent order-42
# timeout pair.  Recognition reconstructs the full model and checks every
# adjacency; the unchanged C++ solver remains the fallback for every other host.
prism=Path("eppa-tester/exact_generalized_prism.py")
assert prism.is_file() and Path("scripts/test_exact_generalized_prism.py").is_file()
shutil.copyfile(prism,frozen/"eppa-tester/exact_generalized_prism.py")
s=catalogue.read_text()
import_needle="import exact_rook\nimport exact_double_families\n"
import_replacement="import exact_rook\nimport exact_generalized_prism\nimport exact_double_families\n"
solve_needle=(
    '    if structural is None and family_shortcuts:\n'
    '        structural=exact_rook.solve(H,index)\n')
solve_replacement=(solve_needle+
    '    if structural is None and family_shortcuts and rep["graph6"] in exact_generalized_prism.ORDER42_CODES:\n'
    '        if {x["graph6"] for x in group} != exact_generalized_prism.ORDER42_CODES:\n'
    '            raise ValueError("unexpected original complement labels for pinned generalized prism")\n'
    '        structural=exact_generalized_prism.solve(H,index)\n'
    '        if structural is None or structural["method"]!="exact-generalized-cocktail-prism":\n'
    '            raise ValueError("pinned generalized prism failed exact adjacency recognition")\n')
assert s.count(import_needle)==1 and s.count(solve_needle)==1
s=s.replace(import_needle,import_replacement).replace(solve_needle,solve_replacement)
catalogue.write_text(s)
assert 'exact_generalized_prism.solve(H,index)' in catalogue.read_text()

# Pinned generalized double cocktail-prism reduction for the persistent
# degree-20 order-42 timeout pair. Recognition reconstructs both sides,
# fibres, coordinate matchings and every adjacency before returning.
double_prism=Path("eppa-tester/exact_generalized_double_prism.py")
assert (double_prism.is_file()
        and Path("scripts/test_exact_generalized_double_prism.py").is_file())
shutil.copyfile(double_prism,
                frozen/"eppa-tester/exact_generalized_double_prism.py")
s=catalogue.read_text()
import_needle=(
    "import exact_generalized_prism\n"
    "import exact_double_families\n")
import_replacement=(
    "import exact_generalized_prism\n"
    "import exact_generalized_double_prism\n"
    "import exact_double_families\n")
solve_needle=(
    '    if structural is None and family_shortcuts and rep["graph6"] in exact_generalized_prism.ORDER42_CODES:\n'
    '        if {x["graph6"] for x in group} != exact_generalized_prism.ORDER42_CODES:\n'
    '            raise ValueError("unexpected original complement labels for pinned generalized prism")\n'
    '        structural=exact_generalized_prism.solve(H,index)\n'
    '        if structural is None or structural["method"]!="exact-generalized-cocktail-prism":\n'
    '            raise ValueError("pinned generalized prism failed exact adjacency recognition")\n')
solve_replacement=(solve_needle+
    '    if structural is None and family_shortcuts and rep["graph6"] in exact_generalized_double_prism.ORDER42_CODES:\n'
    '        if {x["graph6"] for x in group} != exact_generalized_double_prism.ORDER42_CODES:\n'
    '            raise ValueError("unexpected original complement labels for pinned generalized double prism")\n'
    '        structural=exact_generalized_double_prism.solve(H,index)\n'
    '        if structural is None or structural["method"]!="exact-generalized-double-cocktail-prism":\n'
    '            raise ValueError("pinned generalized double prism failed exact adjacency recognition")\n')
assert s.count(import_needle)==1 and s.count(solve_needle)==1
s=s.replace(import_needle,import_replacement).replace(solve_needle,
                                                       solve_replacement)
catalogue.write_text(s)
assert 'exact_generalized_double_prism.solve(H,index)' in catalogue.read_text()

# Pinned uniform clique-blown crown for the final persistent order-42 pair.
# This copies only the separately proved Python recognizer; the frozen C++
# solver remains byte-for-byte unchanged and is still every other host's fallback.
double_families=Path("eppa-tester/exact_double_families.py")
assert (double_families.is_file()
        and Path("scripts/test_exact_order42_blown_crown.py").is_file())
shutil.copyfile(double_families,
                frozen/"eppa-tester/exact_double_families.py")
s=catalogue.read_text()
solve_needle=(
    '    if family_shortcuts and rep["graph6"] in exact_double_families.ORDER36_DOUBLE_FAMILIES:\n')
solve_replacement=(
    '    if structural is None and family_shortcuts and rep["graph6"] in exact_double_families.ORDER42_CROWN_CODES:\n'
    '        if {x["graph6"] for x in group} != exact_double_families.ORDER42_CROWN_CODES:\n'
    '            raise ValueError("unexpected original complement labels for pinned order-42 blown crown")\n'
    '        structural=exact_double_families.solve(H)\n'
    '        if structural is None or structural["method"]!="exact-clique-blown-crown":\n'
    '            raise ValueError("pinned order-42 blown crown failed exact adjacency recognition")\n'
    +solve_needle)
assert s.count(solve_needle)==1
s=s.replace(solve_needle,solve_replacement)
catalogue.write_text(s)
assert 'ORDER42_CROWN_CODES' in catalogue.read_text()
PY
printf 'FROZEN_EPPA=%s\n' "$frozen" >> "$GITHUB_ENV"
