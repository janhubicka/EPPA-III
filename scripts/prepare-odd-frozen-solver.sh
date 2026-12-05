#!/usr/bin/env bash
# Run the actual previously certified solver, not a growing list of exclusions
# from the active development branch. Only the exact order-41 SHA extension
# to the Python worker is allowed. Both compute and independent merge use it.
set -euo pipefail
gate=1d2b46c74aae8343dac3fc66bebd38a9e78d2cba
mkdir -p "$1"
frozen=$(realpath "$1")
test ! -e "$frozen/eppa-tester"
git fetch --depth=1 origin "$gate"
git archive "$gate" eppa-tester | tar -x -C "$frozen"
python - "$frozen" <<'PY'
import sys
from pathlib import Path
old=Path(sys.argv[1])/"eppa-tester/odd_census.py"
new=Path("eppa-tester/odd_census.py")
needle='PINNED_SHA={39:"cf310576e168afbe8db8e12d51dc3bea0e7e18eca41c98772b54fae2e745554f"}'
replacement='PINNED_SHA={39:"cf310576e168afbe8db8e12d51dc3bea0e7e18eca41c98772b54fae2e745554f",41:"794e6d747f3ceb2c576fc99cb8c79084957c1e21e2773382c8a1c8c7a2e326c0"}'
s=old.read_text()
assert s.count(needle)==1 and s.replace(needle,replacement)==new.read_text(), 'Worker differs from independently tested exact revision'
old.write_text(s.replace(needle,replacement))
PY
printf 'FROZEN_EPPA=%s\n' "$frozen" >> "$GITHUB_ENV"
