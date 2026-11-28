#!/usr/bin/env bash
# Release-grade checks adapted from lean-BANANA.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v lake >/dev/null || { echo "Pinned Lean Lake is required." >&2; exit 2; }
git diff --exit-code HEAD --
if test -n "$(git ls-files --others --exclude-standard)"; then
  echo "Release verification requires a clean source checkout." >&2
  exit 1
fi
head=$(git rev-parse HEAD)
if test -n "$(printenv EXPECTED_SHA || true)"; then
  test "$head" = "$EXPECTED_SHA"
fi
export PYTHONDONTWRITEBYTECODE=1
logdir=".lake/eppa-release-audit/$head"
mkdir -p "$logdir"
{
  git rev-parse HEAD
  cat lean-toolchain
  lake env lean --version
  sha256sum lean-toolchain lakefile.toml lake-manifest.json
  python3 scripts/check_project_source_integrity.py --root-only
  python3 scripts/check_lean_module_graph.py
  python3 -m unittest discover -s scripts -p 'test_release_*.py'
  rm -rf .lake/build
  lake build EPPAIII
  git diff --exit-code HEAD -- lean-toolchain lakefile.toml lake-manifest.json
  python3 scripts/check_project_source_integrity.py
  lake env lean CheckAxioms.lean > "$logdir/named-axioms.log" 2>&1
  python3 scripts/check_axiom_report.py CheckAxioms.lean "$logdir/named-axioms.log"
  lake env lean scripts/CheckAllProjectAxioms.lean > "$logdir/project-axioms.log" 2>&1
  python3 scripts/check_project_axiom_inventory.py "$logdir/project-axioms.log"
  lake env leanchecker --fresh --verbose EPPAIII 2>&1 | tee "$logdir/kernel-replay.log"
  for check in cover_2k2 cover_2k2_all section3_counterexamples \
      section3_2k2_complement section3_r3_orbits section3_triangle_double \
      section3_profiles section3_pair_regular section3_fibre_patterns \
      section3_mate_matching section3_wreath_orbits section3_short_profiles \
      section3_c5_host_patterns section5_partial_twograph_audit \
      section5_partial_twograph_cycles section5_taylor_fibre_distance \
      section7_srg_cover_audit section6_cover_sufficiency \
      section8_binary_negative section8_rook_four section8_rook_five_lower_bound \
      primitive_small_paley check_named_taylor_models check_imprimitive_embedding_orbits \
      check_section9_schlafli_figure; do
    python3 "checks/$check.py"
  done
  python3 checks/primitive_figure_audit.py checks/primitive_figure_panels.json
  git diff --exit-code HEAD --
  test "$(git rev-parse HEAD)" = "$head"
  echo "STRICT RELEASE AUDIT PASSED: $head"
} 2>&1 | tee "$logdir/verification.log"
