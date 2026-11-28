#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
if [ -n "$(git status --porcelain)" ]; then
  echo "Use a clean checkout of the candidate commit." >&2
  exit 1
fi
git ls-files --error-unmatch lake-manifest.json >/dev/null
sha=$(git rev-parse HEAD)
out=".lake/eppa-release-audit/$sha"
mkdir -p "$out"
{ git rev-parse HEAD; lean --version; lake --version; python3 --version; c++ --version; sha256sum lean-toolchain lakefile.toml lake-manifest.json; } | tee "$out/environment.log"
lake exe cache get 2>&1 | tee "$out/cache.log"
lake build 2>&1 | tee "$out/build.log"
lake env lean CheckAxioms.lean 2>&1 | tee "$out/axioms.log"
python3 scripts/check_axioms.py "$out/axioms.log" CheckAxioms.lean | tee "$out/axiom-audit.log"
if grep -R -nE '(^|[^[:alpha:]])sorry([^[:alpha:]]|$)|^axiom ' EPPAIII; then
  echo "A placeholder or custom axiom is present." >&2
  exit 1
fi
{
  python3 checks/cover_2k2.py
  python3 checks/cover_2k2_all.py
  python3 checks/section3_counterexamples.py
  python3 checks/section3_2k2_complement.py
  python3 checks/section3_r3_orbits.py
  python3 checks/section3_triangle_double.py
  python3 checks/section3_profiles.py
  python3 checks/section3_pair_regular.py
  python3 checks/section3_fibre_patterns.py
  python3 checks/section3_mate_matching.py
  python3 checks/section3_wreath_orbits.py
  python3 checks/section3_short_profiles.py
  python3 checks/section3_c5_host_patterns.py
  python3 checks/section5_partial_twograph_audit.py
  python3 checks/section5_partial_twograph_cycles.py
  python3 checks/section5_taylor_fibre_distance.py
  python3 checks/section7_srg_cover_audit.py
  python3 checks/section6_cover_sufficiency.py
  python3 checks/section8_binary_negative.py
  python3 checks/section8_rook_four.py
  python3 checks/section8_rook_five_lower_bound.py
  python3 checks/primitive_small_paley.py
  python3 checks/check_named_taylor_models.py
  python3 checks/check_imprimitive_embedding_orbits.py
  python3 checks/primitive_figure_audit.py checks/primitive_figure_panels.json
} 2>&1 | tee "$out/finite-checks.log"
make -C eppa-tester NAUTY=1 test-json 2>&1 | tee "$out/software.log"
python3 eppa-tester/tests/test_classify_eppa_witness.py 2>&1 | tee -a "$out/software.log"
git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
echo "Candidate verification complete: $out (not a release approval)."
