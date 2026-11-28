# Preliminary GCC PGO experiment (28 November 2026)

The ordinary optimized native solver has passed the entire available saved
catalogue: 19,453 of 19,453 completed hosts, with no mismatch, error or new
timeout; six baseline-incomplete hosts are excluded. Exact reference:
https://github.com/janhubicka/EPPA-III/actions/runs/46153081546

## Local search-kernel experiments

GCC 14.2.0, Xeon Platinum 8573C, -O3 -std=c++17 -march=native.
These measurements use the search-only harness described in
eppa-tester/benchmarks/search-performance-2026-11-28.md, with identical
labelled graphs and supplied automorphism generators across binaries.
Both PGO profiles were generated from fresh instrumented builds, and
profile-use compiled to the same output path; missing/mismatched profiles
are errors. The lightweight corpus was R4, J(6,3), T(7), the 18-vertex
cycle prism and the 4-cube. The heavyweight corpus adds T(8), whose
instrumented run had 44,762,719 extension-cache hits. Neither corpus
includes Schläfli or R5.

CPU seconds (medians when multiple repeats):

| Held-out host | Training profile | Native reference | PGO | Repeats each |
|---|---|---:|---:|---:|
| 24-vertex cycle prism | Lightweight | 0.002236 | 0.002132 | 3 |
| T(8) | Lightweight | 17.272888 | 18.918264 | 3 |
| R5 | Lightweight | 0.380253 | 0.380620 | 5 |
| R5 | Heavyweight | 0.380253 | 0.379714 | 5 |
| Schläfli | Lightweight | 76.638937 | 80.717128 | 1 |
| Schläfli | Heavyweight | 71.559471 | 70.410801 | 1 |

All completed comparisons agree exactly on the selected masks and search
counters. The local PGO variants above use -fprofile-partial-training
in addition to -fprofile-use and -fprofile-correction. The difference
between Schläfli reference times is real run-to-run variation under
overlapping workloads; compare only within each paired experiment, and
do not interpret the approximately 1.6% heavy-profile gain as statistically
established. The light profile regresses T(8). Small R5 timing differences
are negligible. The optional heavyweight run without partial training on
Schläfli was stopped and is not a completed measurement.

## Full executable

The repository's GCC PGO script uses a broader deterministic training
corpus, separate held-out graphs, native nauty, and a separate eppa-pgo
binary. It does not change the default release build. The full executable
training and held-out orbit-comparison stage passed in
https://github.com/janhubicka/EPPA-III/actions/runs/46153799535 .
The full pinned-catalogue regression was still running at this report's
creation. Consult that run's pgo-results artifact for exact full-executable
timings and the final regression result.

Conclusion: retaining PGO as an experimental, opt-in build is appropriate.
There is no robust general PGO speedup established yet; substantially larger
training instances appear more representative of the expensive successful
extension path than quick small instances.
