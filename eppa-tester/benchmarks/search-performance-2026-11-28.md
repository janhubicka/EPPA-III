# EPPA BFS performance audit, 28 November 2026

Baseline: the author's archived August 2026 eppa.cpp, SHA-256
`b9c80a9c01e81a37b90ba33f470d50b851655d1c97dc858cef09b8fd3a235dc2`.
The three archived copies were byte-identical. The original file itself is
not republished here. Cleaned reference revision:
`e4a89dc9d3ea0cc4e0e32df35d926c446d3cd3fe`.

## Method

Single-threaded search-only harness, GCC 14.2.0, -O3 -std=c++17, on Xeon
Platinum 8573C. Identical labelled graph and identical full-group generators
for the baseline and cleaned runs. The local environment had no direct
GitHub filesystem access, so the cleaned kernel was extracted from
eppa_common.h (lines 20–223, 489–658, 857–900) and eppa.cpp (35–339);
the extracted code matched the repository after comment/whitespace
normalization (14,214 characters, FNV-1a 2451214866). Input and generator
loading use a common harness; search is timed before drawing, classification,
PDF generation, and result serialization. The cleaned and prototype runs
include phase timers. These are single-run measurements, not statistical
confidence intervals, and some of the large tests overlapped on separate
CPU cores. Compare with repeated isolated runs for a formal performance
claim. Peak memory is from GNU time.

## Results

| Host | Original (s) | Cleaned (s) | Optimized (s) | Maximal orbits |
|---|---:|---:|---:|---:|
| Rook R4 | 0.0300 | 0.0271 | 0.0249 | 4 |
| Johnson J(6,3) | 0.1685 | 0.1435 | 0.1399 | 11 |
| Triangular T(7) | 0.3329 | 0.3130 | 0.2574 | 8 |
| Schläfli (27,216) | 128.376 | 110.361 | 57.535 | 22 |

Schläfli peak RSS in KiB: 505248, 370288, 23460 respectively.
The three searches returned precisely the same representatives in the same
order; 14 of the 22 selections have order >=14. Size distribution:
11:2, 12:3, 13:3, 14:7, 15:5, 16:2. Raw failure orbits 2, expanded
failures 6480, extension cache hits 153663456 in all three runs.

Cleaned Schläfli phase times: BFS 83.492 s, literal maximality 0.000455 s,
orbit deduplication 11.091 s, final containment up to automorphism 14.401 s.
The old postfilter expanded orbits repeatedly. The completed found-cache
already contains every EPPA one-vertex extension of each candidate. A direct
membership test therefore gives exactly the maximal orbits without these
extra traversals. The dense cache (<=28 vertices, at most 32 MiB) also
reduces the cost of the 8,585,178 verified subset memberships; larger
hosts use the old sparse hash set. On the prototype: BFS 57.528 s and
direct maximality 0.000139 s.

The optimized and cleaned search kernels also passed an independent
ordered-tuple orbit oracle on all 52 unlabeled simple graphs of orders
1–5, including nontransitive graphs. The CI regression tests the full
solver interface. This benchmark does not include drawing, the transversal
algorithm, or the Python classifier; complete historical figure
regeneration and exact-head CI remain release checks.

A possible further improvement is adaptive/lazy allocation for the dense
cache when a graph near the cutoff has very few successful selections.
