# Profile and exact constraint-propagation extension test

The unresolved entries in the 1–25 catalogue were two crown graphs
and an independent pentagon blow-up (plus their complements). The exact
family shortcut proofs are in exact-family-shortcuts.md. The family branch
does not change the generic extension algorithm.

## Bounded local profiling

A search-only harness using the exact graph6 labellings and explicit full
automorphism group generators was compiled with GCC 14.2, -O3 -march=native
-pg. A cooperative six-second wall-clock deadline unwound the recursive
search, allowing gprof to write its samples; no partial witness list was
treated as a complete result. The fraction of sampled self time in
extends_to_automorphism_rec was:

| Host | Self-time share |
|---|---:|
| crown, order 22 | 85.91% |
| crown, order 24 | 83.74% |
| pentagon blow-up, order 25 | 99.47% |

gprof instrumentation and the cooperative deadline affect performance;
these are hotspot diagnostics, not uninstrumented runtime comparisons.
The profile of the pentagon blow-up is especially informative: the slow
operation is finding an automorphism extending one given partial map,
not enumerating the candidate induced subgraphs.

## General algorithm

For an induced partial isomorphism p and an unmapped source u, define
D(u) to be the set of currently unused target vertices v with
adjacency(u,a)=adjacency(v,p(a)) for every a in the domain of p.
A zero domain rules out an extension. Otherwise pick an unmapped source
with the smallest domain, enumerate every image in that domain, and
update each remaining domain by deleting the selected image and
intersecting with the selected image's neighbor or nonneighbor mask,
according to the adjacency of the corresponding sources.

Inductively D(u) is exactly the set of targets compatible with the
current partial isomorphism. Every extension must choose an element
of the selected domain, and every choice that is explored gives an
induced partial isomorphism. Thus the recursion is complete and sound.
At the last source, a nonempty domain completes a bijective isomorphism.
No group enumeration, assumptions of transitivity, or new theorem
about EPPA are used. The <=64 vertex implementation uses uint64_t
domains; the existing algorithm is retained for larger hosts.
The graph's compact adjacency cache is updated on every edge insertion
and reset. Define EPPA_LEGACY_EXTENSION to force the previous decision
routine for direct benchmarks.

## Initial local timings (unprofiled search kernel)

| Host | Optimized native before | With domain propagation |
|---|---:|---:|
| R4 | 0.0242 s | 0.0221 s |
| J(6,3) | 0.1375 s | 0.1137 s |
| T(7) | 0.2465 s | 0.1941 s |
| order-25 pentagon blow-up (generic search) | >90 s on prior native catalogue retry | 0.835 s |

The first three measurements are single-run CPU seconds, matching
selected masks and all search counters. The last is a local search-only
prototype timing, not a matched same-machine measurement against the
prior workflow timeout. It finds the two predicted maximal orbits,
with 1,415,230 extension cache hits and two minimal obstruction orbits.
Both crown graphs still time out in a 15-second prototype trial; the
exact family formulas solve them without traversing the factorial
space of partial isomorphisms. Independent exhaustive checks of all
52 nonempty unlabeled graphs of orders 1–5 passed.

Full executable tests and the saved-catalogue regression are the
acceptance gate for the new generic algorithm.
