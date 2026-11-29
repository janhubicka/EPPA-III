# Order-36 hard complementary pair: support pruning experiment

The pinned order-36 checkpoint `2d4274b5af47e21c57e13b54705f8af729acd786`
contains exactly two timeout records at valencies 14 and 21 and 273,790
completed records in that stratum. The read-only profile locates both
original graph6 labels in their shared compressed shard and checks the
native complement transport. It reports graph invariants, twin classes,
bounded full-group order, existing exact-family recognition, recursive
nodes, extension calls, time, and memory. It runs a baseline, a new
support-pruning candidate, and the latter with a bounded group index,
on both orientations and deterministic completed controls.

## Exact support pruning

EPPA is hereditary. Process candidates in nondecreasing cardinality
using the existing exact BFS. When a candidate H = S + v is tested,
S is already EPPA. Every smaller obstruction containing v has already
been recorded together with its ambient orbit. The existing failed-subset
check rejects H if it contains one. Consequently every proper subset
of H is EPPA at the point of testing. Any nonextendible partial
isomorphism of H must have support (domain union image) equal to H.
By inversion, it may be assumed to map v.

Enumerate partial maps mapping v in decreasing source order. At any
node, let R be the available sources and U the vertices outside the
current support. Every vertex in U minus R must be an image of a
distinct remaining source, so reject the whole branch if
|U minus R| > |R|. The same check after choosing an image permits
additional pruning. Candidate targets are exact adjacency-mask
intersections. Only full-support leaves require an ambient extension
test: non-full-support maps already extend, and a full-support map
extends whenever one of its descendants extends. Target symmetry
pruning remains valid, because postcomposition by a certified ambient
transposition preserves nonextendibility, and any resulting bad map
must again have full support. The existing minimal-obstacle certificate
is retained unchanged.

The new kernel is guarded by EPPA_EXPERIMENTAL_COVER_SUPPORT and
limited to hosts of order at most 64. The second experimental candidate
uses the existing exact full-group index with a cap of 4096; overflow
falls back to the regular extension search. The original production
solver remains the default. Sanity builds compare against the previous
recursion for small graphs. Independent maximal-orbit and minimal-obstacle
oracles, completed checkpoint comparisons, and complementary transports
are acceptance checks. Neither a timed-out run nor a candidate-only
completion authorizes a census update. This is a queued experiment,
not a measured speedup.

The profile shares the bounded census lock and requests a single runner.
It writes diagnostics/artifacts only; it never edits census records.
