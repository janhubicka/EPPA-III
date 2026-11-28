# Order-32 complementary pair profiling

The pinned checkpoint `56d744557bd4c1c46ff2bf1619b8804f63790496` has
651,738 completed hosts and two timed-out complementary pairs. The census
already computes one sparser orientation and transports the maximal
selections to the exact original complement labelling. This benchmark
runs both orientations independently, including the two timed-out pairs
and deterministic controls from degree pairs 14/17 and 15/16.

## Experimental optimizations (off by default)

1. `EPPA_EXPERIMENTAL_BALANCED_DOMAINS`. For a valid partial induced
   isomorphism, each unassigned source has an exact domain of unused
   target vertices sharing its adjacency pattern to the assigned
   vertices. Domains for different patterns are disjoint; domains for
   equal patterns are equal. Refining by a new assigned pair preserves
   this property. If more sources share a domain than it has targets,
   no injective extension exists. Count sources per domain using its
   least target as a class key. This is a necessary condition only,
   followed by the original exhaustive branching; it cannot turn a
   nonextendible map into an extendible one.
2. `EPPA_EXPERIMENTAL_COMPACT_CACHE`. In orders 29–32, store verified
   subset masks in an exact 32-bit open-addressed set rather than a
   node-allocated hash set of 128-bit bitsets. Full mask equality
   resolves collisions, a separate flag stores zero, and resizing
   preserves every member. At other orders the old representation
   is unchanged. No pruning criterion or traversal order changes.

The profile measures the four high-level BFS phases (candidate
extension, failed-subset scan, positive orbit insertion, negative
orbit insertion), partial recursion nodes, extension calls, domain
nodes, and class-capacity rejections. Both benchmark binaries use the
same instrumentation; wall timings are diagnostic, not an
uninstrumented performance claim. Interrupted processes report only
their last available profile and never a complete witness list.

The candidate is tested against the legacy extension decision, the
independent exhaustive small-host EPPA orbit oracle, and a reference
hash set. On actual order-32 inputs, completed results must agree
with each other, with available checkpoint data, and under complement
transport, comparing ambient marked-host isomorphism orbits. The
degree-one augmentation used for marked-host canonicalization is valid
here because every original vertex has degree greater than one.

A single capped runner uses the existing census concurrency lock.
Results are saved as an artifact; no census data or production solver
flags are changed by the benchmark. Enable a change only after
reviewing these measurements and conducting an appropriate regression.

## Additional locally tested small-group extension index

The optional `EPPA_EXPERIMENTAL_SMALL_GROUP` builds an exact bitset
index only when the complete ambient group has at most 512 elements.
For each ordered pair (u,v), store the set of full automorphisms taking
u to v. A partial map extends exactly when the intersection of these
sets over its graph is nonempty. The complete group is enumerated by
closure from the already validated full ambient generators. If the
cap is exceeded, discard the incomplete index and use the original
extension algorithm. In particular no negative result can be inferred
from a truncated group. This potentially avoids repeated domain search
on the many order-32 hosts with small automorphism groups, without
assuming that either remaining hard host has a small group.

Local independent oracle testing of the standalone index passed
1,626,768 partial-map comparisons: every labelled graph through order
5, all partial injections, full groups obtained independently by
permutation enumeration, and 30,000 further tests of dihedral groups
on 32, 64 and 128 vertices. Group-cap overflow and invalid-generator
handling were also checked. The full solver integration has not yet
been compiled in this environment (native nauty is unavailable), and
no throughput improvement is claimed. The already queued paired
profile retains its original two experimental changes. The third
candidate is opt-in and has not triggered any additional CI jobs.

## Targeted final recovery

The final broad pass completed 677,398 of 677,402 order-32 hosts. The
new `recover_order32_timeouts.py` is restricted to at most two remaining
degree-15/16 pairs and verifies source membership, complementary labels,
checkpoint counts and the exact changed shard contents. It reuses completed
profile results, and tries the optimized BFS, the independent transversal
algorithm and the original BFS in the alternative orientation if necessary.
An experimental result alone is not accepted; a completed original BFS or
transversal result must be available, and all completed results must agree
up to marked-host automorphism orbits. Only the changed compressed shards
and summary are committed. The workflow has no request file yet and does
not trigger an extra run while the profiling job is active. This recovery
path needs its first end-to-end validation before use.

## Profiling outcome and exact structural solution

The paired profile succeeded as a validation experiment, but none of the
four hard orientations completed in 18 seconds. The baseline and candidate
agreed on all completed controls. The actual hard hosts have now been
recognized as a cocktail-party prism and a uniform clique blow-up of the
crown. See [the exact proofs and independent exhaustive audit](exact-double-families.md).
The family-only recovery route avoids all remaining brute-force search.
