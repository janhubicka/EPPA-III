# Adversarial solver audit and diagnostic builds

## Build modes

Normal builds retain portable optimized code, with expensive internal checks
disabled. Mandatory parser/I/O failures and contradictory search-cache
states are fatal regardless of NDEBUG.

```sh
make NAUTY=1 SANITIZE=1 SANITY=1 test-json
make NAUTY=1 SANITY=1 test-json       # no sanitizer overhead
make NAUTY=1 NATIVE=1                 # normal optimized release
```

SANITIZE enables AddressSanitizer, UndefinedBehaviorSanitizer and
float-cast-overflow checking, with fatal/nonrecovering diagnostics, symbols
and frame pointers. Non-PIE sanitizer executables avoid intermittent Linux
ASan shadow-memory placement failures. SANITY enables internal checks,
including partial-map consistency, domain/image counts, adjacency-cache
consistency, comparison to the legacy extension decision for hosts of
order <=10, symmetry-pruning comparison on hosts <=12, and an independent
exhaustive oracle for the complete thresholded output on hosts <=7.
The oracle enumerates all partial induced isomorphisms, checks extension
using the legacy recursion, propagates bad sets upward, and independently
uses the full enumerated automorphism group to quotient maximal sets.
Configuration stamps force recompilation on changing diagnostics.
PGO is separate and remains optional.

## Findings and repairs

* Graph6: require canonical order encoding, exact payload length, valid
  alphabet, zero padding and exactly one record per file. Accept an
  optional standalone graph6 header. Reject oversized and malformed inputs.
* GAP: parse bounded integers before narrowing; reject invalid grammar,
  negative vertices, self-loops and trailing garbage.
* Coordinate format: reject malformed nonblank rows, missing brackets,
  bad/overflowing indices, nonfinite/out-of-range coordinates, nonpositive
  weights and trailing fields. The supported coordinate magnitude is 1e12
  to keep rounded drawing coordinates/lengths within signed 64-bit bounds.
  Reject score overflow/underflow. Duplicate undirected edge mentions
  remain allowed, as in the historical coordinate format.
* Supplied group: previously even [] could be silently accepted on a
  symmetric nonhomogeneous host, producing a list modulo a proper subgroup.
  Strictly parse disjoint cycle lists, reject nonautomorphisms, and compute
  the full group independently. With nauty, supplied generators are valid
  hints and supplemented by full nauty generators; without nauty the full
  group is enumerated. The latter can be very costly on symmetric hosts;
  native nauty is recommended. Appending generators can change drawing
  variant order in score ties, not the exact ambient orbit list.
* JSON: enforce nonempty valid selections, no literal duplicates, and
  publish only a fully written file by atomic same-directory rename.
  Reject device, directory and symlink destinations. On failure an old
  destination remains unchanged; callers must check the exit status.
  SVG and metadata stream failures are fatal instead of silently ignored.
* CEGAR: repeated obstruction insertion and a missing nonempty
  unthresholded transversal are impossible states and now fail immediately.
* Generic search: the completed-candidate cache represents all verified
  extensions of each representative; one-vertex maximality is sound by
  heredity. The union of domain and image of a partial map can only be used
  as a cache hit when it is itself verified (or enlarged by vertex 0).
  Domain propagation preserves exactly the admissible unused images.
  Liftable target swaps induce a bijection between continuation trees;
  no pruning is done merely on equal induced neighborhoods. Independent
  small-host oracle, both generic solvers and the saved census cover these
  arguments experimentally. These checks are not a formal proof of C++.
* Native indexing: reject malformed graph6 and verify every returned
  labelling is a permutation and every generator preserves adjacency.

Limitations: the original GAP edge-list format cannot express isolated
vertices after the largest endpoint; graph6 or the coordinate format
should be used instead. The native nauty library is a system dependency
and is not itself recompiled with sanitizers in the CI test. A process
killed during a write may leave an uncommitted sibling temporary file.
The JSON format certifies a completed mathematical search, not an
independently checkable proof of every maximality assertion.


## Follow-up audit

The graph6 host EQ_O (two disjoint P3s) has a minimal obstruction
inducing 3K1. All six embeddings fail EPPA; only four are
themselves minimal, the other two contain smaller obstructions.
The original report counted 4/6 and wrongly said "not strict".
Count all embeddings containing a minimal obstruction. This fixes
reporting, not the maximal-witness search or the saved catalogue.

Preserve the historical supplied-generator ordering when a bounded
product enumeration certifies that the supplied group contains all
authoritative generators. A positive result proves equality;
reaching the 100,000-permutation cap only means the test did not
certify equality, so augment conservatively. The non-nauty backend
uses the same check against the entire independently enumerated group.

The Python reader additionally rejects noncanonical graph6, duplicate
JSON keys, nonfinite JSON constants, and an unthresholded empty list.

The legacy shell driver now waits for every launched child PID, including
children that finish before the next scheduling pass, and rejects duplicate
output basenames. The previous job-counting loop could lose a failed child.
