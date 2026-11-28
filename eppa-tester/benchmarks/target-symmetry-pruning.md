# Generic target-symmetry pruning

For a candidate selection S, put u ~ v if the transposition (u v) on S,
fixing every other vertex of S, extends to an automorphism of the host H.
Include equality. This is an equivalence relation: if the swaps (u v)
and (v w) lift, so does their conjugate (u w). Every permutation of a
class, acting identically on S outside that class, therefore lifts.

At a recursion node of the existing partial-isomorphism search, let p
be the current partial map and consider choosing a target t for a new
source x. If t and t' are unused targets in the same class, the lifted
transposition (t t') fixes the image of p pointwise and permutes S.
Postcomposing by it gives a bijection between the entire continuation
trees for x -> t and x -> t'. A partial map extends to an ambient
automorphism iff its postcomposition by an ambient automorphism
extends. Hence the extension decision in the two trees is identical,
including all possible further domains. Testing one unused target per
class suffices. This does not assume S is EPPA; the classes are computed
using independent exact extension decisions for the full transpositions.

To construct classes, first test whether the two vertices are twins
*in S* (equal adjacency to every other selected vertex). Then verify the
complete transposition of S by the bitset extension algorithm. A
nonextendible transposition does not identify the vertices. The
equivalence relation just proved justifies the greedy representative
implementation. The source-domain recursion, failure pruning, found
cache and maximality test are otherwise unchanged.

Only use the optimization for S of order at least 6 in hosts of order
at most 64. The threshold is a performance heuristic, not a mathematical
condition. The unpruned instantiation of the recursion is retained for
candidates without nontrivial classes. Define EPPA_NO_TARGET_SYMMETRY
to compile out this optimization.

## Local prototype, no family shortcuts

All graph6 labels are the actual census labels. The search-only harness
uses explicit generators of the full ambient automorphism group.
Native compilation, no PGO. In a concurrent short trial the following
CPU times were recorded:

| Host | With domain propagation alone | With target symmetry |
|---|---:|---:|
| crown 22 | >15 s (timeout) | 0.166 s |
| crown 24 | >15 s (timeout) | 0.450 s |
| pentagon blow-up 25 | 0.834 s | 0.0216 s |

The generic output agrees exactly with the family descriptions:
the complete missing-matching transversals cover every side-size orbit,
the exceptional matching pair is present, and the two pentagon-blow-up
orbits are the full adjacent fibers and the transversal C5. This verifies
the actual labelled embeddings, not just their sizes.

The early prototype also matches the previous selected masks on R4,
J(6,3), T(7), and all 52 nonempty unlabeled graphs through order 5
(the latter exercise the unpruned path). The complete catalogue
regression disables the exact family shortcuts, independently checks all
19,459 previously completed lists, and compares marked-host
automorphism orbits in both orientations. No previous result is reused
as the search output. The existing disconnected-component reduction
remains in use.

The generic algorithm is valuable beyond these specific families;
it avoids enumerating interchangeable permutations in any selected
twin class whose transpositions lift. It does not prune merely because
two vertices are twins in S, which would be unsound.
