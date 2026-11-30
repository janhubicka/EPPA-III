# Exact recovery of the last two order-32 complementary pairs

The profiling workflow 46195081939 passed the independent small-host oracle,
15,396 extension-decision comparisons, cache tests, six same-label
baseline/candidate comparisons, six complement comparisons and twelve
comparisons to completed checkpoint records. Neither candidate solved
either difficult pair within 18 seconds in either orientation. The
dominant cost was partial-isomorphism enumeration (161–219 million
recursive nodes; 8–10 million ambient extension tests). The two original
sparse graph6 codes, and their actual dense catalogue complements, are
pinned in tests/test_exact_double_families.py.

Both graphs have a simple exact structural explanation. The model
recognizer checks every adjacency, not just graph parameters or a
classification label. Complementing a host preserves its automorphism
group and all EPPA subsets. We describe the sparse orientations below.

## 1. Cocktail-party prism

Let m >= 3. Put V = {0,1} x [m] x {0,1}. Inside a side, two distinct
vertices are adjacent iff their index in [m] differs. Between the sides,
two vertices are adjacent iff both their index and last coordinate
agree. This is CP_m Cartesian K_2, where CP_m is the cocktail-party graph
on 2m vertices.

Edges within a side have 2m-4 common neighbours, whereas the matching
edges between sides have none. The subgraph of the first edge type
has two connected components, precisely the two sides. Every ambient
automorphism therefore preserves or swaps sides, preserves the missing
matching within each side, and respects the cross matching. Conversely,
an arbitrary common permutation of [m], independent common flips of
the last coordinate at each index, and a global side swap are all
automorphisms. These generate the full group.

The three nonedge types are same-side same-index (2m-2 common neighbours),
opposite-side same-index opposite last coordinate (0), and opposite-side
different indices (2). They are distinct for m >= 3. In any EPPA subset,
all edges must lie in one ambient pair orbit, and likewise all nonedges:
the isomorphism of any two selected edges or any two selected nonedges
must extend. Thus:

* A subset contained in one side is always EPPA: its partial
  isomorphisms preserve the missing-pair relation and extend via an
  index permutation and independent flips. It extends to the full side.
* A subset containing a cross matching edge can contain no third
  vertex. A third vertex with a different index gives a same-side
  edge; one with the same index gives incompatible nonedge types.
  The cross matched pair itself is EPPA, since a side swap realizes
  its transposition and the host is vertex-transitive.
* A mixed subset with no cross edge cannot contain a same-side
  missing pair, since its cross nonedges have a different type.
  If it contains a cross same-index opposite-last-coordinate pair,
  a third vertex with a different index creates a cross nonedge
  of the other type. The two remaining same-index vertices are
  forbidden by the previous two cases. This exceptional pair is EPPA
  (swap sides and flip that index).
* All other mixed subsets choose at most one vertex for each index
  across both sides. They induce a disjoint union of two cliques.
  A partial isomorphism respects the equivalence relation given by
  the two cliques, up to a side swap, and induces an injective
  partial index permutation. Extend the latter to a permutation,
  choose the global side swap and choose independent flips to
  realize the prescribed last coordinates. Hence every such subset
  is EPPA. It is maximal exactly when every index is represented.

The full side is maximal because adding a vertex on the other side
produces incompatible edge or nonedge types. The exceptional pairs are
maximal by the preceding argument. In a mixed transversal, the two
side sizes, up to interchange, classify its orbit by the full group
description. Consequently the maximal ambient orbits consist of
one side of size 2m, two exceptional pairs, and one mixed transversal
of size m for each side-size split k,m-k with 1 <= k <= floor(m/2).
There are floor(m/2)+3 orbits. For m=8 the size multiset is
16:1, 8:4, 2:2.

## 2. Uniform clique blow-up of the crown

Let Q be K_{m,m} minus a perfect matching, m >= 3, and replace each
vertex of Q with a complete fibre of size t >= 2, making adjacent
fibres completely joined. This is Q[K_t]. The fibres are exactly the
true-twin classes (equal closed neighbourhoods). The ambient group
therefore consists of lifts of the full quotient group, together
with independent permutations within each fibre. In Q, the connected
bipartition and the missing matching are invariant; its full group
is a simultaneous permutation of the matched indices and a global
side swap.

If a selected subset repeats a fibre, its support must be independent
in Q: otherwise an internal fibre edge can be mapped to an edge joining
distinct fibres, contradicting invariance of the fibre relation. An
independent support in Q is contained in a single side, or consists
of the two endpoints of one missing matching edge. On each such
support the subset induces a disjoint union of cliques. Any partial
isomorphism preserves fibre equality and induces a partial injection
on the selected fibres. In the single-side case this extends by an
index permutation; in the missing-matching case it extends using an
optional side swap. Independent fibre permutations then realize the
original map. Maximal subsets of this kind fill the whole of one side
or fill both matched fibres.

If every selected fibre contributes just one vertex, the subset is
EPPA iff its quotient support is EPPA in Q. Necessity follows by
projecting any ambient extension to Q, and sufficiency by lifting
the quotient extension and applying independent fibre permutations.
In the crown, the two nonedge types (same-side versus missing-matching
cross pair) have m-2 and 0 common neighbours. A support containing a
missing-matching cross pair and a third vertex is therefore not EPPA.
Every remaining support chooses at most one quotient vertex for each
matched index. It induces a complete bipartite graph (allowing an
empty side). Each partial isomorphism respects the sides up to swap
because the same-side relation is nonadjacency including equality,
and so extends by an index permutation and optional side swap.
Such a support can be enlarged to a full transversal. The pure-side
transversals can be enlarged by filling fibres; the mixed full
transversals cannot repeat a fibre because their support is not
independent. They are maximal.

There are therefore floor(m/2)+2 maximal ambient orbits: a full side
of size mt, both matched fibres of size 2t, and the mixed transversals
of size m, one per unordered nontrivial side-size split. For m=8,t=2
the size multiset is 16:1, 8:4, 4:1.

## Independent audits

The exact recognition certificate for each original labelled host is
the two ordered lists of paired fibres; every adjacency is rechecked.
For each orientation we independently enumerate all maximal subsets
which satisfy the necessary common-neighbour invariant for edges and
for nonedges. For each possible choice of the edge and nonedge count,
enumerate maximal cliques in the corresponding admissible-pair graph,
then remove any set admitting a one-vertex extension under any choice.
The result agrees exactly, as labelled subsets, with the expansion
of the constructive orbit description. The structural proofs above
give positivity, so this independently audits exhaustiveness and
maximality, rather than assuming pair invariants suffice generally.

Local independent full-automorphism-group enumeration for m=3,t=2,
both orientations, checked every induced partial injection on every
reported representative: 13,354 recursion nodes. All four actual
32-vertex hosts passed the independent upper-bound audit. For the
cocktail-party prism each orientation has 65,058 labelled maximal
selections, and for the blown crown 65,034. The structural recognizers
and exhaustive pair-invariant audit took 0.409–0.485 seconds per actual
host in the local run. These are diagnostic wall times, not a matched
performance benchmark. The generic solver timed out; no exact speedup
ratio is asserted.

This proof supplies a new independent exact method for the two
remaining pairs; neither incomplete generic search nor experimental
optimization is used to declare them complete. The recovery workflow
checks original alltrans source coverage, both labelled model
recognitions, complement transport, and previous completed checkpoint
records, then changes only the affected compressed shards.

## Final order-36 cocktail-prism pair (m=9)

The last unresolved source pair was identified in diagnostic run 46359487278.
It is covered by Section 1 without new mathematical assumptions. There are
seven maximal ambient orbits: one full side (18 vertices), four mixed
transversals (9 vertices), and two exceptional pairs (2 vertices).
The exact labelled count is 2 + 4^9 - 2*2^9 + 4*9 = 261158: two full
sides, mixed choices of one of four vertices per index excluding pure-side
choices, and four opposite-side pairs per index. Dispatch is restricted to
the two pinned original source graph6 strings, still requiring the entire
adjacency check. The final regression compares the generic solver on m=3,4
in both orientations, exhaustively enumerates the pair-invariant maxima
on both actual hosts, checks seven distinct marked-host canonical forms
and verifies complement transport. Pass 20 uses one compute runner and the
usual independently verified monotone merge, requiring full order-36
completion before committing a checkpoint. The previously verified
1,963,200 graph records are preserved. No other census order or public site
publication is triggered.
