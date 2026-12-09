# Exact recovery of the order-42 generalized cocktail prism

The persistent degree-19 shard 133 contains one complement pair that timed
out under the unchanged frozen solver in both pass 88 and the targeted retry
in pass 89.  Both attempts completed the other 4,095 pairs in the shard and
produced the same two timeout records.  The sparse original source label has
42 vertices, degree 19 and 399 edges.

## Model and full automorphism group

Let `m >= 3` and `t >= 2`.  Put

`V = {0,1} x [m] x [t]`.

Two vertices in one side are adjacent exactly when their indices in `[m]`
differ.  Vertices in opposite sides are adjacent exactly when both their
index and coordinate agree.  Thus each side is a complete `m`-partite graph
with fibres of size `t`, and the two sides are joined by a perfect matching.

The two edge types have respectively `t(m-2)` and zero common neighbours.
The positive-common-neighbour edges therefore recover the two sides.  Within
each side, nonadjacency recovers the fibres, and the cross edges recover the
coordinate matching.  Consequently every automorphism is a common
permutation of the `m` indices, an independent common permutation of the `t`
coordinates at each index, and an optional global swap of the two sides.
Conversely, all these maps are automorphisms.  The recognizer reconstructs
these objects and then checks every adjacency, so graph parameters alone can
never activate the reduction.

For the timed-out source pair, `(m,t)=(7,3)`.  Both original catalogue labels
are pinned before census integration, and each must pass full recognition.

## Exact maximal EPPA selections

The three nonedge types are: two distinct coordinates in one fibre, with
`t(m-1)` common neighbours; opposite sides at one index but different
coordinates, with zero common neighbours; and opposite sides at different
indices, with two common neighbours.  These are distinct.  Any two selected
edges, and any two selected nonedges, must lie in one ambient pair orbit,
because the isomorphism between them must extend.

It follows exactly as in the size-2 cocktail-prism proof:

* A subset contained in one side is EPPA and extends to the full side.
  Partial maps preserve the fibre relation and extend using the group above.
* A cross matching edge is maximal EPPA: any third vertex introduces the
  other edge type or incompatible nonedge types.
* A cross pair at one index with two different coordinates is maximal EPPA.
  Any third vertex introduces a second nonedge type.  The pair itself extends
  by swapping sides and a coordinate permutation.
* Every other mixed EPPA subset contains at most one vertex at each index.
  It is a disjoint union of two cliques.  Its partial maps extend by a common
  index permutation, coordinate permutations and, if required, the side
  swap.  It is maximal exactly when all indices occur and both sides occur.

Hence the maximal ambient orbits are one full side of size `mt`, two kinds of
cross pair of size 2, and one mixed transversal of size `m` for every
unordered nontrivial side split.  For `(7,3)` the orbit-size multiset is
`21:1, 7:3, 2:2`.

There are

`2 + mt^2 + (2t)^m - 2t^m`

labelled maximal selections: two full sides, all same-index cross pairs, and
all mixed transversals.  The order-42 value is 275,627.

## Independent gates

The regression suite compares the formula with the unchanged generic solver
on the smaller `(m,t)=(3,3)` model in both orientations.  On each actual
42-vertex source label it independently enumerates every maximal set allowed
by the edge/nonedge common-neighbour invariant and requires exact equality
with all 275,627 structurally generated labelled maxima.  It also checks the
original source-label complement pairing, exact canonical transport, and
rejects every one-edge perturbation of the small model.

The C++ solver remains byte-for-byte at
`1d2b46c74aae8343dac3fc66bebd38a9e78d2cba`.  Only the pinned, fail-closed
Python structural certificate runs before its generic search.
