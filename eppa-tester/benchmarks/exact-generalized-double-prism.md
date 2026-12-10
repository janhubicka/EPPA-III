# Exact recovery of the order-42 generalized double cocktail prism

The degree-20 shard 62 contains one complement pair that reached the
90-second host cap in pass 106 and again in the targeted pass-107 retry.
Both attempts completed the other 4,095 pairs and produced the same two
timeout records.

## Fully recovered model

Let V = {0,1} x [m] x [t].

Vertices on one side are adjacent exactly when their indices differ.
Opposite-side vertices are adjacent exactly when their indices agree and
their coordinates differ. Thus each side is a complete m-partite graph with
fibres of size t; corresponding fibres are joined by K(t,t) minus the
coordinate matching.

For the timed-out source pair, (m,t)=(7,3). Edges with a positive number of
common neighbours recover the two sides. Within-side nonadjacency recovers
the fibres. Cross adjacency pairs the fibres, and the unique cross
nonneighbour recovers each coordinate matching. The recognizer reconstructs
all of this and then checks every adjacency. Both original source labels are
pinned before census integration.

Every automorphism is a common permutation of the indices, an independent
common permutation of the coordinates at each index, and an optional global
side swap. Conversely, all of these maps are automorphisms.

## Exact maximal selections

The two edge types and three nonedge types have distinct common-neighbour
counts. Any selected edges, and independently any selected nonedges, must
belong to one ambient pair orbit: the isomorphism between two such pairs must
extend. This leaves exactly:

* one full side;
* one same-coordinate cross nonedge;
* at one index, one vertex from every coordinate pair using both sides
  (an induced three-vertex path when t=3);
* one vertex at every index using both sides, with the two side sizes
  considered up to global swap.

Partial isomorphisms of a full side preserve its fibre equivalence relation.
Those of a mixed transversal preserve its two clique sides, up to the global
swap. The three-vertex path extensions are precisely the dihedral symmetries
induced by the common coordinate permutations and side swap. The cross pair
is immediate. Hence all listed selections are EPPA, and the pair-orbit
obstruction proves maximality.

For (7,3) the orbit-size multiset is 21:1, 7:3, 3:1, 2:1. There are

2 + 7*3 + 7*(2^3-2) + 6^7 - 2*3^7 = 275627

labelled maximal selections.

## Independent gates

The regression suite compares the formula with the unchanged generic solver
on the smaller (3,3) model in both orientations. On each original 42-vertex
source label it independently enumerates every maximal set allowed by the
edge/nonedge common-neighbour invariant and requires exact equality with all
275,627 structurally generated labelled maxima. It also checks exact
source-label complement grouping and canonical transport, and rejects every
one-edge perturbation of the small model.

The C++ solver remains byte-for-byte at
1d2b46c74aae8343dac3fc66bebd38a9e78d2cba; this is a pinned, fail-closed
Python structural certificate before the generic fallback.
