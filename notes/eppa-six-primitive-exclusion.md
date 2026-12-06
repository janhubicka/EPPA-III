# Three exact six-vertex EPPA numbers and exclusion of primitive smaller witnesses

**Further reductions:** [imprimitive block analysis](eppa-six-imprimitive-reduction.md) excludes all maximal blocks of size two and several larger prime block cases.

## Three new exact values

The 40-point orbital graph of primitive group (40,3) from GAP PrimGrp
at commit `4ce779157c2a89b2ef513caf1efb2afb905baf2b` has valency 27
(the complement has valency 12). It gives the following exact labelled
positive witnesses, now checked in the dependency-free verifier:

| graph6 | labelled embedding | complement the host? | distinct nonempty partial maps checked |
|---|---|---|---:|
| `EKa?` | 0,1,11,12,30,34 | yes | 1188 |
| `E}o?` | 0,1,2,9,22,16 | no | 876 |
| `ETr?` | 0,1,5,30,4,8 | yes | 732 |

The actual host graph6 string is embedded in
`scripts/verify-six-witnesses.cpp`. In each case every partial
isomorphism extends to a verified permutation of the entire host.
The published reverse census excluded all witness orders below 40
for these graphs (and their complements). Thus all three EPPA numbers
are exactly 40. These are isolated positive certificates, not an
order-40 vertex-transitive census or a claim that this census is complete.

Four complement classes remain unresolved:
`E}??`, `E{_?`, `EJY?` (upper bound 56), and `E^o?` (upper bound 64).
In particular eppa(6) is still between 40 and 64.

## Exhaustive primitive reduction for E^o?

Let G be E^o?. Any minimum EPPA witness H is transitive: the
automorphism orbit containing the selected six vertices is itself a
witness. Suppose that Aut(H) is primitive. In the action of Aut(H),
all ordered edges of G are in one orbital, all ordered nonedges
in another, and these are both self-paired (the map swapping the endpoints
of any induced two-vertex subgraph extends). Make a new graph H'
on the same vertices with precisely the first orbital as its edges.
Then H' has G as an induced subgraph, and all partial isomorphisms
of G still extend: Aut(H) acts on H'. Hence it suffices to check
single self-paired orbital graphs of primitive permutation groups.

The GAP PrimGrp data at the above exact revision
([`data/gps1.g`](https://github.com/gap-packages/primgrp/blob/4ce779157c2a89b2ef513caf1efb2afb905baf2b/data/gps1.g))
list 188 primitive group classes of degrees 40–63. The input file
SHA-256 is pinned in `scripts/primitive-orbitals-six.py`.
This parser uses the explicit permutation generators, prime-field
affine matrix actions and product/sets constructions; every generated
point action is checked transitive and its computed subdegrees
are compared with the library metadata. Natural alternating/symmetric
and natural projective actions are 2-transitive and cannot distinguish
an edge from a nonedge. Groups with fewer than two self-paired orbitals
are also excluded. Of the 188, the remaining 86 yield 445 oriented
(single symmetric orbital) graph representations, including repetitions.

For an embedding of G in any witness H', whenever two nonempty
subsets of G induce isomorphic graphs, their common-neighbour counts
in H' must be equal. The C++ screen enumerates all injective placements
of the six labelled vertices with adjacency exactly that of G, fixing
the first vertex at label zero (using host transitivity), and prunes
only by this equality. It checks both orientations. There were no
survivors in any of the 890 checks. Positive control EKa? yielded
seven surviving placements, including the verified 40-vertex witness.

Reproduce, using the pinned original upstream file (not vendored here):

    python scripts/primitive-orbitals-six.py gps1.g /tmp/orbital-graphs.txt
    c++ -O3 -std=c++17 scripts/screen-six-orbital-graphs.cpp -o /tmp/screen-six
    /tmp/screen-six /tmp/orbital-graphs.txt
    /tmp/screen-six /tmp/orbital-graphs.txt 'EKa?'

Therefore any witness for E^o? of minimum order less than 64
must be imprimitive. Orders 41,43,47,53,59,61 are ruled out entirely
by this argument, because transitive prime-degree actions are primitive.
This is not an exclusion of imprimitive hosts.

## Further exact restriction: no minimum E^o? witness of order 46,58,62

In any block system for a minimum witness the six vertices lie in
six distinct blocks. In fact, pair equivalence of being in a common
block is constant on all selected edges and all selected nonedges.
If it holds only on edges or only on nonedges, G or its complement
is a union of cliques, which E^o? is not. If all six lie in one block,
the induced graph on that block is a smaller witness: every nonempty
partial map extends to an automorphism stabilizing it. Hence the
selected points are all separated.

Take a maximal proper block system and let P be its primitive
induced action on the blocks. For N=2p, p=23,29,31, there must be
p blocks of size 2. The selected graph E^o? has nonadjacent twins
0,1, so its automorphism swapping 0,1 and fixing the other four
selected vertices induces a nontrivial quotient permutation fixing
four distinct blocks. Thus P cannot be a subgroup of AGL(1,p).
By the prime-degree entries of PrimGrp the remaining possibilities
are M23 (for p=23), the natural alternating and symmetric groups,
and the natural projective actions PSL(3,5) or PSL(5,2) (for p=31).
All are 2-transitive on blocks. The first three kinds are at least
3-transitive.

Since P is 2-transitive, between every two blocks the same bipartite
2-by-2 graph type occurs, allowing swapping both blocks and their
vertices. It is neither empty nor complete because the selected
graph contains both edges and nonedges. The two-edge star is also
impossible: any two selected vertices may be swapped, so the types
of their cross-degrees must agree under the block reversal,
whereas the two sides of such a star have disjoint cross-degree
sets. The possibilities left are a matching, a unique edge, or
a unique missing edge.

In the matching case the parity of the number of edges among one
representative from each of three blocks is independent of those
representatives (switching a representative toggles two edges).
It gives a P-invariant unordered triple colouring. Under a
3-transitive P it must be constant, contrary to G. Under
either natural projective action, the only two triple classes
are collinear and noncollinear. But G has a four-set {0,1,2,5}
with exactly two odd and two even triples. Whichever parity is
assigned to collinear triples, two collinear triples share a pair
of points, forcing all four points collinear: contradiction.

In the unique-edge case, a selected pair must either be the two
distinguished endpoints (edge) or the two nondistinguished ones
(nonedge). A mixed pair would violate the endpoint-swap extension
because their cross-degrees differ. For the unique-missing-edge
case the same assertion follows in the complementary graph.
At a block i, the distinguished endpoints for its pairs with j
and k coincide if and only if the selected adjacencies ij and ik
agree. This coincidence is invariant under the quotient action
on rooted triples. Each remaining P contains an element cycling
any three distinct blocks (in the natural projective actions,
cycle an independent triple by a linear map or cycle three
collinear points using a projective line map; adjust the determinant
on a complement to obtain PSL). Thus the coincidence at each
of three pivots of a given triple is equal. A triple of G with
exactly one or two edges violates this (e.g. {0,1,2}).
All cross-types are impossible, proving the exclusion of
46,58,62 as *minimum witness orders*.

The next step is the other imprimitive block sizes and quotient
actions. No census order was started by these deductions.
