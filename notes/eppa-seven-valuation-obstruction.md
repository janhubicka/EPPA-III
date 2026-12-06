# Twin obstruction and forced partial maps for the seven-vertex problem

The global bounds remain 119 <= eppa(7) <= 224, with eppa(F~r??)=119
by the preceding computer-assisted lower bound. This note identifies
two obstacles to improving the upper bound by the most immediate
modifications of the parity valuation construction.

## 1. The parity valuation construction cannot be shrunk by choosing lifts

Let n be an odd prime, n>=5, and G an n-vertex graph having both a
pair of adjacent twins and a pair of nonadjacent twins. Twins have
identical adjacency to every vertex other than the two of them.

The parity valuation witness has vertices (i,f), where i is in [n]
and f is a binary function on [n]\{i} of fixed parity p, chosen as
the parity of |E(G)|. Distinct-fibre adjacency is f(j)+g(i)=1.
Embed G by one selected valuation f_i in each fibre i.

The natural group A of the construction consists of permutations of
[n] and symmetric shifts on unordered pairs, with even degree at
every vertex. The shift kernel is the binary cycle space of K_n.

**Lemma.** If U is any subgroup of A which extends every partial
isomorphism of the selected G, then U is transitive on the entire
parity valuation graph. In particular, restricting this construction
to an orbit of a carefully chosen subgroup cannot improve its
n*2^(n-2) upper bound.

Proof. The projection P of U to permutations of the n fibres is
transitive, since singleton maps extend. It contains a transposition,
since a full automorphism interchanging twins extends. A transitive
group of prime degree is primitive, and a primitive group containing
a transposition is symmetric. (The graph of conjugate transpositions
has invariant connected components; it is connected, and its edge
transpositions generate the full symmetric group.) Thus P=S_n.

Represent a lift of a permutation pi by a shift d indexed in target
coordinates, so multiplication is (pi,d)(sigma,e)=(pi sigma,d+pi e).
Conjugation by (rho,c) replaces the shift of a lift of tau by
rho d+c+(rho tau rho^-1)c. On edges fixed setwise by the conjugate
transposition, the last two terms cancel.

Let tau interchange adjacent twins and sigma interchange nonadjacent
twins. The lifts of these full automorphisms of the selected graph
have prescribed shifts on all pair coordinates. On the swapped
edge the shift equals the adjacency bit of the twins: one for tau
and zero for sigma. On every disjoint edge the shift is zero, since
both selected valuations there are fixed.

Choose an element of U projecting to a permutation conjugating tau
to sigma. Conjugate the first lift by it and compare with the second
lift. Their quotient is in the shift kernel K of U. Its shift equals
one on the sigma pair and zero on each disjoint edge. Hence K
contains a nonconstant symmetric shift.

The kernel K is invariant under S_n by conjugation. A nonconstant
symmetric shift has a nonconstant row: if each row were constant,
symmetry would make all rows equal. The image of K on the row of
such a vertex is a permutation-invariant subspace of the even-weight
binary vectors on n-1 positions. Adding a nonconstant vector to its
image under a transposition of two coordinates of unequal values
gives a vector of weight two. Permuting these coordinates gives
all weight-two vectors, which span the even-weight space. Therefore
the row image is the full even-weight space. By symmetry this holds
in every fibre. K acts transitively on each fibre and U transitively
on the fibres, completing the proof.

All three upper-bound targets F~a??, FJY?? and F~z_? have adjacent and
nonadjacent twins. The lemma explains why a search for a smaller orbit
of the standard parity group cannot help for these targets. It does
not prove a lower bound of 224 for arbitrary witnesses, nor does it
exclude using a larger automorphism group not preserving this
valuation description.

## 2. Forced maps on six vertices

Suppose a minimum witness has an invariant partition into exactly
seven blocks. By the transversal lemma each selected vertex is in
a different block. The quotient acts transitively and contains a
transposition (a twin swap). Thus it is S7.

Write Gamma for the automorphism group, K for its block kernel,
and B_i for the block containing selected vertex i. We consider the
possibility that K is not transitive on some B_i, including the case
K=1.

Every six-vertex partial isomorphism f of G determines a unique
permutation pi of the seven blocks: the omitted domain and image
points must correspond. Thus in any faithful S7-action refining the
original seven blocks, the image of the selected point over i under pi
is forced for all i in dom(f).

This gives a finite groupoid. Its objects are the seven indices.
For every six-point map add the arrows i -> f(i) labelled by pi.
Composition multiplies permutation labels. For a representative i
of a connected component, let H_i be the subgroup of the point
stabiliser S6 consisting of labels of paths from i to itself.
Any possible selected point in a faithful action must be fixed by H_i.
All other selected points in the component are determined by its image
under the arrows.

Here the components and the orders of H_i are:

| Graph | Components | Orders of H_i |
|---|---|---|
| F~a?? | {0}, {1,2,3}, {4,5,6} | 12,12,12 |
| FJY?? | {0,5,6}, {1,2,3,4} | 48,36 |
| F~z_? | {0,1,2}, {3,4,5}, {6} | 12,12,36 |
| F~r?? | {0,1}, {2,3,4,5}, {6} | 24,12,48 |

These data alone eliminate all nontrivial faithful refinements for
FJY??. The point stabiliser L of any such transitive S7 action is a
subgroup of S6, and the conjugacy class of L must contain an overgroup
of each H_i. Its order must be a multiple of lcm(48,36)=144 dividing
720. The possibilities are 144 and 720. A subgroup of order 144 would
have index five in S6. Such a subgroup cannot exist: the coset action
would give a nontrivial homomorphism S6 -> S5, whose kernel is either
trivial or contains A6. Neither can give a transitive degree-five
action. The order-720 case is the original seven blocks.

For the other targets we enumerate all overgroups L of each H_i in
S6. Starting with H_i, adjoin one permutation at a time; it suffices
to choose one representative of each double coset LgL. Compute
generated subgroups by exact multiplication, identify conjugacy
classes, and intersect the lists across the components. Retain
indices r=[S6:L] with 1<r<32, since 7r<224.

For every surviving class form the coset action S7/L, with the
projection of a coset pL to p(0). For each component representative,
enumerate points over its index fixed by H_i, and transport them
along the forced arrows. The following table gives the total number
of configurations after these constraints:

| Graph | Order 7r | Configurations |
|---|---:|---:|
| F~a?? | 42 | 1 |
| F~a?? | 70 | 1 |
| F~a?? | 105 | 1 |
| F~a?? | 140 | 8 |
| F~z_? | 70 | 1 |
| F~z_? | 140 | 8 |
| F~r?? | 105 | 1 |

In each case test the ordered pair orbitals. For a genuine witness
the selected edges and nonedges must each lie in one self-paired
orbital, and these two orbitals must be distinct. For a faithful
proper quotient of a minimum witness they must instead be the same
orbital: otherwise the quotient would already be a smaller witness.
In the latter case also test every maximal partial map by exact
intersection of transporter sets in S7. A partial map is maximal
when no one-point extension exists; testing maximal maps suffices
because every partial map extends to some maximal map on G.

No configuration survives either test. This is a complete finite
enumeration for these specified actions, with no search cap and no
external permutation group catalogue.

## 3. Consequence for nonfaithful seven-block witnesses

The K-orbits form an invariant refinement of the seven-block
partition. If there are r>1 K-orbits in one block, there are r in
every block. The action on these 7r refined blocks factors through
Gamma/K=S7 and is transitive. All selected points project to
distinct refined blocks. This is one of the faithful coset actions
above; the action is faithful because it maps onto the original
faithful action on seven blocks.

If r=m, where m is the original block size, then K fixes every
host point and is trivial. If r<m, the refined action is a proper
quotient of the witness. Both cases have been excluded by Section 2.

Thus for all four targets, in any minimum witness of order <224
admitting a seven-block invariant partition, the block kernel is
transitive on each block. This considerably simplifies the seven-block
case: only transitive fibre kernels, not arbitrary local quotient
actions, remain. No claim is made about partitions with more than
seven blocks.

Reproduce the finite groupoid and coset calculations with

    python scripts/seven-forced-six-maps.py

using Python 3 and numpy. The constituent overgroup and coset
computations were executed locally using exact permutation tables.
No new large census, numerical pruning, or publication was performed.
