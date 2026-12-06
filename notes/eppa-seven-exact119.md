# The exact EPPA number of F~r?? is 119

**Theorem.** Let G be the graph with vertices 0,...,6, a K4 on 0,1,2,3,
two nonadjacent vertices 4,5 joined to both 0 and 1, and an isolated
vertex 6 (graph6 F~r??). Then eppa(G)=119. Consequently
119 ≤ eppa(7) ≤ 224.

This is a computer-assisted theorem, conditional only on the finite
catalogue and exclusion results used in the [six-vertex paper](eppa-six.tex)
and the [previous proof through order 107](eppa-seven-refined-lower.md).
The latter note already gives the explicit 119-point orthogonal witness.
Here we finish the remaining orders 108,...,118. No new vertex-transitive
graph census is needed.

## 1. Two orbital valency bounds

Suppose H is a minimum witness, and Γ=Aut(H). The chosen seven vertices
lie in one Γ-orbit; minimality makes H transitive. All selected ordered
edges belong to one self-paired orbital E, and all selected ordered
nonedges belong to another self-paired orbital F. They are distinct.
The graphs on H's vertex set with edge relations E and F are themselves
EPPA witnesses of G and its complement, respectively: every original
extension preserves both orbitals.

Write d_E,d_F for their valencies. We prove

    d_E ≥ 33,    d_F ≥ 56.                                  (1)

The second inequality follows by fixing selected vertex 6, which is
adjacent in the F-graph to the other six selected vertices. Its
neighbourhood witnesses their induced subgraph, whose EPPA number is
56 by the six-vertex theorem (complement of E}??).

For the first inequality, use the E-graph. Let x_t count host vertices
whose adjacency profile to the seven selected vertices is t, a bitmask
in [0,127]. Let l_t be the number of selected vertices with profile t.
Then x_t≥l_t. Write I(U)=sum_{t⊇U}x_t for the common-neighbour count
of the selected set U. Isomorphic induced selected subgraphs have equal
I(U). In fact these unmarked equalities imply every marked adjacency-cell
equality, by inclusion-exclusion:

    C(U,p) = sum_{W⊆U\p} (-1)^|W| I(p∪W).

The selected vertices 1,...,5 lie in the cell C({0,6},{0}) and induce
D{_, whose EPPA number is 27. Fixing 0 and 6 shows C({0,6},{0})≥27.
The following exact integer certificate proves

    11 d_E ≥ 11*27 + 60 = 357,

and thus d_E≥33. The coefficients of the common-neighbour equalities
I(U)-I(V)=0, with U,V encoded as bitmasks, are recorded in
scripts/verify-seven-lower119.py. The verifier checks each equality by
exhaustive isomorphism, and the coefficient of every x_t on the
left of the combined lower-bound expression is at most 11 if bit 0
of t is set, and at most zero otherwise. The remaining nonnegative
coefficients applied to l_t contribute exactly 60. All arithmetic
is integer; an LP solver is unnecessary for verification.

## 2. A new block-orbital reduction

Use the transversal lemma and pointwise-block-stabiliser lemma of the
six-vertex paper. For any nontrivial invariant block partition in a
minimum witness, the seven selected vertices belong to different blocks:
if one selected pair type is identified, G or its complement is a union
of cliques, and if all are identified, restriction to one block gives
a smaller witness. Both alternatives are impossible. Furthermore all
selected ordered block pairs belong to a single self-paired quotient
orbital L. Otherwise the quotient graph defined by the projected edge
orbital would be a smaller witness. This observation applies to
nonmaximal invariant partitions as well.

Choose a maximal proper block system with b≥7 blocks of size m≥2.
The quotient P is primitive. Let D be the subdegree of L. The two
host orbitals E and F both project onto L. For a fixed unordered block
pair in L let e_E,e_F count its cross edges in the respective orbital
graphs. These counts do not depend on the block pair. Counting edges
over all bD/2 block pairs gives

    d_E = e_E D/m,   d_F = e_F D/m,
    e_E+e_F ≤ m^2,   m divides e_E D and e_F D.              (2)

In particular mD≥89. If m=2 and b≤56, then D≤55 and d_F≥56
forces e_F≥3. Consequently e_E≤1 and d_E≤55/2<33: impossible.
This removes every two-block-size case at orders 108,110,112 without
enumerating any lift.

Another useful consequence is that for (m,b)=(4,28) the only possible
quotient subdegree is D=27 (see the catalogue checks below). Because
gcd(4,27)=1, both valencies are multiples of 27. Inequality (1) would
force d_E≥54 and d_F≥81, whose sum exceeds 4*27. This entire block
shape is excluded.

We repeatedly use the following facts about a block B. Let L_B≤S_m
be the permutation group induced by its setwise stabiliser, K the
global block kernel and K_B its image on B. Write R_B for the
image of the pointwise fixer of B in P_B. The map P_B/R_B is a
quotient of L_B. If R_B is doubly transitive on the other blocks,
the pointwise-block lemma excludes H. In a natural alternating or
symmetric quotient, unless R_B contains the alternating subgroup
A_(b-1), it is trivial. If b≥m+2 in a natural quotient, the simple
A_(b-1) has order exceeding m!, so it is contained in R_B.

The twin transpositions (0 1), (2 3), (4 5) of G all fix the five
remaining selected vertices. Any quotient P must realise them on
the selected blocks. We use this condition to exclude several
small primitive actions.

## 3. Finite geometry without enumerating block lifts

### Binary affine kernels

For an injective affine representation of the seven selected vertices
by points over F2, let W be the six-dimensional space of even subsets
of the selected vertices, with addition symmetric difference. The
kernel K of the map sending an even subset to the sum of its points
is invariant under partial isomorphisms: for any x∈K every selected
subset inducing an isomorphic graph must also belong to K.
No two-element subset belongs to K, by injectivity.

Enumerating the subspaces of W by adjoining vectors, and checking
these two necessary conditions, gives just

    {0},    {0,15},    {0,63}

in bitmask notation. These correspond to no dependence, the four
clique vertices forming a dependence, or the six nonisolated vertices
forming a dependence. The affine span therefore has dimension at least
five. This immediately excludes all affine primitive quotients on 16
points (F2^4).

### Symplectic action on 36 quadratic forms

The degree-36 primitive action of Sp(6,2) is its action on the
36 plus-type quadratic forms with fixed nonsingular alternating polar
form B. This standard action is doubly transitive: after fixing one
plus-type form Q, the stabiliser is its orthogonal group, transitive on
the 35 nonzero singular vectors. It is faithful and has order 1451520,
so it is the unique degree-36 action of that order in the pinned
catalogue.

Identify these forms with singular vectors v, using Q_v(x)=Q(x)+B(v,x).
The induced transformations on v are affine symplectic. By transitivity
we may take selected point v_0=0. Thus Q(v_i)=0 for all i.
For any selected triple, the invariant value

    B(v_i+v_j, v_i+v_k)

depends only on its induced graph, hence on its number of edges.
The sum of these values on the four triples of any four-set is zero.
The verifier checks all sixteen binary assignments to the four triple
types. Only the two constant assignments, edge parity, and its
complement satisfy this four-point identity.

Their respective polar ranks on the six formal differences, in
the order constant zero, parity, complemented parity, constant one,
are 0,4,2,6. The kernel of the actual difference map must be one
of the three invariant binary kernels above, lie in the polar radical,
and be totally singular for the quadratic form with all six formal
basis vectors singular. If its quotient has dimension d and polar
rank r, embedding in the nonsingular six-dimensional alternating
space requires 2d-r≤6 (the radical is contained in its orthogonal
complement).

The exact checks leave only the constant-one case with zero kernel.
But its form is Q(x)=binomial(weight(x),2) mod 2 on six binary
coordinates and has 28 singular vectors, not 36. It is minus type.
Thus the degree-36 action cannot realise the partial maps of G.

### Affine action on 27 points

In an affine action on F3^3, a nonidentity affine transformation
fixing five points must have an affine plane as its fixed set.
Apply this to the three twin transpositions. The three fixed planes
are distinct: each contains a pair moved by another. Two such planes
intersect in the line containing the third twin pair and vertex 6.
In particular 0,1,6 are collinear. Every triple formed by vertex 6
and an edge of G on 0,...,5 induces the same graph as 0,1,6.
Therefore all such triples are collinear. Connectivity of G[0,...,5]
forces all seven points to lie on one line through 6, a contradiction.

### Projective plane actions

Collinearity is a triple invariant. Checking the sixteen assignments
of collinearity to the four triple types, and merging any two triples
that share two points into one line, leaves just two assignments:
no collinear triples, or all triples collinear. The verifier checks
this with elementary set operations.

In a projective plane action over F3 or F7, a nonidentity projective
transformation fixing five selected points is impossible in the first
case: four are in general position and determine a projective
transformation. In the second case all seven selected blocks lie on
one line. Over F3 the line is too small. Over F7 restrict H to the
union of the eight blocks on that line; any extension of a partial
map of at least two selected vertices preserves the line, since two
points determine it. A singleton map extends by using the swap of
source and target (or the identity). This smaller witness contradicts
minimality. Thus these projective plane quotient actions are excluded.

## 4. Catalogue exclusions and ordinary block shapes

We use the pinned GAP PrimGrp file specified in the six-vertex note.
The new verifier checks the entries and subdegrees needed below.
A projective line action PGL(2,q) fixes at most two points for any
nonidentity element; for semilinear PΓL(2,8) the corresponding bound
is three. Affine prime-degree actions fix at most one point. Natural
alternating and symmetric actions are handled by the pointwise-block
lemma unless specifically discussed.

| Order | All possible (m,b), b≥7 and m≥2 |
|---:|:---|
| 108 | (2,54), (3,36), (4,27), (6,18), (9,12), (12,9) |
| 109 | none |
| 110 | (2,55), (5,22), (10,11) |
| 111 | (3,37) |
| 112 | (2,56), (4,28), (7,16), (8,14), (14,8), (16,7) |
| 113 | none |
| 114 | (2,57), (3,38), (6,19) |
| 115 | (5,23) |
| 116 | (2,58), (4,29) |
| 117 | (3,39), (9,13), (13,9) |
| 118 | (2,59) |

For (3,36), (2) requires D≥30. The non-natural degree-36 catalogue
entries other than Sp(6,2) have subdegrees at most 25 (the actions
on two-subsets of nine letters have subdegrees at most 21).
Sp(6,2) was excluded in Section 3. For (4,27), D≥23: the
non-affine, non-natural entries have subdegrees 10 and 16.
The affine actions were excluded in Section 3. For (6,18),
(8,14), (3,38), and prime quotient degrees 19,29,37,59, the
only alternatives to natural actions are projective line or
prime-affine actions, eliminated by the five fixed points.

For (9,12), the non-natural quotient alternatives are M11, M12,
and projective line actions. The projective line actions are
excluded. In the two Mathieu actions the point stabilisers are
respectively PSL(2,11) and M11, both simple and doubly transitive
on the other 11 points, and each has order divisible by 11, which
does not divide 9!. Hence R_B contains the point stabiliser.
For (5,22) and (5,23), use the simple point stabilisers PSL(3,4)
and M22 in the corresponding Mathieu groups; each is doubly
transitive on the other blocks and has order exceeding 5!.
This also applies to the outer extension of M22, since its point
stabiliser contains PSL(3,4) as a normal simple subgroup.

For (12,9) and (13,9), the non-natural quotient actions on nine
points are affine on F3^2 or contained in PΓL(2,8). None has
a nonidentity permutation fixing five points. In the natural
actions the only alternative to the pointwise-block lemma is
a quotient A8 or S8 of the transitive local group L_B. This is
impossible: imprimitive groups of degree 12 embed in wreath
products with factors of degrees at most six, so their orders
are not divisible by seven. The primitive non-natural degree-12
entries also have orders not divisible by seven. In degree 13
the non-natural groups are affine prime-degree or PSL(3,3);
their orders do not allow A8 as a quotient. The natural groups
A_m,S_m have no such quotient.

For (2,57), D≥45 excludes the degree-57 entry PSL(2,19), with
maximum subdegree 30. The projective plane alternatives PSL(3,7)
and PGL(3,7) were excluded in Section 3. Natural actions are
impossible by the pointwise-block lemma. For (9,13), the
non-natural alternatives are prime-affine or PSL(3,3) on the
projective plane; these were excluded above. The remaining shapes
(2,58), (3,39) have only natural quotient actions and are eliminated.

For (7,16), the only non-natural quotient groups in the catalogue
are affine groups on F2^4. These cannot accommodate the selected
affine dependence kernels established in Section 3. The natural
groups satisfy the pointwise-block lemma.

This leaves only (10,11), (14,8), and (16,7), treated next.

## 5. The three exceptional local actions

### (m,b)=(10,11)

The non-natural degree-11 quotient groups are prime-affine, PSL(2,11)
and M11. Their nonidentity elements fix fewer than five points
(the exhaustive degree-11 check already appears in the preceding
lower-bound proof). For a natural quotient, if the pointwise-block
lemma fails, R_B=1. The transitive local group L_B≤S10 maps onto
A10 or S10. By order and normal subgroup considerations this map
is an isomorphism: S10 has no quotient A10. Thus K_B=1, and
transitivity of the block action implies K=1.

The faithful action is the action of A11 or S11 on ordered pairs
of distinct letters: the degree-10 action of its point stabiliser
is the natural one, up to relabelling (automorphisms of A10 and
S10 preserve the natural action). A11 and S11 have identical
pair orbitals here, since two ordered pairs use at most four letters
and a permutation on unused letters can change parity.

The possible cross-first-coordinate orbital valencies are at most
9 (same second), 1 (reversal), 18 (one cross equality, even combining
the two possible directions), and 72 (disjoint pairs). Both E and F
must be the disjoint-pair orbital by (1), contradiction.

### (m,b)=(14,8)

A nonidentity affine map on F2^3 fixes at most four points;
the projective line groups on eight points fix at most two.
The natural A8 cannot realise a transposition on seven selected
blocks, since the eighth block is necessarily fixed. Thus P=S8.
If the pointwise-block lemma fails, R_B=1 and L_B maps onto S7
with kernel K_B.

Let r be the number of K_B-orbits on the fibre. Since K_B is
normal in the transitive L_B, these orbits have equal size, so
r∈{1,2,7,14}. Refine the original partition by K-orbits;
P=S8 acts on the refined blocks.

* r=2: the action of S7 on two labels is its sign action.
  The refined action is the coset action of S8 on A7. The
  invariant partition into two parity classes contradicts the
  transversal lemma.
* r=7: the degree-seven action of S7 is faithful and natural.
  The refined action is on ordered distinct pairs of eight
  letters. The first- and second-coordinate invariant partitions
  each separate the selected vertices. All selected pairs
  of refined blocks must be in a single self-paired orbital.
  Reversal permits at most two; a single cross equality permits
  at most three (each pair has at most two partners in such
  a clique); disjointness permits at most four. The same-first
  and same-second orbitals are forbidden by transversality.
* r=14: K_B=1. The faithful action is on cosets of an order-360
  subgroup of the point stabiliser S7. Such a subgroup is
  intransitive on seven letters (7 does not divide 360);
  its orbit sizes must be 6+1 because every other intransitive
  partition has product of factorials smaller than 360.
  It is therefore A6, contained in the even permutations.
  Again the coset action has an invariant partition into
  two parity classes.

It remains r=1, so K_B is transitive. The primitive degree-14
groups cannot have S7 as a quotient, by their catalogue orders
and the normal subgroups of natural groups. If L_B is imprimitive
on seven blocks of two, its internal kernel is a 2-group and
maps trivially to S7. The quotient map therefore factors
through a subgroup of S7, necessarily isomorphically; K_B
fixes all seven smaller blocks, contradiction.

If L_B is imprimitive on two blocks of seven, let L_0 preserve
both of these blocks. Transitivity of K_B means it contains
an element swapping these two blocks, so L_0 still maps onto
S7 and K_B∩L_0 is transitive on each block. The two coordinate
kernels in L_0≤S7×S7 commute. Their images under the map to S7
are normal, commute, and are equal: conjugation by the
block-swapping element of K_B interchanges them without changing
their quotient images. The images are thus abelian normal
subgroups of S7 and are trivial. The quotient map factors
through each coordinate projection, which must be S7 and
map isomorphically onto it. Thus K_B∩L_0 fixes both blocks
pointwise, contradiction.

### (m,b)=(16,7)

The primitive quotient contains an actual transposition, since
all seven blocks are selected, so P=S7. If the pointwise-block
lemma fails then R_B=1, and L_B maps onto S6 with kernel K_B.
The number of K_B-orbits divides 16, hence is 1,2,4,8 or 16.
The case 2 gives the invariant parity partition, as above.
There is no transitive action of S6 of degree 4, 8 or 16:
degree 4 is impossible by normal subgroups; degree 8 would
require a subgroup of order 90 and degree 16 one of order 45.
A subgroup of either order contains a 5-cycle. If intransitive
on six letters it is contained in a point stabiliser S5,
whose order is not divisible by 90 or 45. Order 45 cannot
be transitive on six letters; order 90 cannot be imprimitive
(the possible wreath products have orders prime to five),
nor primitive by the degree-six catalogue (orders 60,120,360,720).
Therefore K_B is transitive.

There is no transitive degree-eight group mapping onto S6:
the primitive entries, other than A8,S8, have orders prime
to five; A8,S8 have no such quotient, and the imprimitive
wreath products have orders prime to five. An imprimitive
degree-16 local group with eight blocks of two would have
its internal 2-group in the kernel and would factor through
such a transitive degree-eight group, impossible. The
four-blocks-of-four case has order prime to five. For two
blocks of eight, use exactly the two-coordinate-kernel argument
in the preceding case; the quotient map would factor through
a transitive degree-eight group, again impossible.

Consequently L_B is primitive. In the degree-16 catalogue
the non-natural entries are affine. Any quotient S6 kills
the normal translation subgroup, so its order requires the
local group order to be divisible by 16*720. Only the entries
2^4:GL(4,2) and 2^4:S6 satisfy this. The first linear group
GL(4,2)≅A8 is simple and has no quotient S6. Hence

    L_B = 2^4:S6,    K_B = 2^4

in its affine action, and K_B acts regularly as translations.
The induced action of P_B≅S6 by conjugation on K_B is faithful.

For any distinct blocks B,C, consider the subspace U of K_B
obtained by projecting to B those elements of K that fix C
pointwise. It is invariant under the pair-block stabiliser
S5 of B and C, acting faithfully through the local linear
group. In particular its A5 subgroup acts faithfully on the
four-dimensional binary translation space. This action is
irreducible: a nonzero proper invariant subspace would give
representations of the simple A5 on both it and its quotient
of dimensions at most three. The orders of those general
linear groups are prime to five, so both representations
are trivial; the remaining image would be a 2-group, contrary
to faithfulness. Thus U=0 or U=K_B.

If U=K_B, the projection of K to K_B×K_C is the full product
because K projects onto K_C. It acts transitively on the
cross pairs. Since P=S7 is doubly transitive on blocks, all
ordered cross pairs would form one Γ-orbital, contradicting
the distinct selected edge and nonedge orbitals. Therefore
U=0 for every distinct pair of blocks. The action of K on any
one block is faithful, since fixing it pointwise forces it
to fix every other block pointwise. It follows that K≅2^4.

Conjugation on this abelian K induces a homomorphism
P=S7→GL(4,2), faithful on P_B≅S6. Its kernel must be trivial
by the normal subgroups of S7. But GL(4,2)≅A8 has no subgroup
of index four, by simplicity. This is a contradiction.

This completes the imprimitive exclusions for all orders 108–118.

## 6. Primitive witnesses

At orders 108,110,114 the pinned primitive groups are all natural
alternating/symmetric or projective line actions, hence doubly
transitive. At orders 111,115,116,118 only the natural actions
occur. At the prime orders 109,113 the additional prime-affine
groups cannot realise a twin transposition fixing five vertices.
A doubly transitive group cannot distinguish the two selected
pair types.

At order 112 there are eight non-natural entries, each with
nontrivial subdegrees 30 and 81. These are insufficient for
the two distinct orbitals of valencies at least 33 and 56.
This excludes all primitive groups of degree 112 without a
placement search.

At order 117 the first non-natural entry has subdegrees
12,16,16,24,48, so cannot realise the complementary valency.
The two remaining non-natural entries, PSL(4,3) and PSL(4,3).2,
have subdegrees 36 and 80. The edge orbital E must be the
degree-36 orbital. The verifier constructs the orbitals
directly from the pinned permutation generators and screens
all injective placements of G in the degree-36 graph.
The first selected edge is fixed to a representative ordered
edge (by orbital transitivity). All other choices are
enumerated, rejecting only failed adjacency or failed equality
of common-neighbour counts of isomorphic selected subsets.
The two searches have identical numbers of accepted partial
placements at each depth:

    depth:  0  1  2   3    4     5     6  7
    nodes:  1  1  1  60  720  3600  4320  0

No placement survives; no search cap is used. This finishes
the primitive case.

## 7. Conclusion and reproducibility

Combining the earlier exclusions through 107 with the exclusions
108–118 above proves the lower bound 119. The explicit witness
in the preceding note proves equality. Thus

    eppa(F~r??) = 119,
    119 ≤ eppa(7) ≤ 224.

The global upper bound still comes from the odd-order parity
valuation construction, not from the 119-point witness.

The finite checks above are supplied as a standalone Python
verifier:

    python scripts/verify-seven-lower119.py /path/to/gps1.g

It checks the SHA-256 of the pinned input at
https://github.com/gap-packages/primgrp/blob/4ce779157c2a89b2ef513caf1efb2afb905baf2b/data/gps1.g
before processing the catalogue. The arithmetic certificate,
affine kernel enumeration, collinearity and symplectic checks,
catalogue entries and the two degree-117 screens were separately
tested using exact integer implementations. The Python verifier
is provided for independent reproduction; the full Python
invocation with the pinned file was not executed in the editing
environment. The group-theoretic arguments use the standard
primitive group catalogue, the standard classical/Mathieu group
identifications, and the pointwise-block lemma of the six-vertex
paper, not a census of all transitive graphs of these orders.

No census, data branch, or publication workflow was changed.
