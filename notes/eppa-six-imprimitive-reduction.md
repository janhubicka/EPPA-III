# Imprimitive reductions for the four unresolved six-vertex EPPA classes

This is a targeted group-theoretic search, not a new census. The exact
values already settled are unchanged. The four outstanding representatives
are E^o? (upper bound 64), E}??, E{_?, EJY? (upper bound 56).
All have a twin transposition fixing the other four vertices, and neither
they nor their complements are disjoint unions of cliques.

## 1. Reduction to a primitive action on the maximal blocks

A minimum witness is vertex-transitive (restrict to the orbit of any
selected vertex). Each nontrivial block system separates all six selected
vertices: membership in the same block is constant on the selected edges
and on the selected nonedges, by EPPA. If precisely one pair type is
equivalent, the graph or its complement is a union of cliques; if all
selected vertices belong to one block, that block is a smaller witness.
Both are impossible. A maximal proper block system therefore consists
of b >= 6 blocks of size m >= 2, with primitive induced action P.

The ordered block pairs of selected edges form a single self-paired
orbital of P; the selected nonedges do likewise. If these orbitals
differ, the graph on blocks having precisely the first orbital as its
edges is a smaller EPPA witness. Hence all 15 selected unordered pairs
of blocks lie in one single self-paired orbital L. Since P is primitive,
the undirected orbital graph L is connected (otherwise its connected
components give a nontrivial proper block system).

## 2. All cases with m=2, N=40..63

For pairs in L the 2-by-2 cross adjacency matrices must be isomorphic
as bipartite graphs. Empty and complete cross graphs cannot accommodate
both pair types; the two-edge star cannot admit a block reversal because
the two sides' cross-degree sets differ (EPPA extends the swap of any
two selected vertices). The remaining cross graphs are a perfect
matching, a unique edge, or the complement of a unique edge. Take the
complement of the entire witness in the last case. Delete every edge
within blocks and across pairs outside L. The original group still
acts and all desired extensions are preserved. Consequently it is
enough to enumerate the following lift graphs:

* Matching type: label the two elements in each block by F_2. Each edge
  ij of L has a sign s_ij and cross adjacency precisely when the
  endpoint labels differ by s_ij. Independent relabelling (switching)
  in the blocks changes signs by a coboundary. Gauge the spanning-tree
  signs to zero; the remaining bits determine the switching class.
  A quotient generator preserves this class precisely when the
  difference of the pulled-back and original signings has zero sum
  on every fundamental cycle. These are homogeneous linear equations
  over F_2. Their entire solution space is enumerated.
* Unique-edge type: each directed incidence ij has a distinguished
  endpoint bit a_ij in block i, and the unique cross edge connects
  distinguished endpoints a_ij and a_ji. Gauge one reference
  incidence at each block i to zero. Under any quotient generator,
  the difference of the pulled-back and original bits must be
  constant among all incidences at i. These again give homogeneous
  F_2 equations, solved exhaustively. An irregular reduced graph
  cannot contain the original transitive group, so is discarded.

All 117 primitive group entries of degrees 20..31 in the pinned
GAP PrimGrp file are covered. Explicit generators are constructed
and subdegrees checked against library metadata where available.
For natural alternating/symmetric and natural projective actions
we use the already 2-transitive subgroup A_b or PSL, respectively;
the pair orbital is complete, and a larger group's invariant
signings are among the subgroup's invariant signings. Any orbital
without a six-clique is discarded by exact clique search.

The resulting 199 lifts give 53 distinct labelled graphs. For matching
lifts the global bit-flip and the lifts of quotient generators make
them transitive. For a unique-edge lift, regularity means the two
distinguished-endpoint classes at each block are both nonempty.
Lifts of the quotient point stabilizer can map any incidence to any
other at this block, hence act transitively on its two endpoints.
Thus the regular unique-edge lifts are also transitive; alternatively,
transitivity of the original witness suffices to justify fixing the
first selected vertex at zero in the exclusion screen.

The common-neighbour screen in the previous note found **zero
candidates for E^o?** in both orientations. For each other unresolved
graph there were exactly six profile-compatible placements, all at
order 56 (the known positive upper bound). Thus no minimum witness
smaller than its current upper bound can have maximal block size 2.

## 3. A prime-sized block kernel lemma

Let the maximal blocks have prime size p, quotient P, and let K
be the kernel of the action on blocks. On a fixed block B, the
image K_B is normal in the transitive induced block stabilizer.
Hence it is transitive or trivial. If it is trivial on one block
it is trivial on all, so K=1. Otherwise it is transitive on all.

In the transitive case any cross matrix on L is regular on both
sides, nonempty and proper. Its rows and columns are all distinct:
equivalence of identical rows is invariant under K on a prime-sized
set so all or none are equal; the all-equal case contradicts regular
nontrivial column degrees. Therefore a kernel element fixing one
block pointwise fixes each neighbouring block pointwise. Connectivity
of L implies K embeds faithfully as a transitive group of degree p
on every block.

Here we apply the lemma only for p=3,5,7 and a 2-transitive subgroup
Q <= P. In the cases below Q acts trivially on Out(K), so all lifts
of Q can be adjusted by kernel elements to centralize K. In particular,
we can give all fibers compatible labels for this same transitive
K-action, using a centralizing lift carrying a reference block to
each block. Every lift of Q centralizing K acts between fibers
by elements of the centralizer C of K in Sym(p).

For p=3,5,7 the transitive prime-degree groups are precisely the
affine C_p:C_d (d divides p-1), the natural alternating and symmetric
groups, and PSL(3,2) when p=7. This follows also from the pinned
PrimGrp entries of degrees 3,5,7. Their outer automorphism groups
are solvable; for the noncyclic affine groups this follows from
the cyclic complement and automorphisms of the characteristic C_p
(and the conjugacy of complements). For A_p,S_p (p=5,7) the usual
outer groups have orders 2,1, respectively; for PSL(3,2) the outer
group has order 2. Thus a nonabelian simple Q acts trivially.
For p=5 and Q=2^3:7 the outer groups have order dividing 4,
and Q has abelianization C7, so the action is trivial here too.

If K is not regular then C is trivial: the centralizer of a
transitive prime-degree action is semiregular, and if nontrivial
would be cyclic regular, forcing K itself regular. Therefore
centralizing lifts of Q have no action on labels. As Q is
2-transitive, every cross block matrix is the same symmetric
matrix F in those labels. In addition, any lift g of P conjugates
K by the same automorphism for every fiber; by triviality of C,
the permutation implementing that automorphism is unique. It is
therefore the same permutation on every fiber. Equality of labels
is preserved by all lifts. Applied to the six selected vertices,
this is constant on their edges and on their nonedges. As above,
neither graph is a cluster graph, and all labels equal would give
an empty or complete selected graph. Thus all six labels are
different. They give a witness on p labels (ignore the diagonal
of F), contradicting the minimum order, or impossibility when p<6.

It remains that K is cyclic regular. Label fibers by F_p so K
acts as simultaneous translations. Cross edges are differences in
a subset D_ij of F_p. Because Q is 2-transitive and its centralizing
lifts act by translations, all D_ij are translates of one nonempty
proper D. Reversal implies -D is a translate of D, and for odd p
we can center D so that -D=D. A proper nonempty subset of a
prime cyclic group has trivial translation stabilizer, hence the
translate s_ij is unique and s_ji=-s_ij. A centralizing lift of Q
changes s by a coboundary. Gauging s_0i=0, invariance of its
oriented triangle sums under Q gives homogeneous linear equations
over F_p. If the invariant solution space is zero, all D_ij
can be gauged to D. Every lift of P then acts on labels by
x -> alpha*x+t_i, with alpha global. The invariance equation
alpha D+(t_j-t_i)=D for all ordered pairs and uniqueness of
the translate imply t_j-t_i is constant, and reversing i,j
forces this constant to be 0. Thus again all labels are acted
on by the same permutation and projection gives a smaller witness.

If Q is 3-transitive, the oriented triangle sums are zero:
a permutation interchanging two points of a triple negates the
sum (p odd). The same applies whenever each triple admits an
odd permutation within its Q-set stabilizer.

## 4. Cases with p=3 and b=14,17,19,20

The respective primitive quotient lists contain the natural A_b,S_b,
the projective PSL(2,q) and overgroups (q=13,16,19), and for b=17,19
the prime affine groups. The affine prime-degree cases are impossible:
the selected twin transposition must induce a nontrivial quotient
permutation fixing four blocks, but a nonidentity affine map of
a prime field fixes at most one point. All remaining possibilities
are 2-transitive, and have a simple 2-transitive normal subgroup Q
of index 1,2 or 4. If K is transitive, the prime kernel lemma applies.
For Q=A_b the cyclic invariant space is zero by 3-transitivity.
For the three PSL groups the exact F_3 linear computation found
dimension zero (q=13,16,19).

If K=1, the group is the quotient P itself acting on 3b points.
The simple subgroup Q is transitive on all points (its number
of orbits divides both 3 and [P:Q], a power of 2). The point
stabilizer in Q must have an index-3 subgroup. It has none for
A_b, being A_{b-1}. For PSL(2,q) the point stabilizer is a Borel
subgroup, with normal Sylow-characteristic subgroup of order q
and cyclic quotient of order (q-1)/gcd(2,q-1). Its index-3
subgroup must contain the normal Sylow subgroup (characteristic
different from 3) and is unique. The corresponding action is
on nonzero vectors of F_q^2 modulo the subgroup of scalars of
index 3. Every graph invariant under P is invariant under Q;
therefore enumerate all unions of symmetric paired Q-orbitals
(up to complement). The actions for q=13,16,19 each give four
symmetric orbital classes. Including the cyclic matching controls,
the exact screen checked 24 labelled host graphs, both orientations,
for all four target graphs: zero profile hits.

Thus (m,b)=(3,14),(3,17),(3,19),(3,20) are all excluded.

## 5. Cases (m,b)=(7,7),(5,10),(5,11),(5,8),(5,12)

* b=7, p=7: the selected twin transposition fixes four other selected
  blocks and the one remaining block. Thus P contains a transposition;
  a primitive group containing one is S7. The point stabilizer S6
  has no index-7 subgroup (order not divisible by 7), so K is
  transitive. Apply the prime kernel lemma with Q=A7, 3-transitive.
* b=10,p=5: the A5,S5 actions on two-subsets of five points
  have no six-clique in either pair orbital (intersecting families
  at most four; disjoint at most two). The remaining quotient
  cases contain the natural PSL(2,9) or A10 as simple normal
  subgroup Q, 2-transitive. K=1 impossible: for the projective
  cases the point-stabilizer orders divide 144, not divisible by 5;
  for A10,S10 there is no index-5 subgroup of A9,S9. The prime
  lemma applies. The cyclic space is zero: A10 is 3-transitive;
  in PSL(2,9) each projective triple admits a transposition
  (since -1 is a square, a projective transposition can be in PSL).
* b=11,p=5: prime affine actions are impossible by the twin
  transposition argument. Remaining actions are A11,S11,M11,
  PSL(2,11) in its exceptional 11-point action. All are 2-transitive,
  with Q simple normal. In the transitive-kernel case the prime
  lemma applies and the cyclic invariant dimensions are zero:
  A11,M11 are at least 3-transitive, PSL(2,11) is checked from its
  explicit generators by exact F_5 elimination.
  In the trivial-kernel case Q is transitive on all 55 points
  (index at most 2). The point stabilizer in A11 has no index-5
  subgroup, nor does the M11 point stabilizer M10=A6.2
  (a degree-five action must kill its normal simple A6 and
  cannot be transitive). The exceptional PSL(2,11) point
  stabilizer is A5, with a unique conjugacy class of index-5
  subgroups A4. Indeed any index-5 action of A5 embeds it in
  S5, and all automorphisms of A5 are induced by S5.
  We construct the A4 subgroup from the explicit degree-11
  permutations and the 55 cosets, checking order, five conjugates
  and transitivity. Its six symmetric orbitals yield 31 union
  graphs up to complement. Including cyclic controls, 37 candidates;
  both orientations screened, zero hits for all four targets.
* b=8,p=5: the primitive list consists of affine groups all
  containing Q=2^3:7 (2-transitive), projective groups with
  Q=PSL(2,7), and A8,S8. All point-stabilizer orders in the
  nonalternating cases are prime to 5, and A7,S7 have no index-5
  subgroup, so K is transitive. Apply the prime lemma as above.
  The two potentially nontrivial invariant spaces for Q=2^3:7
  and PSL(2,7) both have dimension zero by exact computation.
* b=12,p=5: the list is M11,M12,PSL(2,11),PGL(2,11),A12,S12.
  M11,M12 are at least 3-transitive in the listed action.
  Their point stabilizers PSL(2,11),M11 respectively have
  no index-5 subgroup (simple groups too large for S5).
  A11,S11 likewise. For PSL(2,11) in the natural projective
  action, index-5 stabilizer subgroup is unique in the Borel;
  its 60-point coset action is on nonzero vectors mod the
  scalar subgroup of order 2. In the transitive-kernel case
  the prime lemma applies, and the cyclic invariant dimension
  for PSL(2,11) is zero by exact computation. The coset action
  has seven symmetric orbitals. With the cyclic controls for
  b=8 and b=12, 75 labelled candidates, both orientations,
  zero hits for all four targets.

These settle the listed prime block shapes, in particular excluding
minimum witness orders 49,50,55 in their entirety below 64,
in conjunction with the primitive and two-element maximal block
exclusions. This is a conditional classification of maximum block
systems in minimum witnesses, not a claim that no nonminimal
witness of these orders exists.

## 6. Remaining shapes

For the primitive case the prior 445-graph check had no profile
hit for E^o?, E}??, E{_? below their upper bounds. EJY? had two
profile candidates at order 55. The new exact pair-orbit screen
computes ordered pair orbitals by certified colored isomorphism
backtracking, then enumerates all placements rooted at zero and
requires all edges and all nonedges respectively to occupy one
self-paired orbital. Neither of the two graphs permits any
pair/profile-compatible placement, so this last primitive
possibility is excluded as well.

| minimum order below 64 | possible (maximal block size, number of blocks) |
|---:|---|
| 40 | (4,10) |
| 42 | (6,7), (7,6) |
| 44 | (4,11) |
| 48 | (3,16), (4,12), (6,8), (8,6) |
| 52 | (4,13) |
| 54 | (3,18), (6,9), (9,6) |
| 56 | (4,14), (7,8), (8,7) |
| 60 | (4,15), (6,10), (10,6) |
| 63 | (3,21), (7,9), (9,7) |

The values 40,42,44,48,52,54 are the only possibilities strictly
below 56 for the other three outstanding complement classes.

## Reproduction

Use the same exact pinned PrimGrp file as the previous note.

    python scripts/test-six-block-lifts.py
    python scripts/six-block2-lifts.py gps1.g /tmp/block2.txt
    python scripts/six-block3-lifts.py /tmp/block3.txt
    python scripts/six-block5-lifts.py gps1.g /tmp/block5-55.txt /tmp/block5-40-60.txt
    c++ -O3 -std=c++17 scripts/screen-six-orbital-graphs.cpp -o /tmp/screen
    /tmp/screen /tmp/block2.txt 'E^o?' 53
    /tmp/screen /tmp/block3.txt 'E^o?' 24
    /tmp/screen /tmp/block5-55.txt 'E^o?' 37
    /tmp/screen /tmp/block5-40-60.txt 'E^o?' 75

Repeat with E}??, E{_?, EJY? to reproduce the other checks. The
two degree-55 candidates are checked by compiling
`scripts/screen-six-pair-orbits.cpp` and giving the orbital graph
file produced by `primitive-orbitals-six.py`.

Linear algebra was regression-tested on 300 random small systems
against brute-force enumeration over F_2,F_3,F_5. All associative
and distributive identities for the constructed finite fields
F_4,F_8,F_16,F_25,F_27 were exhaustively tested. No census,
publication, or data-branch changes were made.

References for the small group facts: the pinned GAP PrimGrp
catalogue, the ATLAS of Finite Groups (M11 and M12 point stabilizers),
and standard automorphism descriptions of alternating groups,
PSL(3,2), and the affine Frobenius groups.
