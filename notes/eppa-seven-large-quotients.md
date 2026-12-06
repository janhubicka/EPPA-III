# Large block quotients and the 50-point unitary exception

**Update (6 December 2026):** The [primitive exclusion below 128](eppa-seven-lower128.md), combined with the [block quotient exclusions through degree 63](eppa-seven-quotients-through63.md), gives 128 <= eppa(7) <= 224. In fact both F~a?? and FJY?? have EPPA number at least 128. The earlier intervals below are retained as historical proof stages.

Continuing the quotient analysis through degree 39 for the four
seven-vertex targets F~a??, FJY??, F~z_?, F~r??. Assume H is a minimum
EPPA witness of order less than 224, and use the previous transversal
and natural-quotient reductions. The bounds on eppa(7) remain
119 <= eppa(7) <= 224.

## 1. A small exact transporter search

For a primitive block action P, all seven selected blocks must form
a clique in a single nontrivial self-paired orbital L. Moreover P
must realize all partial isomorphisms on the selected blocks.

For each eligible orbital, fix an ordered representative pair (u,v).
A twin transposition of the target may be assumed to exchange u,v.
Compute one transporter t_(x,y) to every ordered pair in the orbital
by a generator orbit search. Schreier generators give the complete
pointwise stabilizer P_(u,v), whose order times the orbital size is
checked against the catalogue order.

Every permutation exchanging u,v has the form t_(v,u) h, where
h belongs to that stabilizer. Among its fixed points, restrict to the
common L-neighbors of u,v, and enumerate all five-cliques there.
This gives every possible remaining five-set of selected blocks.
Deduplicate by the pointwise pair stabilizer, and try every labeling
of the five anchors by the remaining target vertices.

A transporter for any partial map of size at least two is tested
exactly: normalize the first ordered domain and image pairs using
the stored transporters, then test all elements of P_(u,v) for the
remaining images. Singleton maps and two-point maps follow from
transitivity and orbital transitivity.

This avoids enumerating the entire group and avoids enumerating
every seven-clique of the orbital. In particular it works well for
the relatively dense orbitals on 50 and 56 points.

The explicit catalogue tests cover 26 entries, of degrees
40,45,50,52,55,56,57 and 63 (the first four entries at degree 63).
Every entry fails for all four targets, except the outer extension
of PSU(3,5) at degree 50.

The only nonempty anchor-set lists, after the first twin-transposition
condition and reduction by the pair stabilizer, are:

| Degree | Catalogue entry | Orbital valency | Anchor-set orbits |
|---|---:|---:|---:|
| 40 | 4 | 27 | 1 |
| 50 | 2 | 42 | 1 |
| 56 | 2 | 45 | 4 |
| 56 | 5 | 45 | 2 |

The subsequent exact partial-map checks exclude the first, third
and fourth lines. The second line admits all four targets and needs
a separate argument at the level of the fibres.

## 2. The exceptional 50-point action

Let P=PSU(3,5):2 in its degree-50 action, S=PSU(3,5) its simple
normal subgroup of index two, and m the block size. Since 50m<224,
we have 2<=m<=4.

The two nontrivial orbitals have valencies 7 and 42, in both P and
S. The valency-7 orbital has no eligible seven-set. For valency 42
there is just one possible seven-set X up to the P-action, after
requiring a twin transposition. With the zero-based generator labels
of the pinned catalogue it can be taken to be

    X = [0,8,43,44,45,46,47].

The exact permutation calculations establish:

1. The setwise stabilizer P_X has order 5040 and acts as the full
   symmetric group on X.
2. The pointwise stabilizer in P of any six points of X is trivial.
3. No transposition on X belongs to S: indeed the test for the
   degree-50 action of S finds no eligible seven-set in either
   orbital.
4. The point stabilizers P_B and S_B act faithfully on the seven
   neighbors of B in the valency-7 orbital, as S7 and A7,
   respectively. Both S_B and P_B are transitive on the 42
   other points of the valency-42 orbital.

All these assertions are checked in the same catalogue labeling,
including containment of S in P. For (4), enumerate the point
stabilizer using the transporters to pairs (B,v), v in its
seven-neighbor set, and the pointwise pair stabilizer. The resulting
5040 and 2520 induced permutations are distinct, and the latter
are even. For (1), the corresponding setwise action is checked
by all transporters to ordered pairs in X, followed by the pair
stabilizer. For (2), test each of the seven six-subsets with its
pointwise pair stabilizer.

### Faithfulness of the block kernel

Write Gamma=Aut(H), pi:Gamma->P for the quotient map, and
K=ker(pi). Denote by L the valency-42 orbital graph. Delete any
edges within blocks or between blocks not joined by L. Gamma
still acts by automorphisms, and the selected induced graph and
all its extensions are preserved. Minimality of the witness order
still holds.

For a block B, the image R_B in P_B of its pointwise fixer is
normal in P_B. The quotient P_B/R_B is a quotient of the local
action of Gamma_B on B, of order at most m!<=24.
The simple subgroup S_B=A7 of order 2520 must be contained in R_B.
In particular the pointwise fixer of B acts transitively on its
42 L-neighbor blocks.

Identify vertices of B having equal adjacency rows towards one
L-neighbor block. This relation does not depend on the neighbor,
by the preceding transitivity, and defines a Gamma-invariant
equivalence relation inside the blocks. Between adjacent blocks,
cross-class adjacency is well-defined by row and column equality.
Between other blocks there are no edges. The selected vertices lie
in different blocks, so quotienting by the equivalence preserves
the selected graph and all induced extensions. Minimality implies
that every cross adjacency matrix on L has distinct rows and columns.

If an element of K fixes a block B pointwise, it fixes all vertices
in every L-neighbor block, because their profiles towards B are
distinct. The orbital graph L is connected by primitivity of P.
Propagation along its edges shows that the element is the identity.
Thus restriction of K to each block is faithful.

### The block kernel is transitive

Let r be the number of K-orbits on a block. Their sizes are equal,
and the action of Gamma_B on the r orbits is transitive and factors
through P_B=S7. Since r<=m<=4, the subgroup A7 is killed in that
action. Consequently r is 1 or 2.

Suppose r=2. The induced action on the two K-orbits is the sign
action of P_B. Choose a twin transposition of the selected graph
and one of the five selected vertices that it fixes. Its extending
automorphism projects to a transposition on X, thus an element
of P_B outside S_B. That element swaps the two K-orbits, so cannot
fix the selected vertex. This is a contradiction.

Therefore K is transitive on every block.

### A centralizer and a restriction to seven blocks

Put C=C_Gamma(K). If an element fixes one block pointwise, it
centralizes K: its conjugation on K preserves the restriction to
that block, and this restriction is faithful. Hence pi(C) contains
S_B. As C is normal in Gamma and S is simple normal in P, we have
S <= pi(C). In particular C is transitive on the blocks.

The C-orbits on the host form an invariant partition, every part
meeting each block, so there are at most m<=4 such orbits. If there
were more than one, the transversal lemma would require at least
seven parts for these targets. Hence C is transitive on the host.
An element of K fixing one point commutes with the transitive group
C, so fixes every point. Thus K acts regularly on each block,
has order m, and is abelian (m<=4). In particular K<=C, and

    pi^(-1)(S) <= C.

We show that every partial isomorphism f on the selected graph can
be extended while preserving the union of the seven selected blocks
X. Take an actual extension g in Gamma. If f has at least six domain
vertices, pi(g) already preserves X: extend the specified block map
to a permutation of X, which has a realization in P_X by (1).
The two realizations agree on six points and therefore coincide
by (2).

If f has at most five domain vertices, complete its specified block
map to a permutation of X, choosing the completion in the same
coset of S in P as pi(g). This is possible because there are two
unused domain points whose transposition changes that coset by (3).
Choose a lift h of this permutation in Gamma. If the domain is
nonempty, adjust h by an element of the regular block kernel to
agree with f at one chosen domain point. The quotient of g^(-1)h
lies in S, so g^(-1)h centralizes K. It fixes the chosen point and
therefore fixes its entire block pointwise. It fixes every domain
block setwise; these blocks are all L-neighbors of the chosen block.
Their distinct adjacency profiles force it to fix them pointwise.
Thus h agrees with g at every domain vertex, and extends f.
The empty map is extended by the identity.

The induced graph on the union of the seven blocks X is therefore
a smaller EPPA witness, contradicting minimality. This eliminates
the entire degree-50 unitary exception, including the case of
nontrivial block kernels, without enumerating its lifts.

## 3. Other block degrees 40 through 63

The earlier natural alternating and symmetric quotient exclusions
apply throughout. Prime-degree affine actions cannot realize a
twin transposition fixing five points. The projective line groups
over prime fields cannot do so either.

* Degree 40. The four explicit actions fail the transporter test.
  The two projective actions lie in PGL(4,3) on PG(3,3). The
  ordered-pair stabilizer has 7776 permutations, constructed by
  normalized matrices with first columns e1,a e2 and arbitrary
  remaining columns whose last two coordinates are independent.
  The two initial anchor points are normalized to e1,e2. Enumerate
  the remaining points modulo successive pointwise stabilizers,
  requiring the last two to be exchanged by a fixer of the first
  five. The counts at depths 2--7 are 1,2,7,46,245,665 for
  every target. The numbers surviving every twin swap are 20,19,7,19
  respectively. None survives all partial maps.
* Degrees 41--44 and 46--48. Only the natural, prime-affine and
  projective-line actions occur.
* Degree 45. All five explicit actions fail. The two-set actions
  on ten letters reduce to a star: seven disjoint two-sets are
  impossible, and seven pairwise intersecting two-sets form a star.
  Restricting to blocks containing the star center yields a smaller
  EPPA witness as in the earlier notes.
* Degree 49. The affine actions have dimension two and are excluded
  by the affine relation-support obstruction. Product actions on a
  7 by 7 grid remain open here. A seven-clique at Hamming distance
  one lies in a row or column, so the remaining product cases require
  a seven-point matching, with all coordinates distinct, at distance
  two. A restriction to the row or column in the distance-one case
  works because two distinct selected points determine the unique
  coordinate line containing them. A singleton map extends by a
  swap, as before.
* Degree 50. Section 2 excludes the outer unitary action, while the
  simple unitary action fails the transporter test. The other
  nonnatural actions lie in PGammaL(2,49). A nonidentity permutation
  fixing at least five points fixes an F7-subline: normalize three
  fixed points to 0,1,infinity, after which it is a nonidentity
  field automorphism. Two such sublines sharing three points coincide.
  The two disjoint twin swaps fix five selected points each, with
  three in common, but each moves points fixed by the other.
  Contradiction.
* Degrees 51,53,54. Only the previously excluded natural, prime-
  affine and projective-line families.
* Degree 52. The explicit action fails the transporter test.
* Degree 55. All four explicit actions fail. The two-set actions
  on eleven letters reduce to a star as at degree 45.
* Degree 56. All five explicit actions fail, and the full S8 action
  on three-subsets of eight letters admits no eligible seven-set
  with a transposition in any of its three orbitals. This excludes
  its A8 subgroup too.
* Degree 57. The explicit action fails. The other two actions lie
  in PGL(3,7). An exact normalized projective-plane transporter
  test, using the ordered-pair stabilizer of size 1764, gives
  depth counts 1,2,10,130,220,360. None of the 360 configurations
  survives all twin swaps, for any target.
* Degrees 58,59,61,62. Only previously excluded natural, prime-
  affine and projective-line families.
* Degree 60. The diagonal-type actions remain open here; the
  projective line actions are excluded.
* Degree 63. The first four unitary entries fail the transporter
  test. The symplectic and full linear actions on the 63 nonzero
  binary vectors remain open here.

Together with the previous results through degree 39, this excludes
every primitive quotient of degree less than 63 except the residual
product action at 49 and diagonal-type actions at 60. This does not
exclude arbitrary block partitions of those degrees independently
of maximality, and the larger degrees 63--111 still require further
work. The remaining block sizes are at most four, with at most
three for degrees 56 and above and at most two for degrees 75 and
above.

## 4. Verification

The new checker is

    node scripts/seven-large-quotients.mjs /path/to/gps1.g

using the pinned PrimGrp revision
4ce779157c2a89b2ef513caf1efb2afb905baf2b and SHA-256 from the earlier
notes. It checks the catalogue signatures through degree 63,
explicit subdegrees and group orders, exact transporter tests,
the special 50-point frame and point-stabilizer actions, the
three-set action and the projective tests. All its computational
assertions were executed together in a JavaScript runtime against
the pinned catalogue content and passed, with only the Node
file-reading and SHA-256 wrapper omitted. No search cap was used.

The centralizer argument is a mathematical proof depending on the
previous transversal reduction, the standard simplicity of PSU(3,5)
and A7, and the finite permutation checks. It is not a Lean
formalization. The earlier global numerical bounds and their audit
requirements are unchanged. No census, data branch, or publication
workflow was modified.
