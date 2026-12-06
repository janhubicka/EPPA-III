# Small block quotients and natural block actions

For each of the four seven-vertex targets F~a??, FJY??, F~z_?,
F~r??, a minimum EPPA witness of order less than 224 has:

* no maximal proper block system with a natural alternating or
  symmetric quotient (of any degree);
* no nontrivial invariant partition with at most 20 blocks.

These are structural exclusions. They do not prove that eppa(7)=224
or improve the current global interval 119 <= eppa(7) <= 224.

The proof uses the transversal and pointwise-block-stabiliser lemmas
of the six-vertex paper, the affine support obstruction, and the
previous [seven-block and transitive-fibre kernel exclusions]
(eppa-seven-no-seven-blocks.md). Here the remaining case of a
nontransitive fibre kernel in a natural quotient is resolved.

## 1. Faithful refinements

Let H be a minimum EPPA witness for a target, with an invariant
partition into b blocks of size m, bm<224. Write Gamma=Aut(H),
P for the quotient action, and K for its kernel. The seven selected
points lie in distinct blocks (neither the target nor its complement
is a union of cliques). All selected block pairs lie in a single
self-paired quotient orbital, and all selected partial isomorphisms
are realised on their blocks.

Suppose P is the natural S_b or A_b. The previous note handles the
case where K is transitive on each block. It also handles b=7 and
b>=16 (in the latter case b>=m+2, and the simple point stabiliser
subgroup A_(b-1) has order exceeding m!). We therefore consider
8<=b<=15, with K nontransitive on each block.

The K-orbits form a faithful refinement of the partition. Let
r>1 be the number of these orbits in each block. They have equal
sizes, by transitivity of Gamma, so r divides m. The resulting
transitive action on br points is an action of P=Gamma/K, on cosets
of a subgroup L of the point stabiliser P_0. Its degree over one
original block is r=[P_0:L], and r<=floor(223/b). If r=m, then
K=1 and this is the original witness action. Otherwise it is a
proper quotient of the witness. By the transversal lemma:

* in the original faithful action, selected edges and nonedges
  must occupy distinct self-paired orbitals;
* in a proper quotient, all selected ordered pairs must occupy
  the same self-paired orbital (otherwise an orbital graph
  on the quotient would itself be a smaller EPPA witness).

The parity of a twin transposition excludes P=A8, because all but
one of its points are selected. Thus for b=8 only S8 is relevant.

## 2. Classification of the small-index subgroups

Put d=b-1, and Q=P_0=A_d or S_d. We need the subgroups L of Q
of index 1<r<=floor(223/(d+1)).

If L is intransitive in its natural action on d letters and fixes
a letter, the index is d times its index in the point stabiliser.
The latter index is at most three for all degrees considered.
In the alternating case only index one is possible. In the symmetric
case index one or two is possible, with the index-two subgroup the
alternating group. This follows from the simplicity and normal
subgroup structure of the alternating and symmetric groups on at
least six letters.

If L is intransitive and fixes no letter, it stabilises a set of
size k with 2<=k<=d/2. Its index is at least binomial(d,k).
The only possibility in the indicated ranges is d=7,k=2,Q=S7,
index 21. The subgroup must be the full set stabiliser S2 x S5,
since there is no room for an additional index factor.

If L is transitive but imprimitive, for some proper block size
s dividing d its index is at least

    d! / ((s!)^(d/s) (d/s)!).

This holds in A_d too, since the full wreath product contains odd
permutations. For d=7,...,14 every such index exceeds the allowed
range; the arithmetic is checked by the verifier.

Finally consider a transitive primitive L. Filter the pinned
PrimGrp entries in degrees 7,...,14 by the order threshold
|Q|/floor(223/(d+1)). The only explicit nonnatural entry passing
is the degree-eight group ASL(3,2)=AGL(3,2) of order 1344 (the
threshold for d=7 is |S7|/27, since A8 is excluded). Its index
in A8 is 15; in S8 it has index 30 and is too large.

The symbolic nonnatural entries are prime-affine groups, projective
line actions, PSL(3,3) on thirteen points, and the alternating
and symmetric actions on two-subsets of five letters at degree ten.
All are below their respective order thresholds: use the usual
orders of these groups, with the field-automorphism factor at
most three for the listed semilinear actions. At degree seven
PSL(3,2) has order 168<5040/27, as the explicit check confirms.

Consequently the only candidate proper subgroups (up to conjugacy
in the symmetric group on d letters) and corresponding P-actions
are:

| L | Refined action |
|---|---|
| A_d in S_d | two parity labels per first coordinate |
| Q's natural point stabiliser | ordered distinct pairs of b letters |
| A_(d-1) in S_d | ordered distinct pairs with a parity label |
| S2 x S5 in S7 | a point and a two-set disjoint from it, on 8 letters |
| AGL(3,2) in A8 | a point and a parity class of affine geometries on the other 8 letters, on 9 letters |

The first and third rows are impossible: L is contained in A_b,
so its coset action has an invariant partition into two parity
classes. Pulling that partition back to the original witness
violates transversality. This rules out the cases even when
the refinement is proper rather than the witness itself.

## 3. Ordered pairs and marked two-sets

In the ordered-pair action on points (i,j), i!=j, the first and
second coordinate partitions pull back to invariant partitions
of the original witness. Transversality ensures that the seven
selected points have all first coordinates distinct and all
second coordinates distinct.

For pairs of such points there are only two self-paired orbitals:
reversal, and disjointness of the two ordered pairs. The cases
with exactly one cross equality are paired directed orbitals,
not self-paired. This follows immediately by inspecting the
equality pattern on the four coordinates; the orbitals are
the same in A_b and S_b here, since an odd permutation on
unused letters can change the parity of a transporter.

In a faithful witness, neither selected pair type can be
the reversal orbital, which is a matching (the target or its
complement would be a union of cliques). Hence the two pair
types cannot occupy distinct orbitals.

In a proper quotient all selected pairs must be in one orbital.
Reversal is impossible for seven points, so they must be
pairwise disjoint ordered pairs. This uses at least fourteen
letters, so b>=14. But the refined action already has size
b(b-1), and a proper refinement quotient would require original
order at least 2b(b-1)>=364>223. Thus it too is impossible.

For the marked two-set action on eight letters, r=21 forces
m=r, since a proper quotient would have size at least 336.
The partition by the two-set coordinate must separate the
selected points. It is an invariant partition into 28 parts,
so all selected two-sets lie in a single pair orbital under
the induced action on two-sets. They must be either pairwise
disjoint or pairwise intersecting. Seven pairwise disjoint
two-sets are impossible. Seven distinct pairwise intersecting
two-sets form a star: if two meet at c, any set not containing
c must be the pair of their other elements, in which case
there are at most three pairwise intersecting sets.

Restrict the original graph to points whose two-set contains
the star centre c. This is a proper induced subgraph containing
all selected vertices. Every extension of a partial map on
at least two selected points preserves c, since c is the
unique intersection of their two-set coordinates. For a
singleton map, first extend it to the partial swap of the
source and target (or use the identity). Thus the restricted
graph remains an EPPA witness, contradicting minimality.

## 4. The exceptional 135-point action

It remains b=9, P=A9, r=15, m=r. This is a faithful action;
a larger multiple of r would exceed the allowed order.

Realise the subgroup AGL(3,2) on eight letters by identifying
them with F2^3. The affine hyperplanes give fourteen four-sets
on these letters. Their setwise stabiliser is exactly
AGL(3,2): a bijection preserving the affine planes preserves
the four-point affine dependencies, and after translation
to fix zero is linear. All these affine transformations
are even permutations. The group has order 8*168=1344.
There is one such conjugacy class in S8 by the pinned
primitive catalogue; if it splits under A8, the two classes
are conjugate by an odd permutation of the nine letters.

Start from the point 0 and the fourteen planes on the other
eight points, and generate its orbit under A9 using the
3-cycles (0,1,k), k=2,...,8. There are exactly 135 points,
15 over each first coordinate. Construct the orbitals by
applying the same generators to ordered pairs. The subdegrees
are 1,14,56,64, all self-paired. The 14-subdegree lies within
a first-coordinate block; the 56- and 64-subdegrees are
the two cross-block orbitals.

A faithful witness must use one cross orbital for selected
edges and the other for nonedges. For each of the four targets
and both orientations, enumerate injective placements,
requiring the appropriate pair orbital and equality of
common-neighbour counts of isomorphic selected subsets
in each orbital graph. The first point and first ordered pair
may be fixed to representatives by orbital transitivity.
Every rejection uses a necessary condition, and there is no
search cap.

| Graph | Edge valency 56: deepest accepted placements | Edge valency 64: deepest accepted placements |
|---|---|---|
| F~a?? | depth 4: 66 | depth 5: 84 |
| FJY?? | depth 5: 192 | depth 5: 252 |
| F~z_? | depth 4: 66 | depth 5: 336 |
| F~r?? | depth 5: 144 | depth 5: 168 |

No placement of even six selected vertices survives any
of the eight tests. This completes the natural quotient
exclusion, including nontransitive fibre kernels.

## 5. All primitive block quotients through degree 20

Now suppose the chosen partition is maximal proper, so P
is primitive. Natural alternating/symmetric actions are
already excluded. The other actions in the pinned catalogue
at degrees 7 through 20 can be treated with a few invariants.
The targets all admit two disjoint twin transpositions, each
fixing the other five selected points. Their admissible
affine-relation supports intersect in a common index
(see the affine obstruction note), so any affine
representation has dimension at least five.

* b=7: the preceding seven-block theorem applies.
* b=8,9: the affine actions have dimension at most three.
  The other actions are projective line groups over F7 or
  semilinear projective line groups over F8. Nonidentity
  permutations of the latter fix at most three points:
  normalise three fixed points to 0,1,infinity and use the
  fixed field of a nonidentity field automorphism.
* b=10: the two-set actions on five letters have no
  seven-clique in either nontrivial orbital. The five
  other nonnatural entries (orders 360,720,720,720,1440)
  have at most 2,2,4,2,4 fixed points respectively for a
  nonidentity permutation, by exhaustive generator closure.
* b=11: prime-affine groups fix at most one point. The two
  explicit groups of orders 660 and 7920 have at most
  three fixed points, by the same exhaustive check.
* b=12: projective line groups over F11 fix at most two
  points. The degree-12 actions of M11 and M12 have at
  most four fixed points, verified by enumeration of all
  7920 and 95040 group elements.
* b=13: prime-affine groups are excluded; the projective
  plane action PSL(3,3) is excluded as below.
* b=14: projective line groups over F13 fix at most two
  points.
* b=15: the two-set actions on six letters have no
  seven-clique in either orbital. The remaining nonnatural
  actions of A7 and PSL(4,2) are their linear actions on
  the fifteen nonzero points of F2^4 (using A7<A8=GL(4,2)
  and uniqueness of the listed actions). The affine
  dimension obstruction excludes them.
* b=16: all twenty nonnatural entries are affine on F2^4,
  excluded by the dimension obstruction.
* b=17: prime-affine groups and semilinear projective
  line groups over F16. The latter are excluded as below.
* b=18,20: projective line groups over F17 and F19.
* b=19: prime-affine groups.

Here are the two additional elementary geometric checks.

### Degree thirteen

In PG(2,3) the fixed points of a nonidentity projective
linear map are projectivised eigenspaces over F3. If at least
five points are fixed, four of them must be collinear:
a two-dimensional eigenspace gives a four-point line,
and three distinct one-dimensional eigenspaces give at
most three points. A twin swap therefore requires a
collinear four-set among its five fixed selected points.

Collinearity of a selected triple depends only on the
induced graph, i.e. its number of edges. Test all sixteen
assignments of collinearity to the four triple types.
Merge triples sharing two points, require all triples
on a resulting line to be collinear, and discard lines
of size greater than four. The surviving masks (bit k
indicates collinearity of k-edge triples) are:

| Graph | Surviving masks |
|---|---|
| F~a?? | 0,8 |
| FJY?? | 0,12 |
| F~z_? | 0,1 |
| F~r?? | 0 |

For each surviving mask there is a twin transposition whose
five fixed selected points contain no collinear four-set
under that assignment. The verifier checks all of these
conditions using only the seven-point graph. No embedding
into a projective plane is needed.

### Degree seventeen

A nonidentity semilinear projective permutation of the
line over F16 with at least five fixed points has exactly
five, forming an F4-subline. Indeed normalise three fixed
points to 0,1,infinity; the permutation becomes a nontrivial
field automorphism, whose fixed field must have order four
to admit five fixed points. Two F4-sublines sharing three
distinct points coincide: normalise the common triple, using
the triple transitivity of PGL(2,4) on each subline.

The two disjoint twin swaps have five selected fixed points
each, sharing three points. Their fixed sublines would
coincide, but the first swap moves the two selected points
which the other fixes. Contradiction.

Thus no maximal proper block partition can have between
seven and twenty blocks. Any nontrivial invariant partition
with at most twenty blocks can be coarsened to a maximal
proper one, which still has at least seven blocks by the
transversal lemma. Such a partition is therefore impossible.

## 6. Reproduction and limits

The new checker is

    node scripts/seven-natural-quotients.mjs /path/to/gps1.g

with the same pinned PrimGrp revision and SHA-256 as earlier
notes. It checks the complete relevant catalogue entry
signatures, explicit primitive subgroup order candidates,
wreath-product indices, fixed point counts for nine groups,
the degree-thirteen collinearity restrictions, and all eight
exact placement tests for the 135-point action.

The constituent calculations for the subgroup candidates,
fixed point bounds, projective masks, and 135-point action
were executed directly using exact permutation and integer
operations. The consolidated script has been written for
independent reproduction but has not been run as a single
local command. The proofs also use the previous structural
lemmas, which remain separate audit obligations.

The surviving imprimitive minimum witnesses below 224 now
need a primitive **nonnatural** quotient of degree at least
21 (with at most 10 points in each block). This is a much
smaller remaining regime; the affine obstruction narrows
its affine part further. No claim is made that this remaining
regime is empty, or that all primitive hosts are excluded.

No census, data branch, or publication was modified.
