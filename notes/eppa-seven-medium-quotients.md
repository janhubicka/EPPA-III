# Primitive block quotients of degrees 21 through 35

**Update:** The degree-28 exception has now been eliminated, and the exclusion extended through degree 39. See [the symplectic frame argument](eppa-seven-symplectic28.md). The earlier partial result is retained below.

This continues the [natural and small quotient exclusions](eppa-seven-natural-quotients.md)
for F~a??, FJY??, F~z_?, and F~r??. Throughout, H is a minimum
EPPA witness of order less than 224 and the chosen partition is
maximal proper, with b blocks of size m>=2. Write P for the
primitive block action and K for its kernel.

**Result.** Subject to the previously established transversal and
pointwise-block-stabiliser reductions, the only primitive block
action of degree 21 through 35 not excluded here is Sp(6,2) on
28 points. In this case 2<=m<=7, the block kernel is faithful
on each block, and it has at most two orbits on each block.

The global numerical interval is unchanged: 119 <= eppa(7) <= 224.

## 1. Two reusable observations

### Linear relation supports

The affine dependence-support lemma applies without modification
to linear relations when the extensions act linearly. Namely,
if distinct vectors v_i satisfy a nonzero relation with support U
and a partial isomorphism replaces one point of U while fixing
the others, subtract the transported relation from the original
one. The difference is a nonzero scalar times the difference of
the replaced vectors, a contradiction.

Thus every nonzero linear relation has an admissible support
(no isomorphic copy of that support allows such a replacement).
For the four targets the exact support lists are:

| Graph | Admissible support masks | Intersection |
|---|---|---|
| F~a?? | 15,63,79,126,127 | 14 |
| FJY?? | 30,63,121,127 | 24 |
| F~z_? | 63,120,127 | 56 |
| F~r?? | 15,63,79,124,127 | 12 |

These lists are independently reconstructed by the new checker.
Since all admissible supports contain a common index, evaluation
at that coefficient embeds the linear relation space into the
field. Its dimension is at most one. A linear representation of
the selected seven points therefore spans dimension at least
six, over any field. For affine representations the corresponding
lower bound on affine dimension is five.

### Simple quotients of small permutation groups

If a subgroup L of S_m has a nonabelian simple quotient Q,
then some primitive permutation group of degree at most m
also has quotient Q.

To see this, induct on m. If L is intransitive, let N_i be
the kernels of its restrictions to the orbits. Each N_i maps
either trivially or onto Q. If all map onto Q then their
intersection maps onto Q, since the commutator of two normal
subgroups lies in their intersection and Q is perfect. Iterate
over the orbits. But the intersection is trivial. Thus some
N_i is killed, and the surjection descends to an action on a
smaller orbit. If L is transitive but imprimitive, the kernel
of a proper block action either maps trivially, in which case
pass to the action on the blocks, or maps onto Q. In the
latter case apply the intransitive argument to that kernel,
whose orbits are contained in individual blocks. This decreases
the degree in both cases.

In particular PSL(3,4), of order 20160, is not a quotient of a
subgroup of S_m for m<=10. The pinned catalogue has no explicit
primitive entry in degrees 2--10 with order divisible by 20160.
Its symbolic entries other than the natural alternating and
symmetric groups have smaller order. The latter cannot have
quotient PSL(3,4): the only relevant simple alternating group
of order 20160 is A8, which is not PSL(3,4). For example A8
has an element of order 15, whereas PSL(3,4) does not. Indeed
a lift to SL(3,4) of such an element would be semisimple, of
order dividing 45. An irreducible cubic factor has eigenvalues
in F64 (order dividing 63), and a fully split characteristic
polynomial has eigenvalues in F4 (order dividing 3). Neither
case allows a factor 5. In the remaining quadratic-plus-linear
case the eigenvalue lambda in F16 has order dividing 15;
the third eigenvalue is lambda^(-5), by determinant one.
The fifth power is then scalar (lambda^5), so the projective
order divides five.

This simple-quotient observation is useful when an order
comparison with m! alone is insufficient.

## 2. Projective planes of orders four and five

The full projective semilinear group of PG(2,4), and the full
projective linear group of PG(2,5), cannot realise all selected
partial isomorphisms of any of the four targets. This excludes
the catalogue entries PSL(3,4), PGL(3,4) and their semilinear
extensions at degree 21, as well as PSL(3,5) at degree 31.

Here is the complete finite test. Represent points by nonzero
three-dimensional vectors normalised to have first nonzero
coordinate 1. Generate the stabiliser of the two coordinate
points e1,e2 by matrices with columns

    e1, a e2, (c,d,b),

where a,b are nonzero and c,d arbitrary, followed by either
field automorphism when the field is F4. This describes every
element of the ordered-pair stabiliser, uniquely. Its orders
are 288 and 400 respectively. Construct one transporter
from (e1,e2) to each ordered distinct pair by completing their
two representative vectors to a basis. Consequently the
transporter between any two ordered pairs is obtained using
the computed pair stabiliser and these two transporters.
Testing the remaining images then decides any partial map
of size at least two exactly.

Fix one twin transposition in the target. Order the selected
points by placing its five fixed points first, and use
transitivity on ordered distinct pairs to fix the first two
to e1,e2. Enumerate the remaining points modulo the successive
pointwise stabilisers. After choosing the five anchors, the
last two must be swapped by an element of their pointwise
stabiliser. Reject all choices violating this condition.
Then test the other twin transpositions, and finally every
partial isomorphism on at least three selected points.
Singleton and two-point maps are already realised by
double transitivity.

The complete search gives:

| Plane | Accepted partial configurations at depths 2,3,4,5,6,7 |
|---|---|
| PG(2,4) | 1,2,6,32,131,110 |
| PG(2,5) | 1,2,8,72,96,126 |

These counts are per target and already incorporate the fixed
twin-swap requirement at the last two depths.

| Graph | Survive all twin swaps in PG(2,4) | Survive all twin swaps in PG(2,5) | Survive all partial maps |
|---|---:|---:|---:|
| F~a?? | 2 | 0 | 0 |
| FJY?? | 4 | 0 | 0 |
| F~z_? | 0 | 0 | 0 |
| F~r?? | 4 | 0 | 0 |

No search is capped. Note that this tests the permutation
action itself, not just common-neighbour counts of a graph.

## 3. Other block actions, degrees 21--34

Natural alternating and symmetric actions were excluded in
the preceding note. Prime-affine groups are excluded by a
twin swap fixing five selected points. The remaining cases
are as follows.

* Degree 21. The explicit PGL(2,7) action has self-paired
  subdegrees 4,8,8, and no seven-clique in any of these
  orbitals, by exact clique enumeration. The two-set actions
  on seven letters have no seven pairwise intersecting or
  seven pairwise disjoint two-sets. The projective-plane
  cases are excluded in Section 2.

* Degree 22. The Mathieu action M22 and its outer extension
  have a simple normal subgroup PSL(3,4) in the point
  stabiliser, doubly transitive on the other 21 blocks.
  Since m<=10, the image of the pointwise block stabiliser
  must contain this simple subgroup: otherwise its quotient
  embeds PSL(3,4), giving a subgroup of S_m surjecting
  onto PSL(3,4) by taking a preimage. This is impossible by
  Section 1. The pointwise-block lemma therefore applies.

* Degree 23. The M23 point stabiliser M22 is simple and
  doubly transitive on the other blocks. Its order is
  divisible by 11, whereas m<=9. The pointwise-block lemma
  applies by the same normal-subgroup argument.

* Degree 24. The M24 point stabiliser M23 is simple and
  doubly transitive on the other blocks. Its order is
  divisible by 23, whereas m<=9. The projective-line
  actions over F23 cannot realise a nonidentity map fixing
  five points.

* Degree 25. The affine actions have dimension two. The
  remaining product actions are contained in the coordinate
  and coordinate-permuting action on a 5 by 5 grid. Any
  seven points in one nontrivial pair orbital of the
  smaller action would have constant Hamming distance in
  the grid. A clique at distance one lies in a row or
  column, of size at most five; a clique at distance two
  has distinct first and second coordinates, also at most
  five.

* Degree 26. The nonnatural actions lie in PGammaL(2,25).
  A nonidentity permutation fixing at least five points
  must fix an F5-subline of six points: normalise three
  fixed points to 0,1,infinity to obtain a nonidentity
  field automorphism. Two F5-sublines sharing three points
  coincide, because PGL(2,5) acts triply transitively on the
  subline. Two disjoint selected twin swaps fix five selected
  points each, sharing three points, but each moves points
  fixed by the other. Their fixed sublines cannot coincide.
  Contradiction.

* Degree 27. The affine actions have dimension three.
  Both explicit PSp(4,3) actions (orders 25920 and 51840)
  have no seven-clique in either nontrivial orbital, of
  subdegrees 10 and 16. This is checked directly by
  generating the ordered-pair orbitals and counting rooted
  seven-cliques.

* Degree 28. The two-set actions on eight letters reduce
  to a star, as described below. The four explicit actions
  other than Sp(6,2), of orders 504,1512,6048,12096, have
  at most four fixed points for every nonidentity element.
  This is checked by exact group closure. The projective
  line actions over F27 fix at most four points for any
  nonidentity semilinear permutation. The action of
  Sp(6,2) on 28 points remains.

* Degree 29. Only the prime-affine alternatives.

* Degree 30. The projective-line actions over F29.

* Degree 31. The prime-affine alternatives and PSL(3,5)
  were excluded above. PSL(5,2) acts on the 31 nonzero
  vectors of F2^5. This contradicts the linear dimension
  bound of six from Section 1.

* Degree 32. The affine actions were treated in the
  affine-obstruction note: the one-dimensional
  affine-semilinear groups cannot realise a twin swap
  fixing five points, and the point stabiliser of ASL(5,2)
  satisfies the pointwise-block lemma for m<=6.
  The projective line actions over F31 have at most two
  fixed points for nonidentity elements.

* Degree 33. Projective semilinear line actions over F32,
  where the only proper subfield has size two, have at
  most three fixed points for nonidentity elements.

* Degree 34. Only natural actions.

For the two-set action on eight letters (including its
PGL(2,7) subgroup), all selected pairs in one quotient
orbital must have constant intersection size. Seven
pairwise disjoint two-sets are impossible. Seven distinct
pairwise intersecting two-sets form a star: if two meet at
c, a set not containing c must be the pair of their other
elements, and then there are at most three such sets.
Restrict the original witness to the union of blocks whose
two-set contains c. This is a proper subgraph. Every
extension of a map on at least two selected points
preserves the star centre c, since the two selected
coordinates determine it. A singleton map extends by
first taking the partial swap of the source and target
(or the identity). This restriction is a smaller EPPA
witness, a contradiction.

## 4. Degree 35

There are two nonnatural families: A8 and S8 in the
35-point action on unordered 4+4 partitions, and A7 and
S7 on three-subsets of seven letters.

For the first family use the explicit generators of the
S8 overgroup, and for the second use the natural adjacent
transpositions on the underlying seven letters. Generate
all ordered-pair orbitals and enumerate all seven-cliques
containing a fixed point in each self-paired nontrivial
orbital. This is complete up to transitivity. For each
clique calculate its setwise stabiliser by exact permutation
enumeration. A full twin swap of a target is a transposition
on the selected seven points, so some element of this
stabiliser must act as a single transposition there.

| Action | Orbital subdegree | Rooted seven-cliques | Setwise stabiliser order | Cliques admitting transposition |
|---|---:|---:|---:|---:|
| S7 on triples | 4 | 0 | -- | 0 |
| S7 on triples | 12 | 0 | -- | 0 |
| S7 on triples | 18 | 6 | 168 | 0 |
| S8 on partitions | 16 | 0 | -- | 0 |
| S8 on partitions | 18 | 6 | 1344 | 0 |

Both families are excluded. The tests do not require any
choice of colouring or assignment of the selected graph to
the clique: the absence of a transposition is sufficient.

## 5. The residual symplectic quotient on 28 blocks

Suppose P=Sp(6,2) in its degree-28 action on minus-type
quadratic forms. Its point stabiliser has a simple normal
subgroup of index two isomorphic to PSp(4,3), of order
25920. This subgroup acts transitively on the other 27
blocks: the full stabiliser is transitive there, and a
normal subgroup of index two can have only one or two
equal-sized orbits, with two impossible on an odd-sized set.

As m<=7, the order 25920 exceeds m!, so the image of the
pointwise block stabiliser contains this subgroup. Hence
the pointwise fixer of any block is transitive on the
other blocks. We do not assume it is doubly transitive.

For a fixed block B, identify two vertices of B if their
adjacency rows towards another block C agree. This
equivalence does not depend on C, by transitivity of the
pointwise fixer of B on other blocks. The corresponding
equivalences in all blocks are invariant under the whole
automorphism group. After deleting all internal-block
edges, quotient by these equivalences. Cross-class
adjacency is well-defined (row and column equality),
and the selected vertices lie in distinct original blocks,
so all original extensions descend. Minimality implies
that no identification was nontrivial. Thus every cross
matrix has distinct rows and columns.

If an element of K fixes a block B pointwise, it fixes
every other block pointwise, by the distinct profiles of
its vertices towards B. Hence the restriction K -> S_m
is faithful on each block.

If K has r orbits on a block, they have equal sizes and the
local group permutes them transitively. This action factors
through the quotient point stabiliser, of order 51840.
The simple normal subgroup of order 25920 acts trivially
on the r<=7 orbits, since its order exceeds r!. The
remaining quotient has order two, so r is one or two.
In particular a nontransitive kernel is possible only
for even m. If K is trivial, then r=m and m=2.

These are restrictions, not a complete exclusion. The
pointwise-block lemma requiring double transitivity on
the remaining blocks does not apply directly here.

## 6. Reproduction and status

Run

    node scripts/seven-medium-quotients.mjs /path/to/gps1.g

with the same pinned PrimGrp revision
4ce779157c2a89b2ef513caf1efb2afb905baf2b and SHA-256 as the
previous notes. The script checks the catalogue entries in
degrees 21--35, admissible supports, the two projective-plane
transporter enumerations, the explicit clique and fixed-point
checks, and the simple-quotient order filter.

The constituent computations were performed in exact integer
and permutation arithmetic. Subsequently all computational assertions
in the committed script were rerun together in a JavaScript runtime
against the pinned catalogue content, and passed. This rerun omitted
only the Node-specific file-reading and SHA-256 wrapper. The standalone
Node invocation remains available for independent reproduction.

The next remaining primitive block degrees are 28 and at least
36, with at most seven or six vertices per block respectively.
No new upper-bound witness or numerical lower bound for
eppa(7) is claimed. The previous structural results and
computer-assisted lower bound retain their existing audit
requirements. No census, data branch, or publication was
modified.
