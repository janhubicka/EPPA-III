# Affine obstructions for the difficult seven-vertex graphs

The global interval remains 119 <= eppa(7) <= 224, with eppa(F~r??)=119
by the preceding computer-assisted proof. The difficult upper-bound types
are F~a?? and FJY?? (upper bound 224), and F~z_? (upper bound 210).
Here we eliminate a large family of potential witnesses, using an elementary
dependence-support observation valid over arbitrary fields, followed by
exact binary linear algebra. These exclusions do not assert a new global
numerical bound.

## 1. Affine dependence supports

Suppose distinct points v_0,...,v_(n-1) of an affine space over a field
realise every partial isomorphism of a graph G by affine transformations.
For a nonempty subset U of vertices, call U replaceable if some i in U
and j outside U have identical adjacency to U\{i}. Call U admissible
if no selected subset inducing an isomorphic graph is replaceable.

**Lemma.** The support of every nonzero affine relation
sum_i c_i v_i=0, sum_i c_i=0, is admissible.

Indeed, an induced graph isomorphism transports the coefficients of a
relation to the new support. If that support is replaceable, extend
the partial isomorphism that fixes every other vertex in it and replaces
i by j. Subtract the two relations. The result is c_i(v_i-v_j)=0,
impossible since c_i is nonzero and the points are distinct.

Consequently, if every admissible support contains some fixed index h,
the relation space has dimension at most one: evaluation of the coefficient
at h is an injective linear map to the field. Thus the affine span has
dimension at least n-2. This observation does not require the field to
be finite or have characteristic two.

For the three target graphs the admissible supports, encoded by bitmasks,
are as follows.

| Graph | Admissible supports | Intersection |
|---|---|---|
| F~a?? | 15,63,79,126,127 | 14 |
| FJY?? | 30,63,121,127 | 24 |
| F~z_? | 63,120,127 | 56 |

The verifier groups the 127 nonempty subsets by exact induced graph
isomorphism type and tests every possible replacement. In each case,
the intersection is nonempty, and hence the selected affine span has
dimension at least five.

The argument applies also to the block action of a minimum EPPA witness
whenever the quotient acts by affine transformations: the transversal
lemma ensures that the seven points in the block quotient are distinct,
and all selected partial isomorphisms are realised there.

## 2. Primitive affine witnesses

For a primitive affine host of order less than 224, the preceding dimension
bound leaves only binary spaces of size 32,64,128 (the smallest possible
odd-characteristic space has 3^5=243 points).

In a minimum witness all selected edges belong to one self-paired orbital,
and all selected nonedges belong to a different self-paired orbital. The
pinned PrimGrp catalogue gives three affine entries at each of degrees
32 and 128, all doubly transitive, hence impossible. At degree 64 there
are 64 affine entries, of which 47 are not doubly transitive.

The verifier constructs the orbits of the supplied linear generators on
the nonzero vectors; these are the suborbits of the point stabiliser.
Every calculated subdegree is checked against the catalogue. For each
ordered pair of distinct orbitals capable of accommodating the selected
degree and nondegree, test every injective placement of each target. The
first point and first difference may be fixed, by translation and the
transitivity of the linear group on that orbital. At each subsequent
step, require the prescribed edge and nonedge orbitals. Also require
equality of common-neighbour counts of isomorphic selected subsets
in each of the two orbital graphs separately. These are necessary
conditions for every EPPA witness. No numerical lower bounds on EPPA
numbers are used to prune these tests.

Results: 1,110 ordered orbital-pair tests, 223,630 accepted partial
search nodes, zero full placements, zero caps.

This excludes all primitive affine witnesses of order below 224 for
the three targets. It is not an exclusion of all primitive witnesses:
non-affine primitive actions are separate.

## 3. Affine primitive quotients of imprimitive witnesses

For a maximal proper block system with m>=2 points in each block and
b blocks, and total order below 224, the affine dimension bound leaves
only b=32 or b=64. An odd-characteristic affine quotient is impossible.

For b=32 the three affine primitive groups are AGL(1,32), AGammaL(1,32)
and ASL(5,2). The first two cannot realise a twin transposition fixing
five selected points: a nonidentity affine-semilinear map of F32
has at most two fixed points (the nontrivial field automorphisms have
fixed field F2). For ASL(5,2), the point stabiliser GL(5,2) is simple,
doubly transitive on the other 31 points, and has order greater than
m! for m<=6. It lies in the image of the pointwise block stabiliser,
so the pointwise-block lemma of the six-vertex paper excludes this case.

Thus only b=64, m=2 or 3 remains among affine primitive quotients.

## 4. Matching double covers of a doubly transitive affine quotient

We can eliminate the entire subcase b=64, m=2 with doubly transitive
affine quotient, without a census of 128-vertex graphs.

Let E,F be the two distinct selected host orbitals. Both project to
the unique nontrivial quotient orbital. Let e_E,e_F count their cross
edges between a pair of blocks. Their valencies are e_E*63/2 and
e_F*63/2, hence e_E,e_F are positive even integers. Since their sum
is at most four, both are two. Neither cross graph can be a two-edge
star: a quotient element reversing the two blocks must preserve the
orbital, but a star has different degree multisets on the two sides.
Thus the two orbitals are complementary matchings on every block pair.

Keep only E as edges. This preserves the witness property. The global
simultaneous flip of both points of every block preserves all matching
edges; adjoin it to the original automorphism group. In the resulting
partition-preserving group, the block kernel is precisely this flip
of order two: a kernel element that fixes one block pointwise must
fix all others by the matchings. The flip is central.

Let T be the preimage of the elementary abelian translation subgroup
V=F2^6 of the affine block action. It has order 128 and acts regularly
on the host vertices. For any lift of v in V, its square belongs to
the central kernel C2 and does not depend on the lift. The resulting
square map q:V->F2 is a quadratic map (its polar form is the commutator
map of this central extension). It is invariant under the linear
point stabiliser H, transitive on the nonzero vectors. Hence it is
constant there. A quadratic map cannot have value one on all nonzero
vectors in dimension at least three: its polar form would have value
one on every pair of distinct nonzero vectors, contradicting
bilinearity on three independent vectors. Consequently q=0 and T
is elementary abelian.

Choose a splitting T=V x F2 with the second coordinate the central
flip. As T acts regularly and the cross edges are matchings, the
Cayley connection set has exactly one lift (v,f(v)) of each nonzero
v in V. Set f(0)=0. The point stabiliser acts by linear transformations
on T fixing the central kernel, and its image on V is H. Thus for
each h in H,

    f(hv)+f(v) = l_h(v)

for some linear functional l_h. Changing the splitting adds a linear
functional to f, so choose f(e_i)=0 for the six coordinate basis vectors.
For each supplied generator h the necessary and sufficient condition
is then the homogeneous equation

    f(hv)+f(v)+sum_{i:v_i=1} f(h e_i)=0.

This is a binary linear system on the 64 function values, with f(0)=0
and the six gauge conditions.

There are 17 doubly transitive affine entries of degree 64 in the
catalogue. Exact row elimination gives 12 solution spaces of dimension
one, four of dimension two, and one of dimension four. We enumerate
all 56 functions (counted separately for the catalogue entries).
For every function there is a constant c in F2 such that

    a(v)=f(v)+c*1_{v!=0}

is quadratic, possibly with an additional linear part. The verifier
checks this directly by testing bilinearity of
a(u)+a(v)+a(u+v) on all vectors and coordinate additions.

It remains to exclude the selected configuration in the resulting
symplectic two-graph. Write its vertices as (v_i,s_i).
For each selected pair its adjacency bit is

    A_ij = 1+s_i+s_j+f(v_i+v_j).

For a triple, summing cancels the three signs and the linear part,
giving the alternating polar form B on two differences, plus the
constant 1+c. If B=0, the triple edge parity would be constant,
which is false for each target. Otherwise the radical of B is
H-invariant (because f is invariant modulo linear functions).
The primitive affine action makes H irreducible; therefore B is
nonsingular on V.

The pullback of B to the six-dimensional formal difference space
is the alternating form determined by triple parities of the graph
or its complement. The possible ranks and radicals are:

| Graph | Orientation | Rank | Radical masks |
|---|---|---:|---|
| F~a?? | original | 4 | 0,30,46,48 |
| F~a?? | complement | 2 | 0,6,10,12,51,53,57,63,65,71,75,77,114,116,120,126 |
| FJY?? | original | 4 | 0,24,78,86 |
| FJY?? | complement | 4 | 0,6,33,39 |
| F~z_? | original | 4 | 0,24,40,48 |
| F~z_? | complement | 2 | 0,3,5,6,57,58,60,63,65,66,68,71,120,123,125,126 |

For rank four, no nonzero vector in the radical has admissible support
from Section 1. The actual difference map must therefore be injective,
and the selected affine span has dimension six. For rank two, its
dimension is at least five. A d-dimensional subspace of a nonsingular
six-dimensional alternating space with restricted rank r must satisfy
2d-r<=6, because its radical lies in its orthogonal complement.
Both possibilities violate this inequality. This proves the exclusion.

**Conclusion.** In a minimum witness of order below 224 with affine
primitive quotient, the only remaining shapes are a 64-block quotient
with block size three (order 192), and a 64-block quotient with block
size two (order 128) whose quotient is not doubly transitive.
Neither has been excluded by this note. In particular we have not
excluded all witnesses of order 128 or 192.

## 5. Reproduction and auxiliary searches

Run the standalone checker:

    node scripts/seven-affine-exclusion.mjs /path/to/gps1.g

It uses the same pinned PrimGrp revision
4ce779157c2a89b2ef513caf1efb2afb905baf2b and SHA-256 as the preceding
notes. It reconstructs the support sets, the binary group suborbits,
the exhaustive primitive placement tests and the matching-cover
linear systems. The computations were also performed directly with
exact integer bitset arithmetic while developing the checker.

An additional exploratory search tested the signed-coordinate permutation
groups on vectors with fixed support size (and their antipodal quotients)
of orders below 224, with between four and eleven coordinates and
non-full support. The tested actions yielded no common-neighbour profile
hit for the three targets; these are only exclusions for those specified
actions, not their potentially larger full graph automorphism groups.
The folded Johnson action on the 126 partitions of ten points into
two equal parts also failed the necessary tests. No improved positive
witness is claimed.

No catalogue computation, data branch, or publication workflow was
changed.
