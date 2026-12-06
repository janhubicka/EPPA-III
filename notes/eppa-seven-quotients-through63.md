# Elimination of the remaining primitive block degrees through 63

**Update (6 December 2026):** The remaining gap has been closed. See [the complete seven-vertex proof](eppa-seven-exact224.md): eppa(FJY??)=eppa(7)=224, computer-assisted and subject to the final independent audit of the earlier dependencies. The preceding partial bounds are retained below as historical stages.

**Update:** The [primitive exclusion below 128](eppa-seven-lower128.md) now combines with this note to give 128 <= eppa(7) <= 224.

This closes the residual degrees 49,60,63 in the preceding
[large quotient analysis](eppa-seven-large-quotients.md).
For the four targets F~a??, FJY??, F~z_?, F~r??, a minimum EPPA
witness of order below 224 has no nontrivial invariant partition
into fewer than 64 blocks. In particular any witness of minimum
order below 128 must be primitive. The numerical interval
119 <= eppa(7) <= 224 is not yet improved by this reduction alone.

We assume the earlier transversal and pointwise-block reductions.
All references to selected pairs in a quotient mean the single
nontrivial self-paired orbital L forced by the transversal lemma.
We may delete edges inside blocks and outside L while retaining
the original extension group Gamma and the selected induced graph.

## 1. Coprime splitting of a regular central block kernel

Let N act on b blocks with a regular abelian block kernel K of
order m, central in N. Choose in each block a base point, and
identify its vertices with K by the action of K on the base point.
For g in N, let t_g(B) be the coordinate of the image of the
base point of B in the image block gB. Since g commutes with K,
its action on the whole fibre is addition of t_g(B).

Define s(g)=sum_B t_g(B), with addition in K. The composition rule
t_(gh)(B)=t_g(hB)+t_h(B) shows that s is a homomorphism.
For k in K, s(k)=bk. If gcd(b,m)=1, multiplication by b is
invertible, so M=ker(s) is a complement to K. In particular
N=K x M.

Suppose in addition P=N/K and its point stabilizer P_B are
perfect. Then M is perfect and N'=M. The action of M_B on
a fibre is a homomorphism to K (it commutes with the regular
action), hence is trivial because M_B is isomorphic to P_B.
As M maps onto P, if P is transitive, each M-orbit meets
each fibre in exactly one point. If N is normal in an ambient
extension group Gamma, then N'=M is normal there too. Its
m orbits give a Gamma-invariant partition. For our targets,
1<m<7 contradicts the transversal lemma and minimality.

This is an elementary alternative to computing Schur multipliers
or classifying the extensions individually.

## 2. Degree 49

The affine groups of degree 49 have dimension two and were already
excluded. All remaining entries are product actions on a 7 by 7 grid.
Their pair orbitals have Hamming distances one and two, of
valencies 12 and 36.

If the seven selected points have pairwise distance one, they
are in a coordinate line. The line is determined by any two of
them and every map on at least two selected points extends to
a permutation preserving it. Singleton maps can first be
extended to a swap (or the identity). Restricting to its seven
blocks gives a smaller witness. Hence only a distance-two
configuration, a perfect matching of the two coordinate sets,
needs consideration.

### The small product action

The entry GL(3,2) wreath S2 acts on pairs of nonzero vectors of
F2^3, with independent linear maps in the two coordinates and
possibly a coordinate swap. In a distance-two seven-set each
coordinate is a bijection from the selected indices to the
seven symbols. Normalize both bijections independently by
left cosets of GL(3,2) in S7. There are 30 cosets in each
coordinate and hence 900 pairs of representatives.

Any partial isomorphism of size six has a unique completion
t to a permutation of the seven selected indices. Any grid
permutation extending it preserves the matching, since each
coordinate has just one unused symbol on each side.

For coordinate labellings p,q, an extension without coordinate
swap requires both p t p^(-1) and q t q^(-1) in GL(3,2).
With a coordinate swap it requires both q t p^(-1) and
p t q^(-1) in GL(3,2). These tests are also sufficient
for the full matching permutation t.

The numbers of forced nonidentity permutations obtained from
all partial maps of sizes six and seven are 35,55,35,39 for
the four targets respectively. None of the 900 coset pairs
satisfies all these tests for any target. The computation
uses the 168 explicitly generated invertible linear maps
on F2^3 and no numerical solver or search cap.

### The four large product actions

The remaining entries have normal socle S=A7 x A7, acting
in the two coordinates. Since 49m<224, we have 2<=m<=4.
The simple factors of S_B=A6 x A6 must be contained in
the image of the pointwise block fixer: its quotient in P_B
has order at most m!<=24. In particular the pointwise fixer
of B acts transitively on the 36 distance-two neighbors of B.

As in the degree-50 argument, equal cross-adjacency rows
toward one L-neighbor define the same equivalence for every
L-neighbor. Quotienting by these equalities would preserve
the selected graph and all extensions, so minimality forces
distinct cross rows and columns. Since L is connected by
primitivity, any block-kernel element fixing one block
pointwise fixes the whole host. Thus K acts faithfully on
each block.

The centralizer C of K in Gamma contains every pointwise
block fixer, by faithfulness of the restriction to that block.
Its image in P is normal and contains S_B. The normal
closure in S of S_B is S (each A6 has nontrivial projection
to its simple A7 factor). Hence C induces a transitive
action on the 49 blocks. Every C-orbit meets every block,
so there are at most m<=4 C-orbits. The transversal lemma
forces C to be transitive on the host. A member of K fixing
a point then fixes everything by commuting with C. Moreover,
K need not initially be assumed transitive on a fibre:
because C is transitive, K is semiregular, so its orbits
have size |K|. Its orbit partition refines the original
blocks, with r=m/|K| orbits per block. The transitive action
on these r orbits factors through P_B. The subgroup S_B
is killed in that action, since r<=4.

For clarity, we handle possible nontransitivity directly
using the socle preimage N=pi^(-1)(S). Its action on each
block's K-orbits is trivial at the block stabilizer N_B.
Indeed the action factors through S_B, perfect with no
nontrivial quotient of order dividing r!. Therefore each
N-orbit meets a block in exactly one K-orbit: N is transitive
on blocks and contains K. There are r N-orbits, an invariant
partition because N is normal. Since r<=4, minimality
forces r=1. Thus K is regular of order m, and abelian
because m<=4. Now K<=C, and N<=C because S<=pi(C).
The splitting argument in Section 1 applies to N, using
gcd(49,m)=1 and perfectness of S and S_B. It produces
m<7 invariant classes, a contradiction.

## 3. Degree 60

The five diagonal-type entries of orders 3600,7200,7200,7200,
14400 have explicit permutation generators in the pinned
PrimGrp catalogue. The previous Schreier transporter test
applies without any change. Every self-paired orbital of
valency at least six has zero possible anchor five-cliques
fixed by a permutation exchanging a representative ordered
pair. Thus no seven-set can admit even the first required
twin transposition. All five actions are excluded.

The remaining entries are projective line groups over F59
and natural actions, already excluded.

## 4. Degree 63: the symplectic action

The first four unitary entries were previously excluded.
The fifth is the action of P=Sp(6,2) on the 63 nonzero vectors
of its standard six-dimensional binary symplectic space V.

All selected pairs have the same polar value, because they
are in one P-orbital. If the value is zero, their span is
totally isotropic, of dimension at most three. This contradicts
the earlier linear dependence-support lower bound of six.
Thus every distinct pair of selected vectors has polar value
one. Their 7 by 7 Gram matrix is J+I, of rank six, with kernel
spanned by the all-ones vector. They span V and their only
nonzero dependence is the sum of all seven vectors.
In particular any permutation of the seven vectors extends
to a linear symplectic map, by prescribing the images of
any six, which form a basis.

Here m<=3. Fix a block B, identified with vector v.
Its quotient stabilizer P_v has order 23040. We need the
image R_v of the pointwise block fixer to be transitive on
the 32 vectors w with B(v,w)=1. The following elementary
finite check establishes this even though P_v itself
has nontrivial small quotients.

For a nonzero vector a in v-perp other than v, let
T_a(x)=x+B(x,a)a be its symplectic transvection.
There are 30 such vectors. They generate P_v, form one
conjugacy class under P_v, and their graph of commuting
pairs is connected. Moreover the stabilizer of a point
w with B(v,w)=1 contains one of these transvections.
These claims are checked by the accompanying SymPy
script, computing the order 23040, the orbits of the
generators and the connected graph defined by B(a,c)=0.

The quotient P_v/R_v is a quotient of a subgroup of S_m.
For m<=3, such a quotient is either trivial, C2, C3,
or S3. Since the generators are involutions it cannot
be C3. In S3, nonidentity conjugate involutions are
transpositions, and commuting transpositions are equal.
Connectedness of the commuting graph would make all the
generators equal, so S3 is impossible as well. If the
quotient is C2, every generating transvection maps to
its nontrivial element. The stabilizer of w contains
one, so its image surjects onto P_v/R_v. It follows
that R_v is transitive on the 32 nonorthogonal neighbors.
The trivial quotient case is immediate.

Now equal cross rows are eliminated and faithfulness of
K on each block follows exactly as at degree 49. The
centralizer C of K projects onto all of P: it contains
the pointwise block fixers, whose images are nontrivial,
and P is simple. Hence C is transitive on blocks and,
since its at most m<=3 orbits cannot give a nontrivial
invariant partition, on the host. Thus K is semiregular.

In fact K is transitive on each block. If it has r>1
orbits per fibre, then r divides m. Since m is 2 or 3,
this forces K=1 (faithfulness and semiregularity).
The full extension group is then P, acting on a
refinement with m points over each vector. The point
stabilizer P_v acts transitively on the m labels. The
preceding transvection argument shows that its only
possible nontrivial quotient of degree at most three
is C2. Thus m=2, with the quotient action sending
each of the 30 generating transvections to the nontrivial
permutation.

Take a twin transposition on the seven selected vectors,
fixing a third selected vector v. Its unique linear
extension is T_a with a the sum of the two moved vectors.
Indeed B(a,v)=0 and B(a,w)=0 for the other fixed selected
vectors, while T_a swaps the two moved vectors. Also
a!=v, since any three selected vectors are independent.
Therefore T_a is one of the generating transvections of P_v
and interchanges the two fibre labels over v. It cannot
fix the selected point over v, contrary to EPPA.

Consequently K is regular of order m and abelian.
Since C maps onto P and contains K, Gamma=C centralizes K.

Every partial isomorphism can now be extended preserving
the union of the seven selected blocks. Complete its
block map to a permutation of the seven vectors, realized
in P by the basis argument. Lift that permutation to Gamma,
and adjust it by the regular kernel to match one selected
domain point. Compare with any actual extension of the
partial map. Their quotient fixes the domain blocks
setwise and that point, and centralizes K. It fixes the
entire chosen block pointwise, then every other domain
block pointwise by distinct cross profiles (all selected
pairs are L-neighbors). Thus the chosen lift agrees on
the entire domain. The empty map is trivial.

Restriction to the seven selected blocks gives a smaller
witness, a contradiction.

## 5. Degree 63: the full linear action

The final nonnatural action is P=GL(6,2)=PSL(6,2) on
nonzero vectors. It is doubly transitive. Its point
stabilizer has structure 2^5:GL(5,2) and is perfect:
GL(5,2) is simple and perfect, and its commutators with
the normal elementary abelian module span that module,
since the module is nontrivial irreducible. Thus
R_v=P_v for m<=3, since the quotient is solvable.

Distinct cross rows, faithfulness of K on each block,
and transitivity of C=C_Gamma(K) follow as before,
using simplicity of P. The same argument with K-orbits
also shows K is transitive on each fibre: their number
r<=3 would otherwise give a nontrivial transitive
quotient of the perfect group P_v in S_r. So K is
regular abelian of order m, and central in Gamma.

If m=2, Section 1 applies with b=63 coprime to m.
Both P and P_v are perfect, giving two invariant
classes, a contradiction.

If m=3, we use the cross matrices rather than splitting
the group extension. Since K is regular and central, label
each block by C3. Cross adjacency is determined by the
difference of the two labels, and its subset of allowed
differences has constant cardinality across ordered block
pairs by double transitivity. It cannot be zero or three,
since both selected edges and nonedges occur. If it is two,
complement the cross adjacency (and leave internal-block
edges deleted), replacing the selected graph by its complement.
Now every cross matrix is a single matching with shift
s(B,D) in C3, and s(D,B)=-s(B,D).

For any triple of distinct blocks the sum
s(B,D)+s(D,E)+s(E,B) is invariant under P: changing a
fibre's origin or applying a lift of a quotient permutation
adds differences of shifts, which cancel in this sum.
Every transposition of two members of a triple fixing
the third is realized by a linear map in GL(6,2), whether
the three vectors are independent or sum to zero. Hence the
sum equals its negative. Over C3 it must be zero.

Fix a reference block B0. All shifts therefore have form
s(B,D)=s(B0,D)-s(B0,B). Relabel the fibres by these
reference shifts. All matchings become parallel, and the
graph is a disjoint union of three cliques. Neither our
target nor its complement is a union of cliques, so
this is impossible. This eliminates m=3.

## 6. Reproduction and status

The diagonal-type and small grid tests were appended to
scripts/seven-large-quotients.mjs. All its computational
assertions passed together against the pinned catalogue
content, excluding only the Node file-reading and checksum
wrapper. The group-theoretic finite checks for the symplectic
stabilizer were executed locally in Python with SymPy,
and passed; they are reproduced by

    python scripts/seven-symplectic63.py

The previous catalogue signatures include all entries at
degrees 49,60,63. The arguments above use their standard
product, diagonal and classical-action identifications and
the earlier structural reductions; these are not independently
formalized in Lean.

The remaining imprimitive regime below 224 has a primitive
quotient of degree 64 through 111. In particular its fibre
size is at most three (and at most two for degrees at
least 75). No improved upper bound or new global numerical
lower bound is asserted here. No census, data branch, or
publication workflow was modified.
