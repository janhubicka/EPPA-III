# Six-vertex EPPA numbers: completion of the block-system exclusion

This supplements `eppa-six-imprimitive-reduction.md` and the earlier
positive certificates. It uses the transversal argument of Section 5.3
of the November 21 version of `main-new.tex` (Graphs with small EPPA
witnesses, Lemma doublecover), and the pointwise stabilizer idea in
Section 7.2 (Lemma boundneighboringset). The half-order hypothesis of
the manuscript's classification is NOT used here.

With the earlier exclusions and positive certificates, the results are
the following (up to complementation):
```
E}??  56
E{_?  56
EJY?  56
E^o?  64
```
In particular eppa(6)=64, since every other six-vertex graph already
has a witness of order at most 56 (the catalogue and the earlier
40-vertex certificates). This is a computer-assisted result relative
to the pinned PrimGrp data and standard elementary group facts, not
a Lean-verified theorem.

## 1. Quotient partial-automorphism filter

Write b for the number of maximal blocks, m for their size, Γ for
the automorphism group of a minimum witness H, and P for its primitive
block action. By the earlier transversal/orbital reduction every selected
vertex lies in a different block, and all 15 selected block pairs belong
to a single self-paired orbital of P. Every partial automorphism of
the selected graph must be realized by P on the six blocks.

The script six-quotient-filter.py enumerates ordered injections modulo
P by the successive pointwise stabilizers of already chosen images.
It requires the 15 pairs to be in a single self-paired orbital;
it also requires the twin transposition to be possible, including fixing
the other four blocks. Finally it checks every partial isomorphism of
size 3..6 by successive transporter/stabilizer operations (sizes 1,2
follow from transitivity and the pair condition). For the natural
S_b and A_b actions the filter is immediate: S_b always works,
A_b is 6-transitive for b>=8, and a twin swap with all four other
selected points fixed is impossible in A_6,A_7. The remaining actions
are constructed explicitly and the group orders checked against
the pinned PrimGrp entries when provided.

There are 106 group entries over degrees 6,7,8,9,10,11,12,13,14,15,
16,18,21. In each degree the following are the only passing actions,
identically for each of the four target types:
* b=6,7: S_b.
* b=8,9,10,11,13,14,15,18: A_b,S_b.
* b=12: A12,S12,M12.
* b=16: A16,S16, AGL(4,2), 2^4:S6.
* b=21: A21,S21, S7 on 2-sets, PSigmaL(3,4), PGammaL(3,4).

## 2. Pointwise-block stabilizer reduction (new)

Lemma. Suppose a minimum witness H for a non-cluster graph G whose
complement is also non-cluster has b>=6 blocks, and the induced action
of Γ fixing any one block pointwise is 2-transitive on the other
blocks. Then such an H cannot exist.

Proof. The block quotient is 2-transitive. Fix an original block B.
For C distinct from B, the partition of B by identical adjacency rows
to C is independent of C: the pointwise stabilizer of B permutes the
other blocks transitively and fixes every vertex of B. Therefore equal
rows to C imply equal adjacency to all vertices outside B. The resulting
equivalence relations in all original blocks give a Γ-invariant
refinement, with cross-class adjacency uniform between distinct original
blocks. If nontrivial, delete all internal-block edges (which does not
change the selected transversal) and quotient by the classes to obtain
a strictly smaller witness. Consequently all cross matrices have distinct
rows and columns.

For distinct blocks B,C,D, the distinct adjacency profiles of the
vertices of C to B are exactly the profiles of the vertices of D to B
(by transitivity of the pointwise fixer of B). Match vertices with the
same profile. This gives a bijection f^B_CD from C to D. Label all blocks
other than B using these profiles as labels. The pointwise fixer of B
preserves the labels and is 2-transitive on the other blocks, so all
ordered cross matrices between those blocks are identical in these
labels. If B' differs from B,C,D, then equality of profiles to B'
for vertices of C,D is precisely equality of labels (the common cross
matrix has distinct rows). Thus f^B_CD=f^B'_CD. These matchings
are independent of the reference block and coherent (use a reference
block outside any three blocks). They are Γ-invariant. Hence we have
m global label classes, each meeting every original block once.
The cross matrix for distinct original blocks is uniform in these
labels: choose a reference outside the two ordered pairs of blocks
and use its pointwise stabilizer. Thus if all selected vertices have
the same label, the selected graph is complete or empty; if different
labels repeat, the invariant equivalence relation forces G or its
complement to be a union of cliques; and if all six labels are distinct,
the graph on the m labels (with the common cross matrix off diagonal)
is a smaller EPPA witness. Contradiction. QED.

To apply, let L be the induced permutation group of the setwise
stabilizer Γ_B on the m vertices of B, and R the image in P_B of
the pointwise stabilizer Γ_(B). Then R is normal in P_B and
P_B/R is a quotient of L. If P_B has a simple 2-transitive subgroup
of order exceeding m!, R contains it. This includes A_{b-1} when
b>=m+2 and b>=6, and M11 for M12 with m=4. For AGL(4,2) with
m=3, GL(4,2) is simple (A8), acting 2-transitively on the 15
nonzero vectors. These give immediate exclusions, including the order-45 shapes (3,15)
and (5,9), independently of their existing census.

For the remaining natural alternating/symmetric cases:
* (m,b)=(7,6),(8,6),(9,6),(7,7),(8,7),(9,7): if R fails to contain the
  alternating subgroup of P_B, then R=1 and L must have quotient
  S5 (b=6) or S6 (b=7). No transitive group of respective degrees
  7,8,9 has that quotient: imprimitive groups of degree 8 or 9
  embed in solvable wreath products of degrees 2,4 or 3,3;
  all primitive groups in the pinned lists have orders not
  divisible by 120 or 720 as appropriate, except natural A_m,S_m,
  which have no such quotient. For degree 7 the list is primitive.
  Hence the lemma applies.
* (6,7),(7,8): if R does not contain A_{b-1}, R=1. Then L
  has quotient S6 for b=7, or A7/S7 for b=8. Since L<=S_m,
  m=b-1 and these are the full symmetric or alternating groups
  of degree m, the kernel of that quotient is trivial (including
  the case of a hypothetical order-two kernel in S7).
  The block kernel of Γ acts trivially on B, hence all blocks;
  Γ=P faithfully. These coset actions are checked below.

## 3. Remaining affine and projective quotients at b=16,21, m=3

For 2^4:S6 take the derived subgroup Q, of order 5760;
it is perfect and 2-transitive, and its point stabilizer of order
360 is perfect. For the two projective degree-21 actions take
Q=PSL(3,4), perfect, 2-transitive, and with perfect point stabilizer
of order 960. All these statements except the standard normality
of PSL in its semilinear overgroups are checked from generators.

Let K be the kernel on blocks. If K=1, Q's point stabilizer acts
trivially on a fiber of order 3, since S3 is solvable. Thus the
normal subgroup Q has three orbits of size b on H. The selected
graph must lie in one of these classes (there are fewer than six),
giving a smaller witness. Otherwise K acts transitively on each
fiber by primeness; the cross matrices are perfect matchings or their
complements. Uniformly complement if necessary. By the prime kernel
lemma in the preceding note, K embeds faithfully in S3 and is C3
or S3; perfectness of Q makes the outer action trivial. In the
S3 case the centralizer is trivial; in the C3 case the invariant
oriented triangle-sum space is zero, checked by F3 elimination
using the actual Q generators. Hence the matchings can be made
globally coherent and the label reduction rules out the host.
Reproduction: check-affine16-three.py and check-projective21-three.py.

For S7 on the 21 two-subsets, the selected six blocks form a
six-clique in the intersecting-pairs orbital (the disjointness
orbital has clique number 3). Six pairwise intersecting distinct
two-subsets have a common element. Restrict H to the union of
the six blocks containing that common element. Any extension of
a partial isomorphism on at least two selected vertices preserves
that star, because the common element is determined by any two
of its blocks. Singleton maps can be extended to a two-vertex
map by swapping the two selected vertices, and identity maps
are trivial. The restriction is therefore a smaller witness.

## 4. The last 60-vertex case (m,b)=(10,6)

P=S6. Unless the pointwise-block lemma applies, R=1 and
L<=S10 maps onto S5 with kernel K_B, the image of K in one
block. The number r of K_B-orbits is 1,2,5,10. If r=2 or 5,
refine by K-orbits; the induced action on the refined system is
a faithful coset action of P with b*r blocks, since K acts
trivially on the orbit system and P is faithful on original blocks.
The block stabilizer S5 acts transitively on r labels.

r=2: its index-two subgroup is A5. The refined blocks are
(i,sign) with global sign action of S6; the sign partition gives
two invariant classes, one of which must contain all selected
vertices. This contradicts minimality.

r=5: the point stabilizer acts naturally on five labels
(any transitive degree-five action of S5 is faithful, and
Aut(S5) is inner). Refined blocks are the ordered distinct
pairs (i,j) of six symbols. No self-paired orbital on these
ordered pairs has a six-clique containing one pair for each
first coordinate. The self-paired types are same first, same
second, reversed pairs, all four symbols distinct. Same first
is excluded by the original transversal; same second excludes
the first coordinate equal to that second coordinate; reverse
pairs can form only a two-clique; disjoint pairs at most a
three-clique. Hence the earlier single-orbital reduction
excludes this case.

r=1: K_B is transitive. If L is primitive of degree 10,
the pinned list contains no group with a nontrivial kernel
in a quotient onto S5 (the 2-set S5 itself has trivial kernel).
If L is imprimitive with five blocks of size two, the kernel
of that internal block action is solvable and must map trivially
to S5, which has no nontrivial solvable normal subgroup.
Thus the quotient onto S5 factors through the internal five-block
action and K_B fixes all five internal blocks, contradiction.
If L is imprimitive with two blocks of size five, let L0
fix the two internal blocks setwise. K_B is transitive, so
L0 still maps onto S5 and K_B intersect L0 acts transitively
on each internal block. Inside S5 x S5, the two coordinate
kernels are normal in L0 and commute. An element of K_B
interchanging the two blocks interchanges their images in S5
(and induces trivial conjugation in the quotient), so the images
are equal and commute. The only abelian normal subgroup of S5
is trivial; therefore both coordinate kernels map trivially.
The quotient factors through each coordinate projection, which
must be S5 and map isomorphically to S5. Thus K_B intersect L0
fixes both internal blocks pointwise, contradiction.

r=10: K is trivial and the host action is a coset action of
S6 corresponding to an index-ten subgroup of S5 of order 12.
Such a subgroup is intransitive on five letters (5 does not
divide 12), and the only possibilities by orbit sizes are A4
on four letters and S3 x S2 on a 3+2 partition. Both are checked.

## 5. Faithful finite actions and final computation

For (6,7), S7 acts on cosets of an index-six subgroup of S6.
Any such subgroup arises as a point stabilizer in a degree-six
action of S6; that action is faithful, thus an automorphism of S6.
It is isomorphic to S5 and generated by a 5-cycle and an involution.
Fix the 5-cycle and enumerate all involutions, retain the generated
order-120 subgroups, and identify conjugates under S6. This finds
two classes, natural and outer.

For (7,8), an index-seven action of A7 or S7 is faithful;
the usual automorphism descriptions of A7 and S7 show it is
the natural action. The 56-point action is on ordered distinct
pairs of eight letters; A8 and S8 have identical pair orbitals
(verified by actual generators). For (10,6) use the two groups
in Section 4.

For all five actions, enumerate every self-paired non-diagonal
orbital graph (27 total). This suffices because if H is a witness
for G then all ordered edges of G lie in one self-paired orbital
of Γ, and the graph consisting of that orbital alone is also a
witness for the same G. All four targets in both orientations
fail the necessary common-neighbor-count test on every one of
the 27 graphs (216 graph/target/orientation checks). Hence none
of these actions yields even a candidate. Together with the
previous primitive and prime/two-block reductions this covers
every factorization in the remaining table (orders 40..63).

Reproduction (using the same pinned gps1.g as the preceding note):

    python scripts/six-quotient-filter.py gps1.g
    python scripts/check-affine16-three.py gps1.g
    python scripts/check-projective21-three.py
    python scripts/six-faithful-pair-actions.py /tmp/faithful.txt
    c++ -O3 -std=c++17 scripts/screen-six-orbital-graphs.cpp -o /tmp/screen
    for g in 'E}??' 'E{_?' 'EJY?' 'E^o?'; do
        /tmp/screen /tmp/faithful.txt "$g" 27
    done

Positive witnesses were rerun with the independent exhaustive colored
isomorphism verifier: 1078, 1006, 1142 partial maps for the three
56-vertex certificates; 788 partial maps for E^o? in the 64-vertex
affine polar graph with adjacency Q(x+y)=1 for
Q(x)=x1*x2+x3*x4+x5*x6 over F2 and embedding
(0,1,12,52,28,8). The three exact 40-vertex positives were also
rerun. No order-42/40 census, publication, or data branch modified.
