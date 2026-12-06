# The exceptional symplectic block action

This closes the exception in [the quotient analysis through degree 35](eppa-seven-medium-quotients.md) and extends that analysis through degree 39. The targets are F~a??, FJY??, F~z_?, and F~r??.

**Result.** Subject to the previously established natural-quotient and transversal reductions, no minimum EPPA witness of order less than 224 for any of the four targets has a nontrivial invariant partition into at most 39 blocks.

The numerical interval for eppa(7) remains [119,224]. No new upper-bound witness is claimed.

## 1. The seven selected quadratic forms

Let V be a six-dimensional binary symplectic space, with nonsingular alternating form B. Fix a quadratic form Q with polar form B. Every other quadratic form with this polar form is uniquely Q_v(x)=Q(x)+B(v,x). Forms of the same type as Q correspond to the vectors satisfying Q(v)=0: this follows from Q(x)+B(v,x)=Q(x+v)+Q(v), by counting zeros.

The symplectic group acts affinely on the parameters v. If Q is one of the selected forms, take its parameter to be zero. Thus selected forms are represented by seven distinct vectors v_0=0,v_1,...,v_6 satisfying Q(v_i)=0. The value

    B(v_i+v_j,v_i+v_k)

is invariant under the symplectic action and symmetric in the three indices. If the action realises every partial isomorphism of a target, this value depends only on the number of edges in the selected triple. Its sum over the four triples of a four-set is zero by bilinearity.

For each of our four targets, enumeration of the sixteen binary functions on triple edge counts gives exactly four functions satisfying that identity:

    (0,0,0,0), (0,1,0,1), (1,0,1,0), (1,1,1,1).

On the six formal difference generators the corresponding polar ranks are

| Target | Constant zero | Parity | Complemented parity | Constant one |
|---|---:|---:|---:|---:|
| F~a?? | 0 | 4 | 2 | 6 |
| FJY?? | 0 | 4 | 4 | 6 |
| F~z_? | 0 | 4 | 2 | 6 |
| F~r?? | 0 | 4 | 2 | 6 |

The relation-support argument of the preceding notes shows that the kernel of the formal difference map has dimension at most one. A nonzero kernel vector must lie in the polar radical, be singular for the quadratic form whose six formal generators are singular, and have an admissible support on the original seven points.

For rank r and image dimension d, embedding in V requires 2d-r<=6. Enumerating all radical vectors, converting each into its even support on the seven points, and applying these necessary conditions leaves exactly one case for every target: constant one, dimension six, and zero kernel. The quadratic form is necessarily

    Q(x) = sum_{i<j} x_i x_j

in the basis of the six difference generators. It has exactly 28 zeros, so it has minus type. This immediately excludes the degree-36 symplectic action on plus-type forms.

For the degree-28 action it proves that the selected forms are a frame: after choosing any of them as origin, their six differences form a basis, with all off-diagonal polar values one.

Every permutation of the seven forms is realised by a unique symplectic transformation. Indeed, relative to a selected origin and its proposed image, map the difference basis to the corresponding difference basis. This preserves the polar form. It also maps the two anchored quadratic forms to each other, since each basis consists of singular vectors for its anchored form, and the polar forms agree. The induced affine action on quadratic forms is therefore the desired permutation.

If a transposition of two of the seven forms fixes another selected form Q_u, anchor coordinates at Q_u. Put a=v_i+v_j for the difference between the two transposed parameters in these coordinates. Then Q_u(a)=1. The transvection

    x -> x+B(x,a)a

interchanges these two parameters and fixes the other five. Hence, by uniqueness, it is the symplectic transformation realising this transposition.

The 36 anisotropic transvections of a minus form generate the full orthogonal group of order 51840; the group is transitive on its 36 anisotropic vectors. In particular these transvections are conjugate and cannot belong to its proper normal subgroup of index two. Both assertions are verified directly by the accompanying permutation-group calculation, as are the two actions of Sp(6,2) on the 28 and 36 forms.

## 2. Elimination of the 28-block case

Suppose a minimum witness has 28 blocks of size m, with 2<=m<=7, and primitive block action P=Sp(6,2) on the minus forms. Use Gamma for its automorphism group and K for its block kernel.

Recall the conclusions from the preceding note. The image of the pointwise fixer of any block contains the simple normal subgroup of index two of its quotient point stabiliser, of order 25920, isomorphic to PSp(4,3). This uses 25920>m!. In particular it is transitive on the other 27 blocks. Minimality implies that every cross-block adjacency matrix has distinct rows and columns. Consequently the restriction of K to each block is faithful. Furthermore K has r=1 or 2 orbits on each block: the quotient point stabiliser acts transitively on the r orbits, and its simple subgroup is killed in any action of degree r<=7.

### Two orbits are impossible

Suppose r=2. The action on these two orbits of the fibre over any block factors through the quotient point stabiliser. It is the nontrivial action of the orthogonal group on two points, whose kernel is the simple normal subgroup of index two.

Choose a twin transposition in the target, and one of the five selected vertices it fixes. By Section 1 the induced permutation of the 28 blocks is uniquely determined: in the stabiliser of the fixed selected block it is an anisotropic transvection. Such an element interchanges the two K-orbits on that block. It cannot fix the selected vertex, a contradiction.

Thus K is transitive on every block.

### The centraliser is transitive

Put C=C_Gamma(K). If an element of Gamma fixes a block B pointwise, it centralises K, since conjugation preserves the restriction of every element of K to B, and this restriction is faithful. Hence the image of C in P contains the nontrivial simple subgroup described above. As C is normal in Gamma and P is simple, the image of C is all of P, so Gamma=KC.

If C is intransitive on the host, its orbits form an invariant partition. Every orbit intersects every original block, because C induces a transitive block action, and Gamma transitively permutes the C-orbits. Hence the number t of C-orbits divides m. The transversal lemma implies t>=7. Since m<=7, necessarily t=m=7; every orbit then meets each block in exactly one point.

In that case label each vertex by its C-orbit. C preserves these labels, and its quotient action on blocks is doubly transitive. Thus adjacency between distinct blocks depends only on the two labels, not on the blocks. The selected points have distinct labels, again by transversality. The resulting graph on the seven labels (using the cross-block adjacency relation on distinct labels) is a smaller EPPA witness: every original extension induces a permutation of labels preserving this graph. This contradicts minimality.

Therefore C is transitive on the host. A permutation in K fixing one point commutes with the transitive group C, so fixes all points. Hence K is semiregular, and, being transitive on each block, is regular on each block.

### The kernel is central

The local action of the block stabiliser C_B is transitive and centralises the regular action of K on B. The centraliser of a regular permutation group of order m in the symmetric group on m points is itself regular, isomorphic to the opposite group K. Thus C_B induces that entire regular group on B.

The map from C_B to this local group, modulo the local image of Z(K), induces a surjection from P_B: indeed C projects onto P with kernel C intersect K=Z(K). Its image is isomorphic to K/Z(K) up to taking the opposite group. This group has order at most seven. Therefore the simple subgroup of order 25920 in P_B is killed, and K/Z(K) is cyclic (of order at most two). A group with cyclic quotient by its centre is abelian. Hence K is abelian, and Gamma=KC centralises K.

This argument needs no enumeration of the small transitive permutation groups of degree m, and no Schur multiplier calculation.

### Every quotient extension can be lifted on the selected vertices

Consider any partial isomorphism between selected points. Choose a quotient permutation p extending the corresponding block map. It has a lift h in Gamma. If the partial map is nonempty, use the regular kernel K to adjust h to agree with the partial map at one point.

Let g be an actual extension of the partial map in Gamma. Then g^(-1)h fixes each block containing a domain vertex setwise and fixes the chosen domain vertex. Since Gamma centralises the transitive action of K on its block, it fixes that entire block pointwise. Distinct cross-block profiles towards this block then imply that it fixes every other domain block pointwise. Thus h agrees with g at every domain vertex. The empty partial map extends by the identity.

In particular, take p to be a permutation preserving the set of the seven selected blocks, using the frame property of Section 1. The lift h preserves their union and extends the partial map. Thus the induced graph on the union of the seven selected blocks is a smaller EPPA witness of order 7m, contrary to minimality.

This completes the 28-block exclusion.

## 3. Quotient degrees 36 through 39

The catalogue entries at degree 36 have the following additional possibilities.

* The action on plus-type forms of Sp(6,2) is excluded by Section 1.
* The product actions on a 6 by 6 grid have no seven points at constant nonzero Hamming distance, since a clique at distance one lies in a row or column and a clique at distance two has distinct coordinates.
* The two-set actions on nine letters (including the projective-line subgroups) reduce to a star by the earlier argument. Seven pairwise disjoint two-sets are impossible; seven distinct pairwise intersecting ones share a common point, and restricting to blocks containing that point gives a proper smaller witness.
* The remaining seven explicit entries are tested by enumerating their rooted seven-cliques in each self-paired orbital and computing the full setwise stabiliser of each clique. The entries of orders 720,720,1440,25920,51840 admit no such clique. For the two unitary actions of orders 6048 and 12096, the orbital of subdegree 21 has fourteen rooted seven-cliques. Each has stabiliser of order 168, and none admits a single transposition of its seven points. The additional orbital of subdegree 14 has no seven-clique. These actions are excluded by the required twin swap.

At degree 37 only prime-affine and natural actions occur. At degree 38 the nonnatural actions are projective line groups over F37, which cannot realise a nonidentity permutation fixing five points. At degree 39 only natural actions occur. This exhausts the catalogue through degree 39.

Combining this with the preceding exclusions through degree 35 proves the stated result. Coarsening any nontrivial partition with at most 39 blocks to a maximal proper partition leaves at least seven blocks, so the result applies to all such partitions, not just maximal ones.

## 4. Verification

The standalone Python check

    python scripts/seven-symplectic28.py

was run locally with SymPy; all assertions passed. It reconstructs the relation supports and all triple-type assignments, computes the polar radicals, tests the possible dependence kernels, verifies the frame transpositions, and calculates the orders and point stabiliser orbits of the two symplectic permutation actions. The mathematical identification uses the standard orthogonal-group description of their point stabilisers from the preceding note.

The additional degree-36 catalogue tests are appended to

    node scripts/seven-medium-quotients.mjs /path/to/gps1.g

All computational assertions in the extended script passed in a JavaScript runtime against the pinned catalogue content, omitting only the Node file and checksum wrapper. The underlying group-theoretic proof and earlier reductions are separate audit obligations.

The remaining imprimitive regime below 224 now has at least 40 blocks and at most five points per block, with a nonnatural primitive quotient. Non-affine primitive hosts also remain to be treated. No census, data branch, or publication was modified.
