# Structural proofs of the Clebsch and Schläfli obstacle criteria

28 November 2026. Paper-level proof, independent of the exhaustive EPPA
search; not yet a Lean kernel-checked proof. The labellings are those of
`EPPAIII/Primitive/ClebschSchlafliModels.lean`.
The result applies to every actual induced selection, with no half-order
hypothesis. No assumption about the order or completeness of a previously
computed automorphism group is needed.

## 1. A shared elementary lemma

**Incidence-profile lemma.** Let $(P_i)_{i\in I}$ and $(Q_i)_{i\in I}$
be two indexed families of subsets of a common finite coordinate set
$\Omega$, each member of size one or two. Suppose their corresponding
intersection sizes agree for index sets of size at most three. Then
some permutation of $\Omega$ sends each $P_i$ to $Q_i$.

Indeed, consider an intersection of at least four members. If it
contains a singleton member, its size is zero or one and is determined
by the pairwise intersections with that singleton. Otherwise all
members are two-sets. If they are all equal, the intersection has size
two (and the same holds in the other family). If not, select two
distinct members. Their intersection has size zero or one. In the
latter case its unique element belongs to every other member exactly
when each triple containing the chosen two has nonempty intersection.
Thus all intersection sizes agree. By inclusion-exclusion, for each
$J\subseteq I$ the number of coordinates whose exact membership profile
is $J$ agrees in the two families. Bijections between matching profile
classes combine to the required permutation.

This last step is already available in Lean as
`EPPAIII.Primitive.exists_perm_of_intersection_card_eq`.
For both applications below the two-set members are distinct; repeated
singleton members cause no problem.

We also use the elementary observation that three distinct pairwise
intersecting two-sets either share one point (a star) or are the three
pairs of a three-set (a triangle). A triangle has no fourth distinct
two-set intersecting all three. Any pairwise intersecting family of at
least four distinct two-sets is a star.

## 2. The Clebsch graph

**Theorem.** The Clebsch graph is an EPPA witness for an induced
selection if and only if it contains no induced $K_2\sqcup 3K_1$.

### 2.1. The partial-isomorphism criterion

Use the Cayley graph of $W=\mathbb F_2^4$ with connection set
$D=\{d_1,d_2,d_3,d_4,d_5\}$, where $d_1,\ldots,d_4$ is a basis and
$d_5=d_1+\cdots+d_4$. The only nonempty dependence among distinct
members of $D$ is the sum of all five. Translations and arbitrary
permutations of $D$ give graph automorphisms. Every nonzero vertex has
a unique label which is a singleton or a two-set of elements of $D$,
namely the sum of those elements. (There are $5+10=15$ such labels,
all different by the dependence property.)

After translating an anchor vertex of a partial isomorphism and its
image to zero, the correspondence preserves label size: the neighbours
of zero are precisely the singleton labels. Two distinct singleton
labels are nonadjacent. A singleton and a two-set are adjacent exactly
when the singleton belongs to the two-set; two distinct two-sets are
adjacent exactly when they are disjoint. These rules follow by taking
the symmetric difference of labels and, if necessary, replacing a
subset of the five-element set by its complement.

Thus the partial isomorphism preserves the sizes and the pairwise
intersection sizes of the labels. The only triple intersection not
already determined by these data is that of three distinct pairwise
intersecting two-sets. Such a triple, together with zero, is an
independent four-set. A common neighbour of those four vertices must
be a singleton label belonging to all three two-sets. It exists
exactly in the star case, and not in the triangle case.

Consequently a selected graph has EPPA precisely when all its independent
four-sets have the same common-neighbour-existence status (including
the case of no independent four-set). Necessity: any bijection between
two independent four-sets is a partial isomorphism, and an ambient
automorphism preserves the existence of a common neighbour. Sufficiency:
given a nonempty partial isomorphism, choose an anchor and translate
its image as above. By the uniform status hypothesis the triple
intersection data of the labels are also preserved. The incidence-profile
lemma supplies a permutation of the five connection vectors, hence a
linear graph automorphism fixing zero which extends the normalized
correspondence. Undo the translations. The empty map extends by the
identity.

### 2.2. Translating the criterion into the forbidden graph

For an independent four-set $P$, its vector sum is zero in the
no-common-neighbour case and is one of the connection vectors in the
common-neighbour case. To see this, translate one vertex to zero
(translation does not change a four-term sum). The other three labels
are respectively a triangle or a star of pairs. Their sum is respectively
zero or the sum of four distinct connection vectors, which is the fifth.

Suppose an induced $K_2\sqcup 3K_1$ is selected, with edge $xy$ and
isolates $u,v,w$. The two independent four-sets $\{x,u,v,w\}$ and
$\{y,u,v,w\}$ have sums differing by $x+y\in D$. Both sums cannot be zero,
and they cannot both be in $D$, since no sum of two members of $D$ is
in $D$. Therefore their common-neighbour statuses differ, so EPPA fails.

Conversely suppose a selection has no such induced graph. If it contains
no independent four-set without a common neighbour, its status is
already uniform. Otherwise translate and permute connection vectors
so that it contains
\[
 P=\{0,d_1+d_2,d_1+d_3,d_2+d_3\}.
\]
This is a two-dimensional subspace. The four cosets are
$P$, $P+d_1$, $P+d_4$, $P+d_5$: they are distinct by the sole dependence
among the connection vectors. Every vertex in $P+d_1$ has three
neighbours in $P$ (translation by each of $d_1,d_2,d_3$); every vertex
in either of the last two cosets has exactly one neighbour in $P$.
A vertex of the latter kind together with $P$ would induce the
forbidden edge and three isolates. Hence the entire selection lies
in $P\cup(P+d_1)$.

Both cosets in that union are independent, and their cross graph is
$K_{4,4}$ minus a perfect matching. An independent four-set in this
union must therefore be one whole coset. Each such coset has vector sum
zero, hence no common neighbour. Again the status is uniform. Section
2.1 now gives EPPA, proving the theorem.

## 3. The Schläfli graph

Write its double-six model as
\[
 a_1,\ldots,a_6,\quad b_1,\ldots,b_6,\quad c_{ij}\ (1\leq i<j\leq6).
\]
The $a$'s form a clique and so do the $b$'s; $a_i$ is adjacent to $b_j$
exactly when $i=j$. A vertex $c_{ij}$ is adjacent to $a_k$ and $b_k$
exactly when $k\notin\{i,j\}$. Two distinct $c$-vertices are adjacent
exactly when their index pairs intersect. This is precisely the
27-vertex model used in the existing Lean file. Write $c_{ij}=c_{ji}$.

Call a five-clique **extendable** if it lies in a six-clique of the
host and **nonextendable** otherwise.

Define the ten-vertex graph $X$ as two disjoint five-cliques
$\{u_1,u_2,u_3,u_4,u_5\}$ and $\{v_1,v_2,v_3,v_4,w\}$, with just
the following six cross edges:
\[
 u_i v_i,\quad u_i w\qquad (i=1,2,3).
\]
In the double-six labelling one representative of $X$ is
$\{a_1,a_2,a_3,a_4,a_5,b_1,b_2,b_3,b_6,c_{45}\}$.
With the zero-based ordering used in Lean this is the subset
$\{0,1,2,3,4,6,7,8,11,24\}$, mask 16779743, which is precisely
the ten-point obstruction from the independent regression.
The manuscript figure itself has not yet been compared to this mask.

**Theorem.** The Schläfli graph is an EPPA witness for an induced
selection if and only if it contains neither $K_6-e$ nor $X$.

### 3.1. A local coordinate model and its symmetries

Fix $p=a_6$ and put $\Omega=\{1,\ldots,5\}$.
The sixteen neighbours of $p$ are represented by the even subsets
of $\Omega$ as follows:
\[
 b_6\longleftrightarrow\varnothing,\qquad
 a_i\longleftrightarrow\Omega\setminus\{i\},\qquad
 c_{ij}\longleftrightarrow\{i,j\}\quad(i,j\in\Omega).
\]
The ten nonneighbours other than $p$ are the signed coordinates
$(i,0)=b_i$, $(i,1)=c_{i6}$ for $i\in\Omega$.

Directly from the double-six adjacency rules:
- two distinct even subsets are adjacent iff their symmetric difference
  has size two;
- two signed coordinates are adjacent iff their coordinate indices
  differ;
- a signed coordinate $(i,\epsilon)$ is adjacent to an even subset $E$
  iff $\mathbf 1_{i\in E}=\epsilon$.

For the first rule, the empty subset is adjacent exactly to the
two-subsets; two distinct four-subsets have symmetric difference of
size two; a two-subset and a four-subset $\Omega\setminus\{i\}$ have
symmetric difference of size two iff the pair omits $i$; two distinct
two-subsets have symmetric difference of size two iff they intersect.
For the second rule the two labels of one coordinate are nonadjacent,
and every combination of labels of different coordinates is adjacent.
For the third, adjacency to $b_i$ means that the even subset omits
$i$ (check the empty, two-element and four-element labels); adjacency
to $c_{i6}$ means that it contains $i$.

Every permutation $\pi$ of $\Omega$, followed by symmetric difference
with a fixed even subset $F$ on the even-subset vertices, is an
automorphism fixing $p$ if it sends signed coordinates by
\[
 (i,\epsilon)\longmapsto
 (\pi(i),\epsilon+\mathbf 1_{\pi(i)\in F}\pmod 2).
\]
All three displayed adjacency rules are preserved. These explicit
automorphisms act transitively on the neighbours of $p$ and on its
nonneighbours other than $p$. Global permutations of the six indices
and interchange of the $a$ and $b$ sides are also automorphisms.
In particular, the orbit of $p$ contains $a_1$ and $b_1$; the
two local transitivity assertions show that it contains every
vertex. Thus the displayed automorphisms suffice for vertex
transitivity and transitivity on ordered adjacent pairs. We do not
need to prove they exhaust the full automorphism group.

### 3.2. The partial-isomorphism criterion

A selected graph has EPPA precisely when its five-cliques have
uniform extendability status.

Necessity follows from the ambient invariance of the existence of a
common neighbour of a clique.

For sufficiency, take a partial isomorphism. If the domain is empty,
use the identity. If the domain is nonempty and independent, normalize
its first vertex and the image to $p$. All other domain vertices are
signed coordinates; independence requires the same index, so there
are at most two, and if there are two their signs differ. An appropriate
coordinate permutation and even sign change matches their images
(one unused coordinate can correct parity). This gives an extension.

Otherwise choose an ordered adjacent pair in its domain. By the
preceding transitivity, normalize that pair and its image to
$(p,q)=(a_6,b_6)$, i.e., the anchor and the empty even subset.
All remaining vertices are described by labelled subsets of $\Omega$
of size one or two, with a type and, where applicable, a sign:
- adjacent to both $p,q$: a two-subset;
- adjacent to $p$ but not $q$: a four-subset, represented by its
  missing singleton;
- not adjacent to $p$: a signed coordinate, represented by its index
  singleton, with sign determined by adjacency to $q$ (sign zero
  exactly when adjacent).

These types and signs are preserved by the partial isomorphism.
Corresponding pairwise intersection sizes of the representing
subsets are preserved, for the following reasons. Distinct
two-subsets intersect exactly when adjacent. Two four-subsets have
distinct missing singletons. For two signed coordinates, index
equality is precisely nonadjacency for distinct vertices. A two-subset
and a missing singleton are adjacent iff the pair omits the missing
coordinate. A two-subset and a signed singleton are adjacent iff
membership agrees with the sign. A missing singleton and a signed
singleton are adjacent iff membership in the *four*-subset agrees
with the sign, which determines whether their coordinate indices
agree. All these tests are unaffected by normalization.

The only additional intersection information needed is the focus
type of three distinct pairwise intersecting two-subsets. Such
a triple, together with $p,q$, forms a five-clique. A sixth vertex
adjacent to $p,q$ must also be a two-subset. If the three two-subsets
are a star, the fourth pair through their centre extends the
clique, using the remaining coordinate; it is the unique such pair.
If they are a triangle, no fourth pair works. Thus the uniform
extendability hypothesis ensures preservation of the triple
intersection data. The incidence-profile lemma gives a permutation
of $\Omega$ matching all the representative sets. Since the
types and signs agree, the automorphism of the preceding section
with that permutation and $F=\varnothing$ extends the normalized
partial isomorphism. Undo the normalization.

This proves the asserted criterion. It also establishes that
every extendable five-clique has a unique extension to a six-clique,
and all six-cliques are in a single automorphism orbit: normalize an
ordered adjacent pair in a six-clique to $p,q$, then the remaining
four two-subsets are a four-edge star, and coordinate permutations
are transitive on these.

### 3.3. Each forbidden graph has mixed extendability

For an induced $K_6-e$, choose two vertices in the common
four-clique of its two five-cliques and normalize them to $p,q$.
The remaining four vertices are two-subsets whose intersection
graph is a diamond. Two intersecting pairs $\{i,j\},\{i,k\}$
correspond to the common edge of the two triangles of this diamond.
A third pair adjacent to both either contains $i$ or is exactly
$\{j,k\}$. The two possible third pairs are nonadjacent in the
diamond. They cannot both contain $i$, and cannot both equal
$\{j,k\}$. Hence one triangle is a star and the other is a triangle
of pairs. The two five-cliques consequently have different
extendability status.

For any induced copy of $X$, normalize $u_1,u_2$ to $p,q$.
The remaining $u_3,u_4,u_5$ are three pairwise intersecting two-subsets.
The vertex $w$ is adjacent to $u_1,u_2,u_3$ but to neither $u_4$
nor $u_5$. Thus its two-subset must meet that of $u_3$ and be
disjoint from those of $u_4,u_5$. This is impossible if the
three $u$-pairs form a triangle: the union of the last two
contains the first. So the $u$-clique is extendable.

By six-clique transitivity and permutation of the six indices,
we may now assume $u_i=a_i$ for $1\leq i\leq5$ (the unique sixth
is $a_6$). The prescribed cross-adjacency patterns uniquely
determine the other five vertices:
\[
 v_1=b_1,\quad v_2=b_2,\quad v_3=b_3,\quad v_4=b_6,\quad w=c_{45}.
\]
Indeed $a_6$ is adjacent to all five, each $b_i$ for $i\leq5$
to just $a_i$, $b_6$ to none, each $c_{i6}$ to four, and
each $c_{ij}$ for $i,j\leq5$ to precisely the three indices
outside $\{i,j\}$. The clique on the four $b$'s and $c_{45}$
has no common neighbour: an $a$ cannot meet all four $b$'s,
the two remaining $b$'s miss $c_{45}$, and the only $c$-vertex
adjacent to all four $b$'s is $c_{45}$ itself. Thus it is
nonextendable. This argument proves failure for *every induced
embedding* of the abstract graph $X$, not merely for the displayed
labelled embedding.

### 3.4. Mixed extendability forces a forbidden graph

Suppose a selected graph contains an extendable five-clique and
a nonextendable five-clique $T$, but no induced $K_6-e$.
Normalize the first clique to $A=\{a_1,\ldots,a_5\}$.
No $c_{i6}$ with $i\leq5$ can be selected, since that vertex
has exactly four neighbours in $A$, giving an induced $K_6-e$.
Hence all selected $c$-vertices have indices in $\Omega$.

Let $r$ be the number of $c$-vertices in $T$. Their index pairs
are pairwise intersecting. Every $a_i$ or $b_i$ in $T$ has its
index outside the union of the pairs. If at least three vertices
of $T$ are $a$'s or $b$'s, they must all be of the same side,
since an $a$ and a $b$ of different indices are nonadjacent.

- $r=0$: the five same-side vertices extend to the sixth.
- $r=1$: the four same-side indices are exactly the complement
  in $\{1,\ldots,6\}$ of the selected pair $\{i,j\}\subseteq\Omega$.
  If the side is $a$, then $a_i\in A$ has precisely four
  neighbours in $T$, giving an induced $K_6-e$. If the side is
  $b$, the four $b$'s comprise $b_6$ and the three $b$'s with
  indices in $\Omega\setminus\{i,j\}$. Their union with
  $c_{ij}$ and $A$ induces exactly $X$.
- $r=2$: the two pairs intersect in one point and their union
  has three indices. The three same-side vertices have precisely
  the complementary indices. Adding the pair joining the two
  noncommon endpoints extends $T$, a contradiction.
- $r=3$: if the pairs form a triangle, their union has three
  indices, leaving three outside. If the remaining two vertices
  of $T$ are on the same side, add the third available index on
  that side to extend $T$. If on opposite sides, they must be
  $a_k,b_k$ for the same index $k$ outside the triangle. Choose
  $s\in\Omega$ outside the triangle and distinct from $k$
  (at least one exists). Then $a_s\in A$ is adjacent to the
  three $c$'s and to $a_k$, but not $b_k$, giving $K_6-e$.
  If the pairs form a star instead, their union has four
  indices, all in $\Omega$. The unused indices are $k$ and $6$
  with $k\in\Omega$. If the remaining two vertices are
  $a_j,b_j$ for one unused index $j$, add the fourth pair
  through the centre using the other unused index to extend $T$.
  Otherwise they are $a_k,a_6$ or $b_k,b_6$. In the first case
  choose any leaf $s$ of the star: $a_s\in A$ meets the two
  $a$'s and precisely two of the three $c$'s, giving $K_6-e$.
  In the second case $a_k\in A$ meets all three $c$'s and $b_k$
  but not $b_6$, also giving $K_6-e$.
- $r=4$: the pairs form a star on all five indices of $\Omega$.
  The remaining vertex must be $a_6$ or $b_6$. Adding the
  other extends $T$.
- $r=5$: impossible, since a pairwise intersecting family of five
  distinct pairs on five indices would have to be a star, which
  has at most four pairs.

Only the $b$-side subcase of $r=1$ is possible without an induced
$K_6-e$, and that subcase gives $X$.

Together with Sections 3.2 and 3.3 this proves the Schläfli
criterion. No enumeration of induced subgraphs or automorphisms
is involved in the proof.

## 4. Formalization route and source boundary

Both proofs reduce the extension step to the same existing
intersection-profile permutation theorem. The necessary new Lean
infrastructure is a small-set intersection lemma, the explicit
coordinate models and their automorphisms, and elementary
classification of intersecting pairs. The Clebsch coset argument
and the Schläfli mixed-five-clique argument give complete
non-extension/extension proofs, without orbit certificates over
all selections. Small finite computations may still be convenient
to verify coordinate formulae and model equivalences, but the
mathematical argument does not depend on them.

The second Schläfli obstruction is identified with the independently
computed labelled ten-point representative. Compare it with the
actual manuscript figure before replacing that figure by a
textual definition or upgrading the manuscript marker. The complete criteria have now passed the Lean build, named axiom audit
and independent regression checks in run 46182993591 at
`a039e6eefc5cce4d4f344bc4af197cbeedf1816e`. The Lean implementation uses
small local finite decisions while the English argument remains structural.
The paper remains unchanged.
