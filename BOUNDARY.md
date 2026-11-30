# The one-third boundary: structural census and induction

This is a companion to [the strict census](CENSUS.md). We study finite
vertex-transitive graphs H with m(H)=|H|/3, where m is the largest
size of an induced graph for which H is an EPPA witness.

The combined target is now |H|/3 <= m(H) < |H|/2. Keep the two
parts distinct, since a boundary construction need not occur in the
strict interval. All counts below are exact for the complete
Holt–Royle data through order 37.

## Census counts

| Order | Exact third | Connected and co-connected | Primitive among these |
|---:|---:|---:|---:|
| 9 | 4 | 4 | 0 |
| 12 | 32 | 30 | 0 |
| 15 | 20 | 20 | 0 |
| 18 | 38 | 30 | 0 |
| 21 | 2 | 2 | 0 |
| 24 | 38 | 30 | 0 |
| 27 | 28 | 20 | 4 |
| 30 | 38 | 28 | 0 |
| 33 | 2 | 2 | 0 |
| 36 | 68 | 46 | 2 |
| Total | 270 | 212 | 6 |

There are exactly 135 complement classes, none self-complementary.
Together with the strict census (40 graphs, 20 complement classes),
this gives 310 graphs or 155 complement classes. The full index scan
covered 2,906,365 graphs. All 270 boundary graph records were
reconstructed, all their maximum selections retained, and
primitivity independently checked. See the [complete structural
boundary data](https://github.com/janhubicka/EPPA-III/tree/eppa-exact-third-census-data)
and [successful scan](https://github.com/janhubicka/EPPA-III/actions/runs/46495467050).
Order 38 cannot contribute to exact equality, since 3 does not divide
38. No inference about orders 39 and above is being made.

Initial disjoint structural census, up to complement:

| Type | Complement classes |
|---|---:|
| Disjoint copies of a connected graph | 29 |
| Uniform twin blow-up (after component reduction) | 18 |
| Generalized three-layer clique cover | 33 |
| Other homogeneous three-layer extension | 2 |
| Other exact relation-table product | 12 |
| Aligned three-point fibres | 4 |
| Twisted three-point fibres | 14 |
| Other three-point fibres | 1 |
| Three blocks, no three-point system (remaining) | 19 |
| Primitive | 3 |
| Total | 135 |

The grouping is a first structural recognition, not a claim that the
38 aligned/twisted/other-three-point/three-block cases are all
sporadic. The relation-table product matches are exact graph
identifications; they alone do not prove an infinite parameter range.

## Generalized three-layer clique covers

Define C3(s,t;X,Y) on triples (l,i,a) with l in {0,1,2}, i in [s],
a in [t]. Inside each layer, the graph is s disjoint cliques K_t.
Between two distinct layers, corresponding cliques (same i) have
connection X, and noncorresponding cliques have connection Y.
The types are 0 (empty), 1 (complete), M (perfect matching on a),
and Mbar (complement of M in the complete bipartite graph).
As in the half-size generalized clique covers, X is one of
0,1,M,Mbar and Y is 0 or 1.

Each layer is a successful selection, regardless of the parameters:
every partial isomorphism extends to an automorphism of sK_t,
and the simultaneous lift to the three layers preserves the cross
connections. The product of these diagonal lifts and all layer
permutations is vertex-transitive. Hence m(H)>=st.

**Theorem.** The following three families have m(H)=st exactly:

- C3(1,t;M,0), t>=4, i.e. K_3 square K_t (the rectangular rook graph).
- C3(s,t;M,1), s,t>=2.
- C3(s,t;Mbar,1), s,t>=2.

These are precisely the 33 irreducible generalized-cover classes
in the finite recognition: nine rectangular rook graphs for
t=4,...,12, and twelve parameter pairs (s,t) for each of the
other two connection types. The reducible templates are counted
under their component/twin reductions instead.

### Proof of exactness

For K_3 square K_t with t>=4, every edge belongs to a maximal
clique of exactly one of the sizes 3,t, and the two types of
edges are inequivalent under automorphisms. A successful selection
therefore cannot have both row edges and column edges. If all its
edges lie in the t-cliques, it meets every 3-clique at most once,
giving size <=t. If all edges lie in the 3-cliques the size is <=3.
The case with no edges obeys either bound. A t-clique is successful.

For the other two families, distinguish the five pair types:

 A: same layer, same clique, distinct coordinates (edge);
 B: distinct layers, same clique index, matching/antimatching edge;
 C: distinct layers, distinct clique indices (edge);
 D: same layer, distinct clique indices (nonedge);
 E: distinct layers, same clique index, remaining nonedge.

The following common-neighbour counts are obtained by separating
the contributions from the two endpoint layers and the third layer.

| Type | X=M | X=Mbar |
|---|---:|---:|
| A | (2s-1)t-2 | (2s+1)t-6 |
| B | (s-1)t+1 | (s+2)t-6 |
| C | st | (s+2)t-4 |
| D | 2(s-2)t+4 | 2st-4 |
| E | (s-1)t+2 | (s+2)t-3 |

The D and E counts are distinct, except when X=M and s=t=2.
Thus the D relation is invariant; its connected components are
exactly the three layers (within each layer D is complete
s-partite with parts of size t). The exceptional parameter
s=t=2 is covered by the exact order-12 census, with m=4.

Let S be a successful selection larger than st. It meets at
least two layers and has a pair within a layer. Two pairs of
the same adjacency type must be in the same ambient orbit.
Hence all within-layer pairs in S have one adjacency type,
and all between-layer pairs have the opposite type.

If the within-layer pairs are edges, each intersection is a
clique of size at most t. For s>=3 this gives |S|<=3t<=st.
For s=2, all occupied intersections must have the same clique
index, because cross-layer nonedges occur only between equal
indices. In the matching case the coordinate sets of those
intersections are pairwise disjoint, giving |S|<=t. In the
antimatching case, every occupied intersection has size one
(the between-layer nonedges are a matching), giving |S|<=3<=2t.

If within-layer pairs are nonedges, each intersection has size
at most s. For t>=3 this gives |S|<=3s<=st. For t=2, every
cross-layer pair in S is an edge of type B or C, and these two
types have distinct common-neighbour counts. If all are of
type C, a clique index cannot be used in two different layers,
so |S|<=s. If all are of type B, every occupied intersection
has the same single clique index, so |S|<=3<=2s. Contradiction.

This proves the upper bounds; the diagonal lift proves the
matching lower bounds. The single parameter exception is an
explicit finite computation, not an unproved assertion about
the rest of the family.

## Component and twin induction at the boundary

Let b=|B|, p=m(B), c=largest successful clique size in B.
For t>=2 the exact formulas from the strict census remain valid:
m(tB)=max(p,tc) for connected B, and m(B[empty_t])=max(p,tc)
for the false-twin-free quotient B. Up to complement, these
cover all disconnected and twin-containing cases.

Consequently equality m(H)=tb/3 is equivalent to

    p <= tb/3,  c <= b/3,  and (3p=tb or 3c=b).

This is the right recursive statement, rather than a list of
individual blow-ups. For t>=4 the first term cannot attain
equality, so the criterion is just c=b/3. For t=3 it is
c<=b/3 and (c=b/3 or B homogeneous). For t=2 it is
p<=2b/3, c<=b/3 and one of these bounds attained.

The existing half-size theorem excludes 2b/3<=p<b:
the triangular case has ratio at most 5/8; double/cover
selections have ratio 1/2; the named sporadics are all in the
checked orders. The full census histogram confirms there
is no nonhomogeneous graph through order 37 with p>=2b/3.
Thus, conditional on that theorem, t=2 requires B
nonhomogeneous and c=b/3. This is an exact inductive criterion,
not an assertion that the boundary clique-base classification
is already known for arbitrary order.

Examples include disjoint copies and independent twin blow-ups
of C6 (t>=2), the complement of C9 (t>=2), and T(6) (t>=2).
For these bases the respective pairs (p,c) are (3,2), (3,3),
and (9,5). Their base clique ratios are all 1/3. The homogeneous
complete multipartite bases also yield the three-copy cases
when c<=b/3; in particular 3R3 and its complement relatives.
The finite report records every actual smaller quotient,
its original graph6 and database link, p,c, and the term(s)
attaining equality.

A useful further profile reduction concerns a successful
clique of size k in a base graph of order 3k. For k>=6,
the full symmetric action on the clique forces the outside
neighbourhood sizes to be 0,1,k-1 or k, since every other
orbit has size at least binom(k,2)>2k. Each singleton or
co-singleton pattern appears with a uniform multiplicity,
and the sum of these two multiplicities is at most two.
The remaining outside vertices have uniform neighbourhoods.
The clique-coclique bound also gives independence number <=3.
Unlike the strict small-base lemma, the equality case
allows two full pattern orbits, and needs further analysis.
This is a finite number of profile forms but not yet a
complete list of all clique bases.

## Block partitions: a lemma for induction

Let S be any successful selection in a vertex-transitive
graph H. Let P be a nontrivial invariant equivalence on H.
Call P active on S if S meets multiple blocks and repeats
at least one block. In particular P is necessarily active
if |S| exceeds both the number and the size of its blocks.

**Lemma.** For an active P, either:
- S induces disjoint cliques, and the restricted P-classes
  are its connected components; or
- the complement of S induces disjoint cliques, and the
  restricted P-classes are the complement's components.

Indeed an edge in one P-class cannot be sent by an ambient
automorphism to an edge between different P-classes, and
the analogous statement holds for nonedges. Because both
within-class and between-class pairs occur in S, the
two types must use disjoint nonempty subsets of {edge,nonedge}.
They therefore each use exactly one type.

If P and Q are both active, their restrictions to S coincide,
with the same orientation. The opposite orientation is
impossible: if two vertices are in a common P-class and a
third is outside it, the complement of the equivalence on
distinct pairs is not transitive. In particular, if P and Q
have discrete meet, they cannot both be active.

For |S|>=n/3, any partition into k blocks of size b with
k,b>=4 must be active. A partition into three blocks
of size n/3 can have S equal to a whole block; a partition
into n/3 blocks of size three can have S a transversal.
For |S|>n/3 both of these exceptions disappear. This precisely
explains why the boundary is important for induction.
It also gives a way to use the lattice of block systems,
rather than choosing an arbitrary single partition.

For a successful S=sK_t, any outside vertex's neighbourhood
profile across its s clique components has orbit size

    (s! / product_j m_j!) * product_i binom(t,k_i)

where k_i are the intersection sizes and m_j their
multiplicities. At the one-third boundary this is at most
2st; strictly above one third it is strictly less than 2st.
Thus the same orbit-counting mechanism as in the half-size
proof admits a larger, but tightly bounded, list of
profiles. Treat equality cases separately in the induction.

## Primitive boundary cases

Up to complementation, the only primitive graphs on the
boundary through order 37 are:

| Graph | n | m(H) |
|---|---:|---:|
| [Hamming H(3,3), distance 1](https://janhubicka.github.io/EPPA-III/?host=Zsee%3F%3F%40%3F%3F%3F_I%3FJ%3FS%3FDJB%3FP%40ca%40ogg%3Fca%3FIG%60BA__KoWIG_GQG_HIGGCEGGOG) | 27 | 9 |
| [Hamming H(3,3), distance 2](https://janhubicka.github.io/EPPA-III/?host=Z%7DvEKiJktdTejQTOHSHAeGJKWTwKVrcqdqWkZ%40irWMhBLRi%40%7CEiEYwi_%7Dki_) | 27 | 9 |
| [Square rook R6](https://janhubicka.github.io/EPPA-III/?host=c~~%7BCEB_%7BFgOOPOHgAy%3F%5EG%60%3FQCGSGWKG%5B%60AGGGQH%3F%60Pc%40BFCO%60GAO_g_gOKW%60AGcCCHAcOGSEWPACa_HAA%60cGOaHIAAC%60PgG%60APR%3F%60AGcj) | 36 | 12 |

These are exact model recognitions. The square-rook formula
proved in the strict note gives R6 exactly 1/3. The ternary
Hamming graphs deserve a separate analysis in higher
dimensions. The finite list is not a theorem that no larger
primitive examples exist.

## Revised structural conjecture and work still needed

After the exact component/twin reductions, there are 88
boundary complement classes: three primitive and 85
imprimitive. Every one of the latter has a block system
with three blocks or blocks of size three. No additional
imprimitive geometry was needed in the entire completed
census. The natural conjecture is that this continues to
hold for all twin-free connected and co-connected graphs
at the boundary. The 33 generalized covers are now proved
infinite families. Further product and twisted-cover
families should be grouped by exact construction, and
their maxima proved uniformly before declaring the
remaining small cases sporadic.

The full finite census, including each graph's original
graph6, exact links, all block systems, intersection
profiles, and matching/antimatching holonomy, is
available on the separate boundary data branch. The
family-refinement analysis tests three-coordinate equality
models for the repeated order 18/24/30/36 patterns; exact
recognition there is distinct from a parameter theorem.
