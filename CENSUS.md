# A census of vertex-transitive graphs with size ratio strictly between one third and one half

## Statement and status

For a finite vertex-transitive graph H, let m(H) be the largest size of an
induced graph G for which H is an EPPA witness; let c(H) be the largest
size of such a G which is a clique. Complementation preserves m. We study

    3 m(H) > |H| > 2 m(H).

This is a census of ambient graphs, not of all successful embedded pairs.
In particular, a graph with a successful half-sized selection is excluded.

**Conjectured census (up to complementation).** Four infinite families:

1. t disjoint copies of C5, t >= 3;
2. C5 with every vertex replaced by t independent twins, t >= 3;
3. t disjoint copies of T(5), t >= 2;
4. T(5) with every vertex replaced by t independent twins, t >= 2.

Here T(5) = L(K5), the complement of Petersen. All have m(H)/|H| = 2/5.
Six remaining (currently candidate exceptional) graphs are listed below.
The four families are proved to exhaust the disconnected, co-disconnected
and twin-containing cases, using Theorem 1.2 of the half-size manuscript
and an explicitly identified small computational check. The assertion
that the remaining six graphs exhaust all twin-free connected and
co-connected cases is conjectural.

## Exact computational evidence

All 2,906,365 graphs from the complete Holt–Royle census of orders 1–37
were screened against the verified maximal-selection indexes. The original
graph records of every positive case were reconstructed and the maximum
size, regular degree, primitivity and complementary partners checked.
All 131,072 completed order-38 graphs at pass 1 were independently scanned;
the partial checkpoint gives no positive cases, but cannot exclude new
ones in the remaining order-38 graphs.

- Complete-order positives: 40 graphs, or 20 complement classes.
- Connected and co-connected: 26 graphs, or 13 complement classes.
- Four primitive and two other imprimitive twin-free complement classes.
- Seven disjoint-copy and seven twin-blow-up complement classes.
- Exactly one-third: 270 graphs (not classified here).
- The large orders 32 and 34 give no strict positives; order 36 gives two.

The exact finite census includes all orders 1–37. This is not a probabilistic
sample, and does not depend on the availability of the obstacle or
Theorem 1.2 annotation sidecars. Order 38 is explicitly incomplete.

| Order with a positive | Graphs | Both connected | Primitive among these |
|---:|---:|---:|---:|
| 7 | 2 | 2 | 2 |
| 8 | 2 | 2 | 0 |
| 14 | 2 | 2 | 0 |
| 15 | 4 | 2 | 0 |
| 20 | 8 | 4 | 0 |
| 25 | 6 | 4 | 2 |
| 30 | 8 | 4 | 0 |
| 35 | 6 | 4 | 2 |
| 36 | 2 | 2 | 2 |

## Exceptional core census

Each link opens the original labelled graph in the public explorer. The
complement is equally an EPPA witness for the complementary induced graph.
The graph6 strings below are the original source labellings, not canonical
names invented for this note.

| Graph H | n | Degree | m(H) | Maximum G | Group action |
|---|---:|---:|---:|---|---|
| [Cycle C7](https://janhubicka.github.io/EPPA-III/?host=FCp%60_) ([complement](https://janhubicka.github.io/EPPA-III/?host=FUzro)) | 7 | 2 | 3 | P3 or K2 + K1 | primitive |
| [Cycle C8](https://janhubicka.github.io/EPPA-III/?host=G%3Fqa%60_) ([complement](https://janhubicka.github.io/EPPA-III/?host=GUzvrw)) | 8 | 2 | 3 | P3 | imprimitive |
| [Fano nonincidence graph](https://janhubicka.github.io/EPPA-III/?host=Ms_%3F%3F%40eTPeHWJOF_%3F) ([complement](https://janhubicka.github.io/EPPA-III/?host=M~~~~ATayrg~K~J%5E_)) | 14 | 4 | 5 | K1,4 | imprimitive |
| [Rook graph R5](https://janhubicka.github.io/EPPA-III/?host=X~%7DCKMFPACgJONHCAaGWbGaO%60DH%40EWcPOIGXCPHO%60DE%60GaeAGcj) ([complement](https://janhubicka.github.io/EPPA-III/?host=X~zUUNrzU%7BVwkvjZRudLve%5Dxe~ir~bez%7Clm%7DVlvb%7DFrf~bMN%7Dxb)) | 25 | 8 | 11 | R3 + 2K1 | primitive |
| [Skew-line graph of PG(3,2)](https://janhubicka.github.io/EPPA-III/?host=b~~EMMcglBqcbHcdQHkSeaQlaUjA%5DjHB%7CS%5BXQjLARiShb%5BNSirKS%5Bkie%5BbN%40%5BYTSJTLKSjb%60FxkTcj%60ieW%5CSZ%5DEccFkJQSgzQecR_) ([complement](https://janhubicka.github.io/EPPA-III/?host=b~~~~B%60w%5EBrKeXeFrB%7BNK%60xeEX%7BKryiihTQjTJQyhTjhYe%5BQsrXQjJFhTYRxeYehKqjIsqtLRXdddXxYXiYolJIqxJLIlPxXeiTN_)) | 35 | 16 | 16 | R4 | primitive |
| [Nonisotropic orthogonal polar graph NO^-(6,2)](https://janhubicka.github.io/EPPA-III/?host=c~rMEEih%5CSSheUdhrKckpYi%40dSJTOBIgDXAeT_UYqDQIoIpKHXhKEeUeBQs%60%60JQpBKrKoKKrNGF%60f%60wE%5DWX%7BKrBKoBBNKKGF%60w%5D%40_Xw%5DWF) ([complement](https://janhubicka.github.io/EPPA-III/?host=c~~fMjRrUTw%3FlRkltetUZg%5EA%5Bl%5Bul%5BkxqNfH%5CRfRdjUleleYrejW%5E%7D%3FJdslYuifjTfpppNcuxHyazVXtTVi%7Bv_~FwJerm%5CGrvb%7BX_~%5DruW)) | 36 | 15 | 16 | Clebsch graph | primitive |

Exact graph6 representatives (in the same order):

```text
FCp`_
G?qa`_
Ms_??@eTPeHWJOF_?
X~}CKMFPACgJONHCAaGWbGaO`DH@EWcPOIGXCPHO`DE`GaeAGcj
b~~EMMcglBqcbHcdQHkSeaQlaUjA]jHB|S[XQjLARiShb[NSirKS[kie[bN@[YTSJTLKSjb`FxkTcj`ieW\SZ]EccFkJQSgzQecR_
c~rMEEih\SSheUdhrKckpYi@dSJTOBIgDXAeT_UYqDQIoIpKHXhKEeUeBQs``JQpBKrKoKKrNGF`f`wE]WX{KrBKoBBNKKGF`w]@_Xw]WF
```

The order-35 and order-36 identifications were independently verified
against explicit models, as were the named largest induced selections.
The 35-vertex graph has SRG parameters (35,16,6,8); the 36-vertex graph has
parameters (36,15,6,6). Their identity is not inferred just from the
parameters.

## Proof of the four reducible families

### Component and twin reduction

If B is connected and t >= 2, then

    m(tB) = max(m(B), t c(B)).

Indeed, a successful selection either lies within one component or meets
two or more components. In the latter case each intersection with a
component must be a clique: a nonedge within a component cannot be
mapped to a nonedge between components. Each occupied clique must be
successful in B, since a partial automorphism of it must extend within
its component. Conversely choose a largest successful clique in every
component, all in corresponding positions. Any partial automorphism of
the resulting disjoint union of cliques sends its occupied clique
components injectively to other components; extend this permutation of
components and extend the individual maps within their copies of B.

If B has no false twins, the false-twin equivalence classes of the
independent blow-up B[empty_t] are exactly the fibres, and

    m(B[empty_t]) = max(m(B), t c(B)).

A transversal of fibres is successful precisely when its image in B is
successful. If a selection repeats a fibre, it cannot contain a nonedge
between two distinct fibres (the two nonedge orbits would conflict).
Thus its support must be a clique in B and that clique must be
successful. Conversely, fill all fibres over a largest successful
clique: any partial isomorphism respects the fibre classes, and its
partial injection of base vertices extends in B. Permutations inside
fibres complete the extension.

Vertex-transitivity makes all connected components isomorphic and all
maximal twin classes equally large. True twins reduce to false twins
on taking the complement. This deals with every disconnected,
co-disconnected or twin-containing vertex-transitive graph.

### Large symmetric cliques have a small strict-ratio base

**Lemma.** If B is vertex-transitive and 1/3 < c(B)/|B| < 1/2,
then c(B) <= 4 and |B| <= 11.

Proof. Write s=c(B), n=|B|. The clique-coclique bound for a
vertex-transitive graph gives alpha(B) s <= n: average the intersection
of an independent set with the translates of an s-clique. Thus alpha(B)
<= 2 and X=overline(B) is triangle-free. Let S be a successful independent
set of size s in X. Its setwise stabilizer induces the full symmetric
group on S. Assume s >= 5.

Since n-s < 2s and binom(s,2) >= 2s, every vertex outside S has
0, 1, s-1 or s neighbours in S. Furthermore, the singleton-neighbour
and co-singleton-neighbour patterns cannot both occur, nor can either
have multiplicity greater than one: each pattern contributes at least s
vertices.

If there are no singleton or co-singleton patterns, S is contained in
a false-twin class. All false-twin classes have the same size, so there
are at most two classes. X is empty or complete bipartite, and in
either case a successful independent set of size at least n/2 exists.

Otherwise let T be the s vertices corresponding to the singleton (or
co-singleton) patterns, indexed by S. Let U be the b vertices adjacent
to all of S, and Z the vertices adjacent to none of S. We have
b+|Z| < s. The full symmetric action on S also permutes T as S_s.
Every vertex of Z has all or none of T as neighbours: a nonconstant
neighbourhood in T has orbit size at least s, while |Z| < s.
Write W for those vertices of Z complete to T. The set T is independent:
in the singleton case its induced graph is either empty or complete by
the full symmetric action, and in the co-singleton case any two of its
vertices have a common neighbour in S. Triangle-freeness also excludes
edges within U and between U and T. Comparing regular degrees of vertices
in S and T gives |W|=b.

For the singleton case the regular degree is 1+b. If b>0, a vertex
of U has at least s neighbours, giving b>=s-1, impossible since
b+|Z|>=2b and b+|Z|<s. Thus b=0 and X is a disjoint union of edges.
The maximum independent transversal is successful and has size n/2.

For the co-singleton case the regular degree is s-1+b. A vertex in
Z\W has no neighbours in S or T and degree at most b+|Z|-1 < s-1,
impossible. Hence Z=W and |Z|=b. The graph is bipartite with parts
S union W and T union U, both of size s+b. Its degree is s+b-1,
so it is a crown graph (a complete bipartite graph minus a perfect
matching). The diagonal symmetric group acts fully on a side; that
side is a successful independent set of size n/2.

All cases contradict s<n/2 and the maximality of S. This proves s<=4;
then n<3s<=12. End of proof.

A separate exact check of the 77 vertex-transitive graphs of orders
1–11 gives only these bases for 1/3<c(B)/|B|<1/2:

- C5, m=5, c=2 (self-complementary);
- T(5), m=6, c=4.

In this check c is computed as the largest clique in any of the
complete maximal EPPA selections, not just the largest maximal
selection that itself happens to be a clique. See clique-core-audit.json
for the exact source revision and results. The lemma and this finite
check establish the base-graph classification in arbitrary order.

### The two-copy issue and the half-size theorem

For t>=3 the term m(B)/(t|B|) is at most 1/3, so the strict band
forces 1/3<c(B)/|B|<1/2. For t=2 there is one apparent extra
possibility: 2|B|/3 < m(B) < |B|.

The existing half-size Theorem 1.2 eliminates this possibility.
Apply it to a largest successful selection. Its triangular-graph
case is bounded by floor(q^2/4) out of q(q-1)/2 vertices for q>=5,
a ratio at most 5/8. The doubles and covers in Case 3 have ratio
exactly 1/2 for the classified pair. The eleven named exceptional
graphs have order at most 27, and the complete census histogram
through 37 contains no nonhomogeneous graph with ratio >2/3.
Thus a vertex-transitive graph with m(B)>2|B|/3 is homogeneous,
so m(B)=|B|. (This consequence uses the manuscript theorem and
the finite exact audit; it is not an independent proof of Theorem 1.2.)

Consequently the four stated families exhaust all reducible cases.
For C5 the parameter t=2 gives a half-size selection, so it is
excluded. T(5) has m=6 and c=4, and t=2 is already in the strict
band. For every listed parameter the maximum is 2/5 of the order.

## Exact bounds for two familiar families

### Cycles

For n>=6, m(C_n)=3. A consecutive three-vertex path is successful:
dihedral symmetry extends all singleton maps, pair maps of either
adjacency type, and reversal of the whole path.

In any successful set, nonadjacent pairs have a common cyclic distance
d, because distance is invariant under ambient automorphisms. A
four-vertex successful set cannot contain a consecutive three-vertex
path: d would be 2, and no fourth vertex in a cycle of length >=6 is
at distance at most 2 from all three. If there is no such path, an
isolated vertex in the induced graph would have three nonneighbours
at a common distance, impossible. The only remaining induced form is
2K2. The two endpoints of one edge would need to be equidistant from
both endpoints of the other edge, which is impossible on a cycle of
length at least 6. Heredity excludes all larger successful selections.
Only C7 and C8 belong to the strict interval; C9 is on the boundary.

### Square rook graphs

**Proposition.** For q>=3,

    m(R_q) = max(2q, q+6).

Regard R_q as the line graph of K_{q,q}. A selected induced subgraph
is the line graph of a bipartite subgraph F. The automorphisms of
R_q are permutations of the rows and columns, with a possible global
interchange of the two parts. Two vertex-disjoint wedges (two-edge
paths) in F induce 2K2 in the line graph. Whether their middle
vertices lie on the same side or on opposite sides is invariant.
A successful selection cannot contain both types.

If F has no opposite-side pair of disjoint wedges, at least one side
has maximum degree <=2: a vertex of degree >=3 on each side permits
choosing two neighbours on the other side avoiding the other middle
vertex. Hence |E(F)|<=2q.

Otherwise there are no same-side disjoint wedges. For two degree>=2
vertices on the same side, the union of their neighbourhoods has
size <=3 (otherwise choose disjoint two-element neighbourhood subsets).
If some degree is >=4, all other vertices on that side have degree
<=1, giving |E(F)|<=2q-1. We may assume all degrees <=3, and that
there is a degree-three vertex on each side, since otherwise the
2q bound holds. Choose a degree-three row. Every row of degree>=2
has all its neighbours among the three columns of that row. There
cannot be four such rows: they would contribute at least nine edges,
forcing exactly nine and all three columns to have degree three.
The neighbourhoods of those columns would then have to be identical
(each pair has union of size <=3), contradicting the presence of four
rows. Thus there are at most three rows of degree>=2, yielding
|E(F)|<=q+6.

For the lower bound select the line graph of K_{2,q}, and the line
graph of K_{3,3} together with q-3 independent root edges outside it.
Here is the extension argument. An isomorphism of nontrivial connected
line-graph components of bipartite graphs lifts to an isomorphism of
their root components, either preserving or interchanging the sides.
This is the triangle-free form of line-graph reconstruction (nontrivial
maximal cliques are vertex stars; an isolated line-graph vertex is
an isolated root edge). For K_{2,q}, if there are two nontrivial
root components, both are stars centred on distinct left vertices;
thus the orientation choice is consistent across all components.
With only one nontrivial component there is just one choice to make.
For K_{3,3}, two nontrivial disjoint root components must each be a
two-edge wedge, with opposite orientations, since each component
uses at least three vertices. The same holds in the image. More than
two such components are impossible. Extra isolated root edges impose
no orientation constraint. Thus the two selections are successful:
choose the common orientation, extend the partial row and column
bijections to permutations, and obtain an automorphism of R_q.
Their sizes are 2q and 9+q-3=q+6, respectively.

This proves the formula. In particular R5 is the only member of
the square rook family in the strict interval; R6 is exactly on
the one-third boundary, and q>=7 is below it.

## The 35/36 pair: a two-graph connection

Let V=F2^6 with quadratic form

    Q(x) = x0*x1 + x2*x3 + x4*x5 + x4 + x5.

The graph on the 36 vectors satisfying Q(x)=1, with x~y iff
Q(x+y)=0 for distinct x,y, is NO^-(6,2). This explicit graph was
checked isomorphic to the new order-36 positive.

Choose a singular nonzero vector e in a hyperbolic plane <e,f> and let
W be its orthogonal complement (dimension four, minus type).
The nonsingular vertices of the form

    f + w + (1+Q_W(w)) e,    w in W,

induce the affine polar graph on 16 vertices with adjacency
Q_W(w+w')=0. This is the Clebsch graph. The census certifies this particular marked Clebsch slice as EPPA
and maximum: an independently checked exact isomorphism maps the
recorded selection onto the slice. The explicit vertex map is stored
in quadratic-slice-certificate.json. The affine-polar identification
alone is not a proof of EPPA in arbitrary dimension.

The Seidel matrix J-I-2A of the 36-vertex graph has two eigenvalues
5 and -7, so this is a regular two-graph. Switching with respect
to the neighbourhood of a vertex isolates it. Deleting that vertex
gives a degree-18 graph on 35 vertices; its complement is isomorphic
to the skew-line graph on the 35 lines of PG(3,2). An exact
alternative model of the latter is the graph on unordered 4+4
partitions of an eight-element set, adjacent when their blocks meet
in an odd number of points.

For the actual unique maximum-selection orbit in the 36-vertex
graph, every outside vertex has eight neighbours in the 16-vertex
Clebsch selection. For each of its twenty outside vertices, the
same switch-and-complement operation on the selection gives the
4x4 rook graph. All twenty identities were independently checked.
The relationship between EPPA in the two ambient graphs still
deserves a direct conceptual proof.

## Completeness assessment

The finite census is exhaustive through order 37. The reductions
above establish the reducible part in all orders, relative to the
existing half-size theorem and the indicated small finite checks.
Only six connected, co-connected, twin-free complement classes
remain. The cycle and square rook propositions exclude additional
members of those two natural families, so neither should be listed
as an infinite strict-ratio family.

The unresolved mathematical question is whether any additional
twin-free cores exist. For imprimitive graphs with an invariant
partition into k blocks of size b, k,b>=3, a successful selection
larger than n/3 has a pair within a block and meets multiple blocks.
A within-block edge (nonedge) cannot be exchanged with a between-block
edge (nonedge). Therefore all within-block selected pairs have the
same adjacency type and all between-block pairs have the opposite
type. Up to complement, the selected graph is a union of cliques.
This reduces the search for genuinely new three-point-block
phenomena above one third; none survived in the complete finite scan.
The case of exactly two blocks and the case of two-point blocks
require separate arguments. The Fano nonincidence graph and C8
illustrate these remaining imprimitive cases.

For primitive graphs, the new order-36 example shows that a census
only through 31 or the previously published sparse set is not
sufficient. The rank-three classical families and their switching
relatives should be investigated structurally at orders beyond 37,
not only by brute-force enumeration. The large even orders 40,42,44,46
are not checked. A full conjectural classification needs theoretical
exclusions in those families and general primitive/imprimitive
arguments. No statistical confidence percentage is justified.

The exactly-one-third cases form a separate and much richer census:
270 graphs in the completed data, including R6 and the order-27
ternary Hamming examples. They should be investigated separately,
rather than accidentally included in the strict census.

## Reproducibility

- [Full scan and structural audit](https://github.com/janhubicka/EPPA-III/actions/runs/46490637716).
- [Exact scan and structural recognition source](https://github.com/janhubicka/EPPA-III/commit/e8c19188c9dd68ef4a55b7257b1a3abc0757cb73).
- [Published explorer](https://janhubicka.github.io/EPPA-III/).
- Holt–Royle graph census: https://doi.org/10.5281/zenodo.4010122.
- A. E. Brouwer and H. Van Maldeghem, Strongly regular graphs,
  the rank-three entry for NO^-(6,2): https://homepages.cwi.nl/~aeb/math/srg/rk3/srgw.pdf.
- See scan.json for the complete maximum-size histogram by order,
  census.json for exact structural data, candidates.jsonl for
  reconstructed original positive records and request.json for
  the immutable data revisions. The list of twenty complement classes
  is not a list of conjectural unrelated sporadics.

## The one-third boundary

The [companion boundary census and induction note](BOUNDARY.md) adds all 270 graphs at maximum size ratio exactly one third, giving 310 graphs in the combined interval through order 37. The boundary note includes three proved generalized-cover families, an exact recursive reduction for disjoint copies and twin blow-ups, and a block-partition lemma for the inductive argument. Boundary data and strict data remain separate, to avoid accidentally including half-size graphs or conflating exact equality with strict inequality.
