# Exact maximal witnesses in the crown and pentagon-blow-up families

These rules compute the **entire** inclusion-maximal EPPA witness list up
to the full ambient automorphism group. They do not use Theorem 1.2
or the half-occupancy restriction, and are valid under complementation.
In particular they also retain maximal witnesses below half occupancy.

## Crown graphs

Let H have vertex set A union B with A={a_1,...,a_m}, B={b_1,...,b_m},
m >= 3, and edges a_i b_j exactly when i != j. The graph is connected
bipartite, so its automorphisms preserve the bipartition up to swapping
its sides. They also preserve the missing cross-edge matching. Conversely,
every simultaneous permutation of the m indices, with an optional global
side swap, is an automorphism.

If S contains both a_i and b_i, any third vertex makes S contain both
a same-side nonedge and a missing-matching nonedge. These two unordered
pairs are in different ambient orbits. Thus such a triple is not EPPA.
The pair {a_i,b_i} itself is EPPA (the global side swap extends its
transposition, and vertex-transitivity extends singleton maps). It is
maximal.

Otherwise S contains at most one endpoint of each missing-matching edge.
It induces a complete bipartite graph, allowing an empty side. Any
partial isomorphism between nonempty induced subsets of S preserves
their sides up to a global swap: if the domain is independent, all
its vertices lie in one side, as do their images; if it contains an
edge, the two parts of the induced connected complete bipartite graph
are intrinsic. Thus the map induces a partial injection of matching
indices. Extend it to a permutation of all m indices and choose the
appropriate global side swap. This extends the partial automorphism
in H. The empty map extends by the identity. Consequently all such
S are EPPA, and they are maximal exactly when they choose one endpoint
of every matching edge.

The full transversals have one orbit for each unordered pair of side
sizes {k,m-k}, 0 <= k <= floor(m/2); all exceptional matched pairs
form one more orbit. The result consists of floor(m/2)+1 selections
of order m and one of order 2.

## Uniform independent blow-ups of C5

Let H=C5[empty_t], t >= 2. Each of the five independent classes is a
false-twin equivalence class (equal open neighborhoods). These five
classes are exactly the twin classes, since C5 has no false twins.
The full group acts by the dihedral symmetries of the quotient C5 and
independent symmetric groups on its five fibers.

Suppose S has two vertices in some class. If its support contains two
nonadjacent distinct quotient vertices, S has a nonedge between
different twin classes and a nonedge inside a twin class. The partial
isomorphism between these nonedges cannot extend. Therefore, if S
is EPPA and repeats a class, its support is a clique in C5 (one vertex
or one edge). Such S is EPPA: a partial isomorphism of the induced
complete bipartite graph respects its two sides up to swap (including
the independent-domain case); a quotient symmetry taking the involved
classes as required, followed by independent permutations within the
fibers, extends the map. A maximal such S fills two adjacent fibers.

If S has at most one representative of each class, every partial
isomorphism induces a partial automorphism of C5, which extends by
the homogeneity of C5. Independent permutations inside the fibers
then extend the original map. The maximal selections of this kind
choose exactly one vertex in each of the five classes. Repeating a
class then creates the two incompatible nonedge types above.

There are therefore exactly two maximal ambient orbits: a full
biclique K_{t,t}, of order 2t, and a transversal C5, of order 5.
Complementation preserves the selections and ambient group.

## Consequences for the outstanding census

| Host order | Family | Maximal orbit sizes in either orientation |
|---|---|---|
| 22 | crown m=11 | 11 (six orbits), 2 (one orbit) |
| 24 | crown m=12 | 12 (seven orbits), 2 (one orbit) |
| 25 | pentagon blow-up t=5 | 10, 5 |

Recognition is exact: the crown rule checks the connected bipartition,
equal sizes and the bijective missing matching; the pentagon rule
checks all twin classes and every adjacency of the quotient blow-up.
No theorem-case labels or abstract witness guesses are used.

The shortcuts are deliberately confined to the JSON-only, full-ambient
group interface, leaving legacy SVG and obstruction enumeration unchanged.
Use `--no-family-shortcuts` to force the generic algorithm for audits.
Small examples are compared to both existing generic solvers, with
relabellings, both orientations, and thresholded output. The full saved
catalogue is regressed before publication of new results.
