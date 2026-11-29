# Exact triangular-graph witnesses

## Why this shortcut matters

The order-36 hard-pair profile (Actions run 46267639153) located a single
unresolved complementary pair of valencies 14/21. Its sparse member is
exactly T(9), the line graph of K9; the test pins both original graph6
labellings. On this instance the baseline spent 29.31 s of its 30 s budget
in positive orbit-cache insertion and only 0.21 s testing partial
isomorphisms. A faster extension test therefore cannot address the
principal bottleneck. The following proof avoids the large subset orbits.

## The characterization

For m >= 5, regard the vertices of T(m) as the edges of K_m.
The maximal cliques of size m-1 are precisely the stars of K_m:
a pairwise intersecting family of at least four distinct two-element
sets must have a common element. Thus any automorphism permutes the
stars and is induced by a permutation of the m underlying vertices.
Conversely every such permutation induces an automorphism.

For F a spanning subgraph of K_m (isolated vertices are allowed),
its selected edge set is EPPA in T(m) if and only if F is triangle-free
or has maximum degree at most two.

Necessity: if F contains a triangle and a three-edge star, then these
two triples induce complete graphs of order three in T(m), but no
ambient automorphism can take one triple to the other.

Sufficiency: let a partial isomorphism of the selected line graph be
given. Restrict F to its source edges and its target edges. The edge
bijection preserves intersecting pairs and, since F does not contain
both types of triple, distinguishes triangles from stars. It induces
a bijection between incident vertices of the source and target root
graphs as follows. For a vertex incident with at least two edges,
map it to the common endpoint of the images of those edges. This is
well-defined: for three or more incident edges all image triples are
stars. The inverse edge map gives the inverse assignment on vertices
of degree at least two, since it has the same star-preservation
property. Each edge incident with one leaf must then send that leaf
to the other endpoint of the image edge. The correspondence is
bijective (use the inverse map); for isolated-edge components choose
either endpoint correspondence. The resulting bijection on the
vertices incident with source edges preserves all prescribed edges.
Extend it arbitrarily to a permutation of the full m-element set.
Its induced action on T(m) extends the given partial isomorphism.

Complementation preserves EPPA and all the ambient automorphism
orbits. Hence the same characterization applies to the complement.

## Enumeration and maximality

The two conditions are hereditary under removing edges. To enumerate
maximal selections, enumerate all maximal triangle-free root graphs
and all maximal root graphs of maximum degree two, up to isomorphism,
and discard every graph admitting a one-edge extension satisfying
either condition. These are exactly the inclusion-maximal selections.
All root graphs have m vertices, including isolated vertices; their
isomorphism classes correspond exactly to ambient selection orbits.

Triangle-free types are generated inductively: delete the last vertex
and add it back with any independent neighborhood of a representative
of the smaller graph's isomorphism type. Native canonical forms remove
duplicates. For maximum degree two, vertices of degree less than two
must form a clique in an edge-maximal root graph. Thus every component
is a cycle except possibly one isolated vertex or one isolated edge.
Enumerate partitions into cycle lengths and an optional K1/K2.
One-edge maximality is checked against both conditions.

For m=9, an independent VF2 enumeration gives 1897 triangle-free
types, 16 of them maximal triangle-free. The other four types are
C3+C6, 3C3, C3+C5+K1, and C3+C4+K2. The total is 20 ambient
maximal selection orbits (maximum size 20). The new regression test
independently reconstructs the entire root list, compares T(5), T(6),
T(7) and their complements against the original generic solver, and
checks the actual labelled hard pair and all transported orbits.
The proof applies without a bound on m, but the implementation only
enumerates root orders 5 through 9. The previous C++ optimizations
remain experimental; no compiler flag is changed.


## Minimal obstacles (including the publication sidecar)

By the same characterization, a negative root edge set contains a
triangle and a vertex of degree at least three. If any vertex of a
triangle has an incident edge outside that triangle, the root contains
a paw: a triangle with a pendant edge. Otherwise every triangle is a
component, and a three-edge star is disjoint from a triangle. Both
the paw and the disjoint union of a triangle and K1,3 are edge-minimal
negative graphs. Hence there is one obstruction orbit for root orders
5 and 6, and two for root orders at least 7.

The line graph of the paw is K4 minus an edge. Its two overlapping
triangles cannot both come from root triangles (two common root edges
determine a unique triangle), nor both from root stars (two common
edges determine their common endpoint, so the four edges would all
meet). It is therefore a strict obstruction type. The line graph of
the disjoint triangle and star is 2K3, also realized positively by two
disjoint root triangles, so this second obstruction is embedding
sensitive. Complementation preserves the assertions, including
strictness. The certificate maps the three triangle edges onto the
three star edges, with their union equal to the obstruction support.

For catalogue rows explicitly solved by the triangular shortcut, the
sidecar builder reconstructs the root model, compares the exact
maximal root-orbit list and validates the induced selections and
partial maps. It then obtains the minimal obstructions from these two
formulas rather than enumerating the enormous positive orbits. No
change is made for other methods. The smaller cases are compared with
the independent generic dual-of-maxima obstacle index.
