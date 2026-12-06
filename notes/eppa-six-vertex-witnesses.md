# Six-vertex EPPA numbers: positive certificates and upper bound

**Update:** [Three exact values and primitive exclusion](eppa-six-primitive-exclusion.md) supersedes the earlier bounds for `EKa?`, `E}o?` and `ETr?`: all three are exactly 40.

This research note does not extend the complete vertex-transitive census.
At the verified published reverse-index snapshot, orders 1–39 are complete,
as are 41, 43, 45 and 47; gaps prevent declaring minima for seven
six-vertex complement classes. The remaining global range is
**40 ≤ eppa(6) ≤ 64**.

## Independent positive certificates

For the following graphs the labels are in the stated host, in graph6 order,
starting at zero. “Complement” means take the complement of the host, so the
induced labelled graph is exactly the displayed graph6.

| graph6 | host order | host | labels | complement | nonempty partial isomorphisms checked |
|---|---:|---|---|---|---:|
| `E}??` | 56 | Taylor | 0,2,6,8,11,13 | no | 1078 |
| `E{_?` | 56 | Taylor | 0,3,5,7,11,35 | yes | 1006 |
| `EJY?` | 56 | Taylor | 0,3,7,11,13,30 | no | 1142 |
| `EKa?` | 63 | symplectic | 0,1,5,16,32,48 | yes | 1188 |
| `E^o?` | 64 | affine polar | 0,1,12,52,28,8 | no | 788 |

Taylor labels refer to `eppa-tester/data/check/taylor_28.txt` (SHA-256
`b03689db927b1c1d7ba4e73b5f6753261317feffb49cdc513390ed732c371fda`).
For the symplectic graph, label i is the nonzero vector i+1 in F_2^6,
with adjacency given by the standard symplectic form B=1.
For the affine polar graph, label i is the vector i, adjacency given by
Q(x-y)=1, where Q(x)=x_0x_1+x_2x_3+x_4x_5, using low-to-high bits.
The remaining two unresolved complement classes, `E}o?` and `ETr?`,
already have witnesses of order 45 in the published archive.

Reproduce all five new certificates (no external dependencies besides C++17):

    c++ -O3 -std=c++17 scripts/verify-six-witnesses.cpp -o /tmp/verify-six
    /tmp/verify-six eppa-tester/data/check/taylor_28.txt

The verifier enumerates every nonempty partial isomorphism of the indicated
six vertices. A complete individualization/refinement search obtains a
bijection of all host vertices respecting its restriction; the discrete
leaf checks every adjacency. Complementation preserves automorphisms.
The counts are unique partial maps, not repeated permutations of unused
vertices. These are positive witnesses, not claims of minimality.

## A census-independent proof that eppa(6) ≤ 64

Let G have labelled vertices 0,...,5 and adjacency a_ij in F_2.
Let W be a 5-dimensional F_2-space with ordered basis e_1,...,e_5.
Define the quadratic form q by q(e_i)=a_0i and polar form

    b(e_i,e_j) = a_0i + a_0j + a_ij   (i ≠ j),   b(e_i,e_i)=0.

Then the six formal points 0,e_1,...,e_5 have squared quadratic
distances exactly the adjacency of G.

A quadratic space of dimension d with polar rank r embeds into a
quadratic space with nonsingular polar form of dimension 2d-r.
Indeed split off a nonsingular polar complement of the radical,
add one independent dual partner to each radical basis vector,
and choose the quadratic values of the new partners arbitrarily.
This defines an extension of q with nonsingular polar form.

For a graph or its complement, the two 5×5 polar matrices B and B'
differ by the all-ones off-diagonal matrix C=J+I of rank 4.
If either matrix has rank 4, choose that orientation and embed W
into a nonsingular quadratic space V of dimension 6.

Otherwise the alternating matrices each have rank 2. Their images
intersect trivially because rank(B+B')=4. Hence every vector in ker C
is in ker B and ker B'. In particular v=e_1+...+e_5 lies in both
polar radicals. Its quadratic value is the parity of |E(G)|:
each a_0i occurs five times and each a_ij (i,j>0) once in
q(v)=sum_i q(e_i)+sum_{i<j} b(e_i,e_j). Since there are 15 possible
edges, choose the graph or complement with even edge count;
then q(v)=0. Quotient by the singular radical line <v> to obtain
a 4-dimensional quadratic space of polar rank 2, which again embeds
in a nonsingular 6-dimensional V. The six points remain distinct;
their only nonzero affine dependence is the sum of all six points.

In both cases, every partial graph isomorphism preserves all affine
dependencies: the first configuration is affinely independent,
and the second is minimally affinely dependent. After translating a
point of the domain and its image to the origin, it induces a
well-defined linear isomorphism between the spans of the differences.
It preserves the quadratic value of every difference, and hence the
polar form on the generating differences. Thus it preserves the
quadratic form on the entire span. Witt's extension lemma for
nonsingular quadratic spaces extends this to a linear isometry of V.
Translating back gives an automorphism of the graph on V with
adjacency Q(x-y)=1. The empty map extends by the identity.
If the chosen graph was the complement, complement the host.
This proves the bound 2^6=64 for every six-vertex graph.

## Read-only order-42 reverse search

The workflow [47668011576](https://github.com/janhubicka/EPPA-III/actions/runs/47668011576)
searched exactly 1,223,684 already certified records at immutable
checkpoint `b19f90baa170c77832b99f29bcba5c5684d09dba`.
All completed strata 0–14 and their complements 27–41 were covered;
176 distinct encoded maximal selections of size at least six were
examined, with exact twin-class multiplicity reduction of subsets.
None supplied any of the seven unresolved types. This is a negative
result only for the covered strata, not for all order 42.
The census and published site were not modified.
