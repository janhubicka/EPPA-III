# Theorem 1.2 — small EPPA witnesses

Companion to **[Graphs with small EPPA witnesses](https://arxiv.org/abs/2612.19397)** (Bradley-Williams, Brenner, Cameron and Hubička, 2026), [arXiv:2612.19397](https://arxiv.org/abs/2612.19397) · [PDF](https://arxiv.org/pdf/2612.19397). This is a web-friendly rendering of the documented manuscript statement and finite models used by the computational tools, not a new theorem or a substitute for the article. Consult the arXiv version for the published preprint's statement and numbering. See [definitions, occupancy, and obstacles](EPPA-Witness-Database.md), the [interactive database](https://janhubicka.github.io/EPPA-III/) and the [formalization's statement correspondence](Primitive-classification.md).

## Statement

Let H be a finite vertex-transitive graph, and G a chosen induced subgraph of H with occupancy at least 1/2, i.e. |V(H)| ≤ 2|V(G)|. Then H is an EPPA witness for G precisely in the following cases, **up to simultaneously complementing H and G**. For the figure/model cases the selected induced copy is understood in the specified host; a structural match of the host alone is not an EPPA certificate.

### Case 1

H is homogeneous: C₅, R₃, or a disjoint union sKₜ of equal-sized cliques (and, as throughout, complements). G is any induced subgraph satisfying the occupancy hypothesis.

### Case 2

H is the triangular graph T(n), n ≥ 5, the line graph of Kₙ. G is the line graph of a triangle-free graph on n vertices, with the selected edges understood in the triangular host. In particular |V(H)| = n(n−1)/2 and |V(G)| ≤ ⌊n²/4⌋.

### Case 3

The orders satisfy |V(H)| = 2|V(G)|, and one of these alternatives holds:

- **3(a):** G is homogeneous; H is the disjoint double 2G or the Taylor double of G.
- **3(b):** G is sKₜ, and H is a generalised clique cover with the selected half as in the definition below.
- **3(c):** G is the disjoint union of two nonempty cliques of distinct orders ℓ and k. H consists of two cliques of order ℓ+k joined by a perfect matching.

### Case 4

The sporadic alternatives (notation below):

| Case | Host H | Selection G |
|---|---|---|
| 4(a) | Wagner graph (Möbius ladder on eight vertices) | 2K₂ |
| 4(b) | C₅ □ K₂, the pentagonal prism | C₅ |
| 4(c) | Complement of C₅[K₂] | C₅ |
| 4(d) | R₃ □ K₂ | R₃ |
| 4(e) | R₃ and its complement joined by a matching of corresponding vertices | R₃ |
| 4(f) | Complement of R₃[K₂] | R₃ |
| 4(g) | Icosahedral graph, 12 vertices | A switching mate of C₅ ⊔ K₁ |
| 4(h) | R₄ | An induced subgraph of R₃ ⊔ K₁ or L₄,₂ |
| 4(i) | Clebsch graph, 16 vertices | An induced subgraph of one of the five figure models |
| 4(j) | Johnson graph J(6,3), 20 vertices | A switching mate of the Petersen graph |
| 4(k) | Schläfli graph, 27 vertices | An induced subgraph of one of the fourteen figure models |

In 4(e) the matching pairs corresponding vertices under the isomorphism from the lower rook graph to the complement of the upper graph; this is not an arbitrary matching. The Schläfli graph can now be explored in the database at order 27. The R₄, Clebsch and Schläfli figure models are available in the [exact machine-readable templates](https://github.com/janhubicka/EPPA-III/blob/arxiv-computational-tools/eppa-tester/classification_templates.json).

## Notation and graph models

- Kₙ is the complete graph on n vertices; Cₙ is the cycle on n vertices; ⊔ is disjoint union. A complement reverses adjacency for distinct vertices.
- The **line graph** L(F) has the edges of F as vertices; two are adjacent when they share an endpoint. T(n) = L(Kₙ).
- The lattice graph Lᵣ,ₛ = Kᵣ □ Kₛ has vertex set [r] × [s], with adjacency when distinct vertices agree in a coordinate. Rₙ = Lₙ,ₙ. The Cartesian product □ changes one coordinate along an edge at a time.
- The ℓ-clique extension F[Kℓ] replaces each vertex of F by a clique of order ℓ, and replaces each edge by a complete bipartite connection between its two cliques.
- A **Taylor double** of F consists of two copies of its vertex set. Within each layer adjacency agrees with F; across layers, distinct underlying vertices are adjacent exactly when they are nonadjacent in F. Corresponding vertices in the two layers are nonadjacent.
- **Seidel switching** with respect to a vertex subset reverses all edges/nonedges across the cut and leaves both induced sides unchanged. Switching equivalence allows graph isomorphism as well.
- J(6,3) has the three-element subsets of a six-element set as vertices; adjacency means intersecting in two elements.
- The Clebsch graph can be constructed on the even binary vectors of length five, with edges at Hamming distance four. For other explicit host models, see [named host models](Named-Host-Models.md).

## Generalised clique covers

Take two labelled copies of sKₜ, with cliques C₁,…,Cₛ and D₁,…,Dₛ of equal order t, and index the vertices inside every clique by the same t coordinates. The cross-layer connections are uniform. The diagonal pair (Cᵢ,Dᵢ) uses one common type X: empty, complete bipartite, a perfect matching of corresponding coordinates, or the complement of that matching. Every off-diagonal pair (Cᵢ,Dⱼ), i ≠ j, uses one common type Y: empty or complete bipartite. This describes the uniform connection model in the classifier; the cliques are the maximal cliques in the **induced halves**, not necessarily maximal in the entire host.

The data and recognition algorithms distinguish the actual selected copy. For an overview of proof assumptions and verification boundaries, see [the primitive classification documentation](Primitive-classification.md) and [imprimitive classification](Imprimitive-Classification.md).
