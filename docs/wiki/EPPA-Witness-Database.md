# EPPA witness database

[Open the interactive database](https://janhubicka.github.io/EPPA-III/).

This is a computational companion to **[Graphs with small EPPA witnesses](https://arxiv.org/abs/2612.19397)** by David Bradley-Williams, Sofia Brenner, Peter J. Cameron and Jan Hubička (2026), [arXiv:2612.19397](https://arxiv.org/abs/2612.19397) · [PDF](https://arxiv.org/pdf/2612.19397). The web interface was prepared with the assistance of ChatGPT (the group's mascot Řehořek). The [classification theorem](Small-Witness-Classification.md) is described separately.

## What is in the database?

The primary search scope comprises **every vertex-transitive finite simple graph B within the published order range for which both B and its complement are connected**. The website displays the current verified coverage. In fact, the underlying complete catalogue also includes the disconnected and co-disconnected cases, with both complement orientations, with 19,459 witness isomorphism types through order 25 and additional orders added after complete computation. The connectivity filters can be changed to explore these additional hosts. One-vertex graphs are regarded as connected.

For each host, the data give all inclusion-maximal EPPA selections up to the action of its full automorphism group. Every other EPPA selection is contained in an automorphic image of one of these. The search interface finds induced copies inside the maximal selections, rather than just looking for equal graph6 codes. The original host vertex labels and full group generators are saved. The data are a computational census, not a substitute for the proof in the paper.

Source: [Holt and Royle, vertex-transitive graphs](https://doi.org/10.5281/zenodo.4010122), including order 24 (CC BY 4.0). [Immutable catalogue and reproducibility information](https://github.com/janhubicka/EPPA-III/tree/eppa-catalogue-data). See the [computational tools](Computational-Tools.md) for the exact solvers.

## EPPA and EPPA witnesses

The interactive database uses **A** for the selected graph and **B** for its EPPA witness (the larger graph). The paper uses G and H, respectively. Thus every partial automorphism of the chosen copy of A extends to an automorphism of B.

All graphs here are finite, simple and undirected. An **induced subgraph** on a vertex set S of H, denoted H[S], has exactly the edges of H whose endpoints lie in S.

A **partial automorphism** of G is an isomorphism between two induced subgraphs of G (the domain and image need not be equal). An **automorphism** of H is a permutation of its vertices preserving edges and nonedges.

An induced embedding of G in H is an **EPPA witness embedding** if every partial automorphism of G, interpreted on the chosen copy, extends to an automorphism of H. We say H is an **EPPA witness for G** if such a copy exists; the database also checks the specific labelled copy. EPPA stands for the *extension property for partial automorphisms*, also called the Hrushovski property in the context of classes. A class has EPPA if each of its members has a witness in the class.

A graph is **homogeneous** if it is its own EPPA witness. Gardiner's finite classification consists of the pentagon C₅, the 3×3 rook graph R₃, disjoint unions of equally sized complete graphs, and their complements.

## Classification filters

The Theorem 1.2 filters refer to the structural form of B, independently of the occupancy of the selected graph A. Cases 1, 2, 3(a), 3(b), 3(c), and the sporadic Case 4 are selectable, including complementary orientations. A witness belonging to several forms is included if any of its forms is enabled. **Outside classification** means that B matches no listed form; unresolved classification checks are separate. Choose Only unlisted and lower the occupancy threshold to explore additional witnesses. This is not a counterexample to Theorem 1.2 when the selected graph has occupancy below one half. The pair (A, B) is annotated separately.

## Occupancy

The occupancy of a graph A in its EPPA witness B is

**Occupancy(A, B) = |V(A)| / |V(B)|.**

For example, a five-vertex selection in a ten-vertex host has occupancy 1/2. The [main classification theorem](Small-Witness-Classification.md) concerns occupancy at least 1/2. The database does not impose this threshold on its stored witnesses; in searches for a particular query graph, the occupancy is that of the **query**, not its containing maximal selection. A zero threshold requests every nonempty selection.

## Transitivity and primitivity

A graph H is **vertex-transitive** if any vertex can be mapped to any other by an automorphism of H. A **primitive** transitive action has no invariant partition of the vertices other than singletons and the one-block partition. Otherwise the action is **imprimitive**. The database's primitive filter uses the full automorphism group, not an arbitrarily chosen subgroup.

A **rank-three** transitive graph has precisely three orbits of ordered vertex pairs: equal vertices, adjacent distinct vertices, and nonadjacent distinct vertices.

## Coherent EPPA

A coherent extension assignment chooses, for every partial automorphism p of the selected induced graph, an automorphism of the host extending p. The choices must preserve composition when the image of p is the domain of q: the extension of q composed with p equals the composition of the extensions. Such an assignment is stronger than ordinary EPPA.

The viewer tests coherence of the **particular embedding**, and distinguishes certified yes, certified no, and unknown (including resource limits). On an EPPA embedding, one can test whether the restriction homomorphism from the setwise stabilizer of each induced subset to its automorphism group splits. Constructive family certificates provide additional positive cases. Coherence is hereditary for induced subsets; the maximal ordinary EPPA selections need not be maximal coherent selections.

## EPPA obstacles

For a fixed host H, an **EPPA obstacle** is a vertex set S for which H fails to be an EPPA witness of H[S], but for which every proper subset has EPPA in H. Thus all obstacles are invariant under ambient automorphisms, and a selection is EPPA exactly when it contains no obstacle.

Two embeddings of the same abstract graph need not have the same EPPA status. We call the type of an obstacle **strict forbidden** if every induced embedding of that abstract graph in H fails EPPA (possibly because it contains a smaller obstacle). Otherwise its type is **embedding-sensitive**: there is an EPPA embedding of that graph in H as well as the displayed failing one.

The native breadth-first EPPA solver records each new minimal failing embedding directly, together with a partial automorphism that cannot be extended. To decide strictness, compare the abstract obstacle type with the positive selection orbits already discovered in the same search, using canonical graph labelling. A sensitive type additionally has a recorded positive copy. As an independent check for the order-25 database, the dual index descends through the unthresholded maximal witness orbits, and finds all negative one-vertex extensions whose every deletion is positive. Strict types can be drawn as abstract red graphs; sensitive types are drawn as red selections inside the ambient host. The hypergraph of all obstacle embeddings has the same information as the inclusion-maximal EPPA selections: the complements of the maximal selections are precisely its minimal transversals.

The database does not infer the EPPA status of a host outside the census from a failed search.

## Recomputing and extending the database

The solver supports graph6 orders through 128 (feasibility depends on the graph). After building with `make NAUTY=1 NATIVE=1`, use `./eppa --format g6 --include-disconnected --obstacles --json result.json host.g6`. For expensive batches, `python3 search_obstacles.py hosts.g6 --output results --jobs 4 --timeout 600 --resume` saves each completed host atomically, records the solver and input SHA-256 fingerprints, and distinguishes timeouts and errors from complete results. See [native obstacle output](https://github.com/janhubicka/EPPA-III/blob/arxiv-computational-tools/eppa-tester/benchmarks/native-obstacles.md). The browser reads the published orders from its catalogue manifest. Missing orders are reported explicitly rather than counted as negative search results. The expansion tooling computes larger orders one at a time with bounded, resumable searches.
