For a rook graph L(K_{7,7}), identify vertices with edges of the root
K_{7,7}. An induced selection corresponds to a bipartite root graph F
on the two seven-element sides. The ambient automorphisms are independent
permutations of the sides, optionally followed by a global interchange:
the maximal cliques are exactly the fourteen lines.

Call two vertex-disjoint two-edge paths (not necessarily induced in F)
same-type if their centers lie on the same side, opposite-type otherwise.
F is EPPA precisely when it contains no pair of each type. Indeed a
same-type pair and an opposite-type pair give a partial isomorphism of
the corresponding two disjoint edges in the line graph (each component
is K2) which cannot extend to a global side permutation or interchange.
Conversely any partial isomorphism between induced subgraphs of L(F)
is an isomorphism between line graphs of edge subsets. Each connected
bipartite root component with at least two edges is reconstructed from
its line graph by the line-graph isomorphism theorem (the triangle
exception is absent); its induced edge isomorphism lifts to a root
isomorphism. Isolated edges can be oriented freely. If two nontrivial
components require conflicting side interchanges, choose two-edge paths
in each; their centers are on the same side in the domain iff on
opposite sides in the image. These paths are disjoint, giving both types.
Otherwise lift consistently with one global side choice and extend the
partial bijections on each side arbitrarily. This proves the criterion.

The criterion is hereditary under edge deletion. Enumerate 7x7 binary
matrices, quotienting by row/column permutations and transposition.
For each prefix, partition columns by identical prefixes. It suffices
to choose the next row up to permutations within cells. Also enforce
nondecreasing row masks: a lexicographically least row tuple in each
orbit satisfies both restrictions (a smaller row under its prefix
stabilizer would improve the sorted tuple). Reject a prefix if both
types occur. At a full matrix test every missing entry for maximality.
Canonicalize by all row permutations, sorting column masks, and both
orientations. Thus the resulting selections cover all ambient orbits.
