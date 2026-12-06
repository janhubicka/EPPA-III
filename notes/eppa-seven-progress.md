# Seven-vertex EPPA numbers: first bounds (6 December 2026)

**Update (6 December 2026):** The remaining gap has been closed. See [the complete seven-vertex proof](eppa-seven-exact224.md): eppa(FJY??)=eppa(7)=224, computer-assisted and subject to the final independent audit of the earlier dependencies. The preceding partial bounds are retained below as historical stages.

**Update (6 December 2026):** The [primitive exclusion below 128](eppa-seven-lower128.md), combined with the [block quotient exclusions through degree 63](eppa-seven-quotients-through63.md), gives 128 <= eppa(7) <= 224. In fact both F~a?? and FJY?? have EPPA number at least 128. The earlier intervals below are retained as historical proof stages.

**Update (6 December 2026):** The remaining orders 108–118 have now been excluded. See [the exact 119 proof](eppa-seven-exact119.md) and its standalone verifier. In particular eppa(F~r??)=119 and 119 ≤ eppa(7) ≤ 224. The earlier bounds below are retained for the historical proof stages.


**96 ≤ eppa(7) ≤ 224.** These bounds do not require a new large vertex-transitive graph census. The first inequality has an exact integer certificate using the six-vertex result in the companion note. Neither bound asserts that the extremal seven-vertex graph is already identified.

## Lower bound from adjacency profiles

For any G contained in an EPPA witness H, fixing a vertex v shows that its selected neighbours and non-neighbours separately have EPPA witnesses in the corresponding induced subgraphs of H. A minimum witness is regular, so
|H| ≥ 1 + max_v eppa(G[N(v)]) + max_v eppa(G[nonN(v)]).
For the connected complement of the six-vertex extremal graph plus an isolated vertex (graph6 Ftr??), the two maxima are 21 and 64. This gives 86 (an exact rational profile calculation strengthens it to 92).

A stronger target is F~r??: a K4 on vertices 0,1,2,3, two nonadjacent vertices 4,5 both adjacent to 0,1, and isolated vertex 6. The six nonisolated vertices are isomorphic to the complement of E}??, with EPPA number 56; vertices 1..5 induce D{_, with EPPA number 27.

For U a subset of the seven selected vertices and p subset U, let C(U,p) count host vertices whose neighbours in U are precisely p. Equal marked induced subgraphs (U,p) have equal counts, by EPPA. A cell outside U is itself a witness for its selected vertices, since every partial map of these extends while fixing U. Thus C({6},empty) ≥ 57 (including vertex 6 itself), and C({0,6},{0}) ≥ 27. Write x_t for the number of host vertices with full adjacency profile t to the seven selected vertices. All C(U,p) are sums of x_t, and x_t is at least the number of selected vertices with profile t.

The script verify-seven-lower96.py verifies 18 marked-subgraph equalities by exhaustive permutations and a scaled integer linear combination of these equalities, the two cell bounds, and the selected-profile lower bounds. Every residual coefficient is nonnegative; the resulting inequality is 3|H| ≥ 288. The floating-point solver used to discover the certificate is not needed to verify it.

## Elementary upper bound

For odd n, a parity-restricted valuation graph has n*2^(n-2) vertices. Let p be the parity of the number of edges of G. The host vertices are (i,f), i in [n], f:[n] without i → F2 with sum(f)=p. Two vertices in distinct fibres i,j are adjacent when f(j)+g(i)=1; vertices in the same fibre are nonadjacent.

Choose one valuation f_i at each selected i with f_i(j)+f_j(i)=a_ij. Such valuations initially exist without parity restriction. Their row parities have sum p; because n is odd, the number of mismatches with the desired constant parity p is even. Pair the mismatches, flipping both entries on each paired unordered position, preserving a_ij.

A partial isomorphism induces a partial permutation on the base, extended arbitrarily to a permutation pi. Lift it by symmetric shifts d_ij=d_ji defined on all unordered positions, sending (i,f) to (pi(i),g), g(pi(j))=f(j)+d_ij. Prescribe the shifts incident to selected domain fibres so the selected valuations are taken to their required images. The prescriptions agree on their overlaps by preservation of adjacency, and every prescribed domain row has even shift parity. The sum of remaining row parity defects is therefore zero; pair the defects and set corresponding shifts to one. All rows now have even shift parity, giving an automorphism of the restricted valuation graph. This proves EPPA and eppa(7) ≤ 7*32=224.

## First upper-bound search

Exact reverse enumeration of the locally available complete catalogue at orders 1..27 finds positive witnesses for 224 of the 1,044 isomorphism classes (112 of 522 complement pairs). This is only an initial reverse scan.

The affine quadratic-space construction uses the form on even vertex subsets determined by edge parity. It allows quotients by totally singular subspaces closed under every partial isomorphism. If additionally a residual radical is left invariant under partial isomorphisms, it need not be paired with new dual directions. To justify this degenerate extension, split the ambient space into a nonsingular polar complement and its radical. A partial isometry preserving its intersection with the radical induces an isometry on the quotient if the radical is totally singular, or a symplectic isometry otherwise. Extend by Witt on that quotient and extend the map on the radical preserving its quadratic (linear) functional. A linear shear from the nonsingular complement into the radical matches the original partial map; if the functional is nonzero, prescribe the shear functional to correct the difference of quadratic values (which is linear). Thus the degenerate extension is exact.

In the nonzero-vector construction, use the adjacency matrix as the polar form on seven generators, with each generator having common quadratic value 0 or 1. Quotient invariant singular relations and embed in a nonsingular space. The orthogonal group acts on a constant-quadratic-value shell and Witt's lemma extends every partial isomorphism that preserves the linear relations. The shell counts are 2^(d-1) + epsilon*2^(d/2-1)-1 for singular nonzero vectors, 2^(d-1) - epsilon*2^(d/2-1) for nonsingular vectors. If the original radical has nonzero quadratic value, both Arf signs can be obtained by choosing a dual partner's quadratic value; otherwise the sign is determined by the quadratic Gauss sum.

Combining these constructions with the reverse scan gives bounds ≤135 for 1,038 of 1,044 classes (519 of 522 complement pairs). The three remaining pairs, represented by F~a??, FJY??, F~z_?, have the general 224 bound. A targeted common-neighbour screening of 223 familiar geometric, Johnson, Hamming, bilinear-form and Taylor graphs of order at most 135 gave no profile hit for these three; eight profile searches were capped, so this is not an exhaustive exclusion.

The strongest current target, F~r??, has an orthogonal-shell upper bound 119. A next step is to search for explicit witnesses for the three remaining complement pairs and tighten the 96–119 interval for this target by primitive and block reductions.

Reproduce the algebraic bounds with python scripts/seven-quadratic-bounds.py notes/seven-initial-classes.json /tmp/quad.json and python scripts/seven-orthogonal-bounds.py /tmp/quad.json /tmp/orth.json. The included initial class table contains the local reverse-positive certificates. The original catalogue inversion is in scripts/invert-seven-catalogue.mjs.
