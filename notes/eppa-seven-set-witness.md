# Seven-vertex EPPA numbers: a 210-point set witness

**Update (6 December 2026):** The remaining orders 108–118 have now been excluded. See [the exact 119 proof](eppa-seven-exact119.md) and its standalone verifier. In particular eppa(F~r??)=119 and 119 ≤ eppa(7) ≤ 224. The earlier bounds below are retained for the historical proof stages.


This continues the parallel [108 lower bound and 119-point witness](eppa-seven-refined-lower.md). The current global interval remains 108 ≤ eppa(7) ≤ 224; the target F~r?? remains in [108,119].

The initial algebraic search left three complement pairs with no upper bound below 224: F~a??, FJY??, F~z_?. The last now has an explicit witness of order 210, independent of the census.

## Constant-weight incidence construction

Let H have all four-element subsets of {0,...,9} as vertices. Join two distinct sets when their intersection has size exactly two. Select the seven sets

    {0,6,7,8}
    {1,6,7,9}
    {2,6,8,9}
    {3,7,8,9}
    {4,7,8,9}
    {5,7,8,9}
    {6,7,8,9}

Their pair intersections are two on edges and three on nonedges of F~z_?, the join of a triangle and an independent triple with an isolated vertex adjoined.

For any ordered tuple I of distinct selected vertices, associate to each of the ten underlying points its incidence vector to I. Two ordered tuples with the same labelled induced graph have the same multiset of incidence vectors. This finite identity is checked for all 13,699 nonempty ordered tuples by scripts/verify-seven-upper210.py, using only exact integer operations. Consequently a partial graph isomorphism maps incidence cells bijectively and extends to a permutation of the ten underlying points. Such a permutation induces an automorphism of H. The host has C(10,4)=210 vertices.

This is a positive certificate, not a proof of minimum order 210. Complementation gives the same upper bound for the complementary type. Thus only F~a?? and FJY?? remain at the general upper bound 224 among the original three pairs. This conclusion refers to the previous upper-bound table, not a new exhaustive search of all possible hosts.

## General search method

For k-subsets, introduce a nonnegative integer x_T for each incidence profile T⊆[7]. For each selected subset U, the intersection size is sum_{T⊇U} x_T. Require these sums to agree whenever the induced graphs on U are isomorphic. Prescribe common set size k and distinct intersection sizes on edges and nonedges. Inclusion-exclusion then gives equality of every marked incidence cell under partial isomorphisms. Minimizing sum_T x_T gives a search for small underlying universes; the resulting certificate is independently verified without an optimization solver.

An initial search in signed constant-weight vector orbits of size below 224 did not find witnesses for F~a?? or FJY??. This is exploratory negative evidence only; it is not used as a lower bound. No census, data branch, or publication workflow was modified.
