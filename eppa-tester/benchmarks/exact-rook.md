# Exact rectangular rook reduction

Let `R(a,b)=K_a square K_b=L(K_{a,b})`, where `2 <= a < b`.  Write a
vertex as a cell `(i,j)`.  Two cells are adjacent when they have the same row
or the same column.

## Theorem

A selection `S` has EPPA in `R(a,b)` if and only if at least one of the
following holds:

1. every column contains at most one selected cell;
2. every row contains at most one selected cell.

The assertion and its maximal selections are unchanged in the complement.

## Proof

The maximal cliques of `R(a,b)` are the `a` row cliques of size `b` and the
`b` column cliques of size `a`.  Since `a != b`, every ambient automorphism
preserves the two types.

If `S` contains two cells in one row and two cells in one column, the map from
the first adjacent pair to the second is a partial automorphism of `R(a,b)[S]`.
It cannot extend because an ambient automorphism cannot exchange the two
clique types.  This proves necessity.

Suppose instead that every column meets `S` at most once.  Then `R(a,b)[S]`
is a disjoint union of cliques, one for each used row, and all selected cells
have distinct column coordinates.  A partial automorphism maps adjacent
vertices into a single row and maps vertices from distinct source rows into
distinct target rows.  It therefore induces injective partial maps on the row
and column coordinates.  Extend these independently to permutations in
`S_a` and `S_b`; their product is an ambient automorphism extending the given
partial map.  The other case is symmetric.

Complementing both induced subgraphs preserves precisely the same partial
isomorphisms, and complementation does not change the ambient automorphism
group.  Hence the result also holds for the complement.

## Maximal selections

In the first family, maximality means selecting exactly one cell in every
column.  Its ambient orbit is determined by the non-increasing partition of
`b` given by the row-fibre sizes, with at most `a` parts.

In the second family, maximality means selecting exactly one cell in every
row.  If all chosen columns are distinct, the selection is a matching and can
still be enlarged in the first family because `a < b`.  Thus the globally
maximal selections in the second family are indexed by partitions of `a`
having a part of size at least two.

Recognition reconstructs both full maximal-clique systems, assigns every
vertex its unique row and column, and checks every adjacency.  It does not
infer membership from numerical parameters alone.

## Regression coverage

`scripts/test_exact_rook.py` independently:

* enumerates every selection and every partial isomorphism of `R(2,3)` and
  its complement, comparing all maximal EPPA orbits with the formula;
* rejects every one-edge perturbation of `R(3,4)`;
* recognizes the order-42 timeout host as `R(3,14)` by all adjacencies;
* checks its complement and all 26 predicted maximal-selection orbits.
