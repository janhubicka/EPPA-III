# Schläfli obstacle figure: reproduction-source audit

28 November 2026.

## What is identified

The manuscript refers to `Pictures/schlafli-failure-1.pdf`. The actual
archived PDF was not recovered. This audit establishes the mathematical
graph intended by the available figure-generation source, rather than
claiming byte-for-byte verification of that PDF.

* [cp-schlafli.sh](../eppa-tester/cp-schlafli.sh) copies
  `schlafli_orig_failure_002_v008.svg` to
  `Pictures/schlafli-failure-1.svg`. The number 002 denotes the second
  minimal-failure class, and v008 is a layout choice, not an order.
* [solve_graph.sh](../eppa-tester/solve_graph.sh) uses the original
  solver by default, with the input
  [schlafli.txt](../eppa-tester/schlafli.txt).
* In [eppa.cpp](../eppa-tester/eppa.cpp), `find_subgraphs_bfs`
  appends one-point extensions to its candidate queue. The raw failures
  are consequently recorded in nondecreasing order. In
  `emit_failure_analysis`, minimal failures are extracted and their
  automorphism orbits are deduplicated while retaining this order.
  Layout scoring only chooses a variant within a class.
* The earlier independent full EPPA regression (PR #409,
  `checks/section9_rebuild.cpp`) found exactly two minimal failure
  orbits, of orders six and ten. The second one is therefore the
  ten-vertex class, regardless of which particular layout is selected.

## Independent check on the actual tester input

The tester input at main commit `d8d179a8fa9856aa86de6d2fd21c36a26d73378c` has blob
`0296f70a1c897b04ec6102bc1958ed1937c7bf8c`. Its order-27 adjacency
matrix was explicitly identified with the double-six model from
`EPPAIII/Primitive/ClebschSchlafliModels.lean`, by the permutation

    0 7 1 6 21 26 22 25 5 4 3 2 17 18 19 20 13 14 15 16 11 10 9 8 12 23 24

mapping the tester labels to the Lean labels. All 729 ordered
adjacency comparisons passed.

Run the independent, standard-library-only script

    python3 checks/check_section9_schlafli_figure.py

from the repository root. It uses the structural uniform-five-clique
criterion (Lean-verified in CI run
[46177732502](https://github.com/janhubicka/EPPA-III/actions/runs/46177732502))
and enumerates unions of one extendable and one nonextendable
five-clique. Every failing selected graph contains such a union;
minimal failing selections are precisely the inclusion-minimal unions.
This is not a new enumeration of all partial automorphisms or all
selected subgraphs.

The actual input has 432 extendable and 216 nonextendable five-cliques.
The audit was executed locally on the retrieved source input and
independently repeated in JavaScript.

| Size of minimal support | Number of labelled subsets |
|---|---:|
| 6 | 2160 |
| 7, 8, 9 | 0 |
| 10 | 4320 |

Every six-point subset in this list has 14 edges, hence is O6.
For every ten-point subset the script checks an explicit decomposition
into two five-cliques with the six cross edges prescribed in
[the standalone note](../notes/clebsch-schlafli-obstacles.tex).
It verifies the actual adjacency pattern, not just its degree sequence.
One copy of X in the tester labelling is
`{0,1,2,3,9,10,11,20,23,26}`, corresponding to the canonical
double-six set `{0,1,2,3,4,6,7,8,11,24}`.

## Conclusion and limitation

The available figure-generation chain identifies the intended second
failure class with X. In the printed statement it is now possible to
give a self-contained definition: two disjoint five-cliques
`u1,...,u5` and `v1,v2,v3,v4,w` with exactly the six cross edges
`ui vi` and `ui w` for i = 1,2,3.

This is a source-based identification, not a direct inspection of the
archived figure. If the manuscript's PDF was edited manually or
generated from a different source version, compare it before replacing
the figure or changing the final manuscript validation marks.
The manuscript has not been edited.
