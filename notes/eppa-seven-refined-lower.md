# Seven-vertex lower bound: 108 (6 December 2026)

**Update (6 December 2026):** The remaining orders 108–118 have now been excluded. See [the exact 119 proof](eppa-seven-exact119.md) and its standalone verifier. In particular eppa(F~r??)=119 and 119 ≤ eppa(7) ≤ 224. The earlier bounds below are retained for the historical proof stages.


Let G have graph6 code F~r??: a K4 on 0,1,2,3, two independent
vertices 4,5 adjacent to 0 and 1, and an isolated vertex 6.
The exact results below give

    108 <= eppa(G) <= 119,

and hence 108 <= eppa(7) <= 224. The global upper bound comes
from the parity valuation construction in the preceding note;
119 is the upper bound for this particular target, NOT for all
seven-vertex graphs.

## Integer adjacency profiles exclude 96,97,98

The previously proved inequality 3|H| >= 288 has a stronger
integer consequence. Retain the notation of verify-seven-lower96.py:
x_t counts the 128 adjacency profiles to G; a marked cell has
count C(U,p), the sum of x_t for t intersect U = p. Let
l_t be the count of selected vertices having profile t. The
certificate consists of two lower bounds C(64,0)>=57,
C(65,1)>=27 with coefficients 2,6, and 18 exact equality
rows; its combined coefficient on x_t is c_t<=3.

Set delta_1=C(64,0)-57, delta_2=C(65,1)-27. They and
y_t=x_t-l_t are nonnegative integers. The certificate gives
an exact identity
    3(|H|-96) = 2 delta_1 + 6 delta_2 + sum_t (3-c_t)y_t.
Only 24 terms in this sum have positive coefficient.
For |H|=96,97,98 enumerate the finitely many integer
assignments to those 24 slacks and the two deltas.

Independently generate ALL marked-subgraph count equalities
by canonicalizing each (U,p) over the permutations of U.
With the equations defining the slacks and |H|, exact
rational row elimination leaves nine free profile variables
(47,51,79,98,99,110,111,114,115). Eliminate slack assignments
that violate an equality or an integer congruence independent
of the free variables. Every remaining candidate is tested
by integer interval propagation and complete enumeration
of the free variables bounded between 0 and |H|. The profile
inequalities are just l_t <= x_t <= |H|; no additional
relaxation or numerical solver is used.

| Order | Slack assignments | After exact equalities | After congruences | Search nodes | Solutions |
|---:|---:|---:|---:|---:|---:|
| 96 | 1 | 1 | 0 | 0 | 0 |
| 97 | 136 | 36 | 10 | 74 | 0 |
| 98 | 3440 | 452 | 144 | 862 | 0 |

No search was capped. The exact verifier exclude98-exact.py
reconstructs the equations, RREF and exhaustive box search.
Thus eppa(G)>=99.

## Structural exclusions 99 through 107

Use the transversal and pointwise-block-stabiliser lemmas
of the standalone six-vertex note. G and its complement are
not unions of cliques. In a minimum witness H every maximal
proper block system separates the seven selected vertices.
All 21 selected block pairs belong to one self-paired orbital,
and every partial isomorphism of G is realized on those
blocks. The twin swaps (0 1) and (2 3) are disjoint and each
fixes the five remaining selected vertices.

For a primitive host it is enough to consider every individual
symmetric orbital graph. On the given seven-vertex graph,
all isomorphic induced subgraphs must have the same
common-neighbour count. The exhaustive rooted placement
screen (no cap reached) eliminates:

| Host order | Primitive group entries | Nontrivial symmetric orbital graphs screened |
|---:|---:|---:|
| 100 | 38 | 84 |
| 102 | 5 | 7 |
| 105 | 11 | 26 |

Natural alternating, symmetric and projective actions
which are doubly transitive need not be screened. An action
with fewer than two self-paired non-diagonal orbitals is
also impossible. All remaining entries are constructed
from the pinned catalogue, checking exact subdegrees.

At 99 and 106 only the alternating and symmetric actions
occur. At 104 all entries are doubly transitive. At 101,103,107
the prime-degree affine actions cannot realize the twin
swap fixing five vertices, and the only other entries are
natural alternating and symmetric. These eliminate all
primitive possibilities for 99--107.

The following table covers all possible imprimitive shapes,
writing (m,b) for block size and block count.

| Order | Shapes |
|---:|---|
| 99 | (3,33), (9,11), (11,9) |
| 100 | (2,50), (4,25), (5,20), (10,10) |
| 102 | (2,51), (3,34), (6,17) |
| 104 | (2,52), (4,26), (8,13), (13,8) |
| 105 | (3,35), (5,21), (7,15), (15,7) |
| 106 | (2,53) |

Here are the details of their elimination.

* Natural A_b or S_b, b>=m+2: the pointwise-block lemma
  applies since the simple A_(b-1) has order greater than m!.
* Natural actions for (11,9), (10,10), (13,8): the
  alternative to the pointwise-block lemma would give a
  quotient A_8/S_8, A_9/S_9, or S_7, respectively, of the
  transitive local group of degree m. For prime degrees
  11 and 13 the pinned primitive lists exclude these
  quotients (all nonalternating entries have order not
  divisible by 7, and the natural alternating/symmetric
  groups have no such proper quotient). For degree ten,
  imprimitive actions embed in S_2 wr S_5 or S_5 wr S_2,
  lacking a composition factor A_9, and the primitive list
  also excludes such a quotient. When b=8 with seven
  selected blocks, A_8 cannot realize the twin
  transposition, so the only natural quotient is S_8.
* Degree b=9: affine maps of a plane over F3 fixing five
  points are identity; PΓL(2,8) fixes at most three
  points unless identity (normalize three fixed points
  to 0,1,infinity, then the map is a field automorphism).
  For b=11, affine maps fix at most one point, and the
  two other groups of orders 660 and 7920 have maximum
  three fixed points for a nonidentity element, verified
  by exhaustive enumeration. For b=33 the only
  nonalternating/projective groups lie in PΓL(2,32);
  similarly the maximum is three fixed points.
* For b=17,26,50, semilinear projective line maps fixing
  at least five points have a fixed proper subfield
  subline containing the five points. Here the relevant
  fields have sizes 16,25,49, and only one proper subfield
  has enough points (4,5,7 respectively). Two such sublines
  sharing three distinct points coincide: normalize the
  three points to 0,1,infinity. The disjoint twin swaps
  fix five selected points each and share three fixed
  points. If both fixed sets are the same subline, each
  swap fixes the points it is required to exchange, a
  contradiction. The projective line actions at b=20 (q=19) and b=10
  (q=9, even allowing semilinear maps with subfield F3)
  cannot fix five points and are excluded as well. Prime affine quotients fix at most one point.
* b=25: any nonidentity affine map of F5^2 fixing five
  points fixes a line. The fixed lines of the two twin
  swaps share three points, hence coincide, contradiction.
  The other nonalternating entries are product actions
  of groups on a 5x5 grid with orbitals same-coordinate
  and different-coordinate. Neither has a seven-clique.
* b=50: the remaining groups PSU(3,5) and its outer
  extension have subdegrees 7,42. Use the exact two-block
  lift enumeration of the six-vertex proof (matching
  signs or distinguished endpoint labels on the selected
  orbital; all other edges deleted). The size-seven
  orbital contains no seven-clique. Enumerating both
  groups separately gives only two matching lifts for
  each (invariant binary cycle space dimension one).
  All four graphs, both orientations, fail the
  common-neighbour screen.
* b=52: the remaining primitive quotient PSL(3,3).2
  has three orbitals, subdegrees 6,18,27. None has a
  seven-clique, by exact clique search.
* b=13,15,21,35: all nonalternating/symmetric entries
  fail the exact quotient filter. Enumerate ordered
  injections modulo successive pointwise stabilisers,
  requiring a single self-paired orbital and checking
  every partial isomorphism of size at least three.
  For a target twin swap, its five fixed selected
  points are chosen first; the last two must lie in
  the same orbit of their pointwise stabiliser. This
  is only a logically necessary pruning condition.
* b=34,51: the only primitive entries are A_b,S_b;
  b=53 also has prime affine groups already ruled out.
* b=7,m=15: the selected twin transposition is an
  actual transposition on all seven blocks, hence a
  primitive quotient containing it is S_7.
  Unless the pointwise-block lemma applies, the
  transitive local group of degree 15 must have S_6
  as a quotient. Imprimitive local groups embed in
  S_3 wr S_5 or S_5 wr S_3, without a composition
  factor A_6. The primitive degree-15 list leaves
  only the degree-15 action of S_6 of order 720,
  so the kernel of this quotient is trivial: the
  host action is faithful S_7 on cosets of an
  index-15 subgroup of its point stabiliser S_6.
  There are two subgroup conjugacy classes. To
  enumerate them without an assumption about the
  outer automorphism of S_6, fix a Sylow-2 subgroup
  of order 16 and generate with every order-three
  element. Any order-48 subgroup contains a conjugate
  of this Sylow subgroup, and an element of order
  three generates the entire subgroup with it (index
  three). Retain precisely the order-48 subgroups,
  deduplicate by conjugacy, construct both 105-point
  coset actions. Their 13 self-paired orbital graphs
  fail the common-neighbour screen.

This excludes all minimal witness orders 99 through 107
and proves eppa(G)>=108.

## Explicit upper witness on 119 vertices

Over F2 use the minus-type form on dimension eight,
Q(x)=x0*x1+x2*x3+x4*x5+x6*x7+x6+x7. The host is the
complement of the graph on the 119 nonzero singular
vectors with adjacency Q(x+y)=1. Choose the seven
vectors (low-to-high bit encodings)
    1,4,16,21,32,112,186.
Their only nonzero linear dependency is the sum of
vectors 0,1,2,3. In G these form the unique 4-clique;
any partial isomorphism preserves this dependency.
Thus the partial linear map preserves all linear
relations and quadratic values, and extends by Witt's
lemma to an orthogonal automorphism. The script
verify-seven-upper119.py verifies the explicit counts,
adjacencies, linear dependencies and unique clique.

## Reproducing the checks

The pinned PrimGrp input is data/gps1.g at upstream commit
4ce779157c2a89b2ef513caf1efb2afb905baf2b, SHA-256
4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d.

    python scripts/exclude98-exact.py
    python scripts/exclude99.py gps1.g
    python scripts/seven-quotient-filter.py gps1.g
    c++ -O3 -std=c++17 scripts/screen-seven.cpp -o /tmp/screen7
    for n in 100 102 105; do
      python scripts/primitive-seven.py gps1.g /tmp/p$n.txt $n $n
      /tmp/screen7 /tmp/p$n.txt 'F~r??'
    done
    python scripts/block50.py gps1.g /tmp/b50.txt
    /tmp/screen7 /tmp/b50.txt 'F~r??'
    python scripts/block52.py gps1.g /tmp/b52.txt
    python scripts/faithful105-all.py /tmp/f105.txt
    /tmp/screen7 /tmp/f105.txt 'F~r??'
    python scripts/verify-seven-upper119.py

The C++ screen returns failure on a hit or cap. No census
of all graphs of these orders was performed. The next
unresolved witness order for this target is 108. The
three outstanding global upper-bound pairs are still
not resolved by the targeted geometric searches.
