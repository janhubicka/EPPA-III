# A new lower bound: eppa(7) >= 128

**Update (6 December 2026):** The remaining gap has been closed. See [the complete seven-vertex proof](eppa-seven-exact224.md): eppa(FJY??)=eppa(7)=224, computer-assisted and subject to the final independent audit of the earlier dependencies. The preceding partial bounds are retained below as historical stages.

**Theorem (computer-assisted).** Each of the graphs F~a?? and FJY??
has EPPA number at least 128. Consequently

    128 <= eppa(7) <= 224.

This uses the six-vertex EPPA numbers 40 and 56 from the
[companion paper](eppa-six.tex), the affine-dependence obstruction,
and the preceding [block quotient exclusions through degree 63]
(eppa-seven-quotients-through63.md). Those structural results and
the six-vertex finite computations retain their independent audit
requirements. The new finite calculation has no search cap and
is completely reproducible from the pinned primitive catalogue.

## 1. Necessary conditions

Let H be a minimum EPPA witness for one of the two targets.
Restriction to the orbit of the selected vertices shows H is
vertex-transitive. If |H|<128, any proper nontrivial invariant
partition has at most 63 blocks. The preceding quotient result
therefore forces Aut(H) to act primitively.

Let E be the ordered-pair orbital containing all selected edges,
and F the orbital containing all selected nonedges. Both are
self-paired, and they are distinct. Their undirected orbital graphs
are EPPA witnesses for the selected graph and its complement,
respectively: every extension in Aut(H) also preserves both
orbitals. Write d_E,d_F for their valencies.

The graph F~a?? consists of a K4, two leaves adjacent to the
same clique vertex, and one isolated vertex. The graph FJY??
consists of a diamond, a disjoint edge, and one isolated vertex.
Their maximum degrees give d_E>=5 and d_E>=3, respectively.
In the F-orbital graph, the neighbors of the selected isolated
vertex form an EPPA witness for the complement of the remaining
six selected vertices: fix the selected isolated vertex when
extending any partial isomorphism of those six vertices.

For F~a?? the six nonisolated selected vertices are isomorphic
to the complement of E}o?, of EPPA number 40. An explicit
isomorphism to that complement is [5,2,3,4,0,1] in zero-based
labels. For FJY?? they induce EJY?, of EPPA number 56, in the
original labeling. Thus d_F>=40 and d_F>=56 respectively.
Both identifications are checked by the new script.

Since E and F are distinct orbitals,

    |H| >= 1 + d_E + d_F.

The starting orders to be considered are therefore 46 and 60.
It suffices to check primitive groups of degrees 46 through 127.

## 2. Catalogue coverage

The pinned GAP PrimGrp file gps1.g lists 885 entries in that
degree range. Every entry is processed in one of the following
ways.

* 82 natural alternating and 82 natural symmetric groups are
  doubly transitive, hence have no two distinct nontrivial
  orbitals.
* The 36 PSL, 21 PGL, 5 PSigmaL and 7 PGammaL symbolic entries
  are projective point actions, also doubly transitive.
* The 141 prime-affine groups cannot realize a nonidentity
  permutation fixing five selected points, as required by a
  twin transposition.
* The 259 odd-characteristic affine entries have degree below
  128. Their affine dimension is at most four, since 3^5=243.
  The admissible-dependence-support lemma gives dimension at
  least five for both targets, excluding all of them.
* The remaining 252 entries are reconstructed and their
  orbitals tested explicitly. These include binary affine
  degree 64 (using the row-vector convention for the supplied
  matrices), explicit permutation generators, diagonal and
  product actions, and the symbolic set actions.

For the symbolic alternating/symmetric set actions, generate
the underlying permutations on the ground set and apply them
to all k-subsets. For the projective-line pair-set actions,
the underlying fields are the primes 11 and 13. Generate
PSL(2,q) by translation and negative inversion, and add
multiplication by a primitive element of the field for PGL.
The degree and induced permutations are checked.

Every explicit catalogue entry reconstructed by the script
has all its subdegrees checked, with multiplicity, against
the catalogue. Each orbital is obtained by a breadth-first
search on ordered pairs under the generators. Transitivity,
regularity, and symmetry of the self-paired orbital graphs
are checked. No enumeration of the whole automorphism group
is required.

## 3. Exact placement test

For each ordered pair E,F of distinct nontrivial self-paired
orbitals meeting the two valency bounds, search for an injective
placement of the seven selected points. The edge pairs must
occupy E and the nonedge pairs F.

For each nonempty subset of the selected seven vertices,
compute its canonical induced graph type by exhaustive
permutation of the subset. In each of the two orbital graphs,
the number of common neighbors of a selected subset must
depend only on that type, since partial isomorphisms extend.
During a recursive placement keep the already determined
common-neighbor counts and enforce all these equalities.
The two orbital graphs are tested separately.

The first selected point can be fixed at host vertex zero
and the second at the least available point in its required
orbital, by transitivity on that ordered-pair orbital.
All later choices are enumerated. The next candidate is
intersected with the required orbital neighborhoods of every
already selected vertex. All neighbor intersections and
counts use exact integer bitsets.

If two entries give exactly the same labelled orbital-pair
graphs for a target, the same necessary-condition test
suffices; redundant tests are skipped. There is no bound
on the number of recursion nodes or the depth other than
the seven selected vertices. The script asserts that no
full placement is reached.

The results are:

| Target | Distinct orbital-pair tests | Accepted recursion nodes | Full placements |
|---|---:|---:|---:|
| F~a?? | 83 | 135286 | 0 |
| FJY?? | 39 | 112063 | 0 |
| Total | 122 | 247349 | 0 |

All primitive witnesses below order 128 are therefore
excluded. Together with the imprimitive exclusions through
63 blocks, this establishes the theorem.

## 4. Reproduction

Run

    node scripts/seven-primitive-below128.mjs /path/to/gps1.g

with the same pinned upstream revision
4ce779157c2a89b2ef513caf1efb2afb905baf2b and SHA-256 as earlier
notes. The complete computational body was executed against
the pinned catalogue content in a JavaScript runtime. All
assertions passed; the Node file-reading and SHA-256 wrapper
was omitted from that execution. The check now also asserts
the exact entry counts and search totals.

The older upper-bound certificates remain unchanged.
In particular the exact 119-point example is not extremal.
The next numerical task is to exclude or construct witnesses
of order 128 and above for the two hard targets, or to obtain
a different upper construction.

No new census, data branch, or publication was modified.
