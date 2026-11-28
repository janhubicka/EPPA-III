# Reconstructing Theorem 9.1 (28 November 2026)

The local November 22 proof package was not recovered. This branch restores the
existing hereditary/minimal-obstruction and invariant-fibre sources from PRs
383 and 386 and adds the positive Taylor argument. New declarations are not
certified until exact-head CI passes.

Independent exhaustive C++ regression (not Lean; no external graph database):
the rook graph has 1152 automorphisms, 61 positive subset orbits, 4 maximal
positive orbits and one minimal obstruction (mask 3091, K2 + P3).
The Clebsch graph has 1920 automorphisms, 57 positive subset orbits, 6 maximal
positive orbits and one minimal obstruction (mask 5187, K2 + 3K1).
The Schläfli graph has 51840 automorphisms, 1069 positive subset orbits,
22 maximal positive orbits and two minimal obstruction orbits (masks
65567, 16779743, sizes 6 and 10). The six-point obstruction is K6 minus one
edge; the ten-point one has 26 edges. Its identification with the paper
figure still needs to be verified. No subset of any maximal positive
representative is abstractly isomorphic to either relevant bad representative.
The computed finite regression does not replace kernel-checked certificates.

Next: complete the arbitrary-selection triangular criterion, named Taylor
examples and finite Lean certificates. Do not mark Theorem 9.1 as released
on the basis of this intermediate branch.

## Reproduce the finite regression

From the repository root:

```sh
g++ -O3 -std=c++17 checks/section9_rebuild.cpp -o /tmp/eppa91
mkdir -p /tmp/eppa91-results
for graph in rook clebsch schlafli; do
  /tmp/eppa91 "$graph" > "/tmp/eppa91-results/eppa91_$graph.txt"
done
python3 checks/section9_obstruction_types.py /tmp/eppa91-results
```

Observed finite graph-type checks: rook 350 positive subsets, Clebsch 552,
Schläfli six-point 70906 and ten-point 39116; zero matches to the respective
bad representative in each test. The two Schläfli graph6 encodings in the
local labelling are `E~|w` and `I~}AHKFxw`. No half-order assumption is used.
The searches were completed locally, not in GitHub Actions.

## Second reconstruction batch

The first CI build (run 46172049919) compiled the recovered infrastructure
but failed on the two final rewrites of the composite embedding in the
new Taylor proof. These now use the standard `f.trans e` expression.

The triangular uniform-focus criterion is implemented for every actual
selection and ambient order at least five. If no root triangle is
selected, use the existing triangle-free theorem. If no three-edge
star is selected, any intersection of three or more distinct edges
is empty, pair intersections are determined by adjacency, and the
previously proved intersection-profile permutation lemma applies.
The printed two-obstruction formulation is equivalent at paper level:
if a selected root triangle meets a selected star, an additional
selected edge incident with a vertex of the root triangle yields
a diamond. Otherwise the triangles are disjoint. In a diamond the
two triangles have different focus types: two intersecting edges
identify their shared endpoint, and a third adjacent edge not
containing that endpoint is the unique closing edge. The exact Lean
bridge to these two forbidden induced configurations, and the small
ambient orders, remain to be implemented.

The exact R4 criterion is implemented directly, not by a large
finite search. A parallel matching uses every coordinate on the
varying axis. A point outside its two lines meets exactly one of
its four points, producing the forbidden path plus edge. If there
is no such point, an opposite matching cannot exist in the two
lines. Conversely the two edges of the induced path have different
directions, so pairing them separately with the disjoint edge
produces conflicting matchings. This reduces the only finite check
to exhaustion of four distinct coordinate values.

For the three labelled finite obstacles, the following selected
tuple pairs have the same induced adjacency matrix but different
ambient common-neighbour counts (left 0, right 1):

| Host | Left tuple | Right tuple |
|---|---|---|
| Clebsch | 12,10,6,0 | 1,6,10,12 |
| Schläfli O6 | 1,2,3,4,16 | 4,3,2,1,0 |
| Schläfli ten-point | 6,7,8,11,24 | 4,3,2,1,0 |

These facts were recomputed locally by enumerating all ordered
subtuples of the obstruction representatives and comparing ambient
common-neighbour counts. They are encoded as small `decide` goals
and an abstract non-extension lemma. They certify non-extension
for selections containing those *labelled* subsets once Lean CI
passes, not yet for every isomorphic embedding. Positive finite
certificates and orbit coverage are still outstanding.

All new Lean statements in this batch await CI. No TeX edited.

## Structural replacement for the finite search

See [Structural proofs of the Clebsch and Schläfli obstacle criteria](section9-clebsch-schlafli-structural-20261128.md).
This supplies paper-level proofs of both full arbitrary-selection criteria,
with no exhaustive search assumption. The two model proofs share the
existing intersection-profile permutation lemma. The ten-point graph is
explicitly identified with the independent regression mask; the paper's
figure remains to be compared. Lean formalization of the new structural
arguments is a separate task.

The second CI run 46172472305 compiled the repaired Taylor module and
reported only the pair-filter rewrite error in TriangularUniformFocus.
The next commit attempts the localized change-of-goal repair. No successful
consolidated axiom audit is claimed yet.

## Shared coordinate infrastructure

The standalone structural note is now on main, in
`notes/clebsch-schlafli-obstacles.tex` and its annotated Markdown version.

The third CI run 46173034502 reported a single triangular filter
definitional-equality failure; the other required targets compiled.
Instead of attempting further changes of the same elaborated filter,
we now use an explicit coordinateIntersection definition and membership
lemmas. The new bounded-intersection theorem reconstructs all intersection
cardinalities from subfamilies of at most r+1 members, by choosing one
member and an exclusion witness for every point outside the total
intersection. This applies with r=2 to all three structural proofs.
The triangular uniform-focus proof now uses this same interface.

The new Clebsch coordinates give the explicit 16 labels, bounded-set
bijection, adjacency and intersection formulae, and the coordinate
permutations and translations. The new Schläfli coordinates give the
27 labels and the three local adjacency rules of the structural note.
The small finite formula checks are confined to those explicit coordinate
models; there is no finite decision over all selected graphs.

New Lean declarations await CI. Remaining: prove the full uniform
independent-four-set criterion and coset reduction in Clebsch, the
Schläfli local symmetries and uniform-five-clique criterion, and the
mixed-clique obstruction reduction. The final arbitrary-selection
theorem surfaces and the manuscript figure identification remain open.

## Clebsch structural extension batch

CI run 46173459489 compiled BoundedIntersectionProfiles and
TriangularUniformFocus. The only failing modules were the two new
coordinate files: doc-comment placement before scoped set_option in
ClebschCoordinates, and an over-broad rcases/try sequence in the
Schläfli decidability instance. This batch corrects both.

ClebschFourProfile introduces the independent-four-set and
common-neighbour predicates, proves their invariance under ambient
automorphisms, and implements the anchored extension theorem and
sufficiency of uniform status for arbitrary selected subgraphs.
Only the local triple-intersection identity uses a finite decision
on 16^3 coordinate triples; the extension itself is structural and
uses the compiled bounded-intersection theorem. The uniformity
necessity and the forbidden-graph equivalence still require Lean proofs.
The new declarations await exact-head CI.

## Full Clebsch criterion and Schläfli local symmetries

Run 46174962068 reached the ClebschFourProfile module with only
two proof steps failing: application of the automorphism hypothesis
as a simp lemma, and the final inverse-translation simplification.
This also confirms compilation of both earlier coordinate modules.
Both failures are addressed in this batch.

ClebschObstacleFull now implements necessity and sufficiency of
uniform independent-four-set status and its equivalence to avoiding
an induced edge plus three isolates. The normalization of an edge
and of a noncommon independent four-set uses translations and
explicit coordinate permutations. The only new finite decisions
are local label identities, rooted tuples and the canonical
four-point plane / eight-point crown. No decision over all selected
subgraphs, partial automorphisms, or ambient group elements is used.

SchlafliLocalSymmetries implements the coordinate permutations
and even sign shifts from the standalone proof, preserving the
label validity and adjacency conditions. The parity check is on
two subsets of the five-coordinate space. Vertex transitivity,
ordered-edge normalization, and the structural five-clique
extension and mixed-clique reductions are the next Lean targets.

The exact-head build and axiom audit are still required. No
manuscript marks changed.

## Rooted Schläfli extension and ordered-pair normalization

SchlafliRootedExtension implements the size-at-most-two supports
and types of vertices after an adjacent pair is normalized to
(a_6,b_6). The local pair and triple cardinality identities were
independently checked on 729 pairs and 19683 triples in Python.
The new Lean proofs use local decisions for these identities
and the already compiled bounded-intersection theorem for the
actual coordinate extension. They also prove necessity of uniform
five-clique extendability using the general obstruction lemma.

SchlafliNormalization implements vertex and ordered-edge
normalization by the two explicitly given double-six involutions
and local coordinate shifts/permutations. The two involutions were
independently checked against all adjacency pairs.

Next: handle independent partial maps, transfer the rooted
extension theorem back to arbitrary selected graphs, and prove
the mixed-five-clique reduction to O6 and X. All new Lean work
awaits CI; these are not yet full checked Schläfli criteria.

## Arbitrary Schläfli partial-map extension

SchlafliUniformFive implements the global equivalence between EPPA
and uniform extendability of actual five-cliques, by normalizing an
ordered adjacent pair when present, and otherwise an independent
pair. The unique third nonneighbour of vertices 5 and 6, distinct from
those anchors, is vertex 16 (independently checked from the double-six
adjacency rules). The general positive proof uses the rooted
intersection-profile extension and transports the selected five-tuples
through the source and target normalization automorphisms.

This batch is an implementation pending exact-head CI. The remaining
Schläfli target is the reduction of the uniform-five criterion to
the two printed forbidden configurations. The identification of X
with the actual manuscript figure remains a separate source check.

### Local check of the remaining mixed-clique reduction

In the normalization A = {0,1,2,3,4}, excluding the five vertices
c_{i6} leaves 22 permitted vertices. An independent Python enumeration
of five-cliques of these 22 vertices found 90 nonextendable cliques,
in six orbits under the five-coordinate permutations fixing A setwise:

| Representative T | Orbit size | Members of A outside T with four neighbours in T |
|---|---:|---|
| 0,1,2,5,24 | 10 | 3,4 |
| 0,5,17,18,19 | 20 | 2,3,4 |
| 0,6,17,18,21 | 20 | 4 |
| 5,11,12,13,17 | 10 | 3,4 |
| 6,7,8,11,24 | 10 | none (X) |
| 6,11,17,18,19 | 20 | 0 |

The table confirms the structural case analysis in the note:
the first, second, third, fourth and sixth rows force an O6,
and the fifth gives X. This computation checks only the local
normalized five-clique patterns, not EPPA on selected graphs.
A Lean proof of the reductions is still outstanding.

## Mixed-five-clique sufficiency batch

CI run 46177732502 passed the complete build, axiom audit, and
placeholder rejection for the full uniform-five criterion. The new
SchlafliObstacleReduction module uses that theorem and normalizes an
ordered extendable five-clique to A without any automorphism enumeration.
The abstract O6 and X patterns explicitly concern actual selected
vertices and transport through the normalization automorphism.

The normalized local double-six proof uses a covered increasing-clique
enumeration (coverage proved by erasing the maximum). A kernel-decision
certificate checks the 272 five-cliques of the 22 permitted vertices.
The independent local Python check found 90 nonextendable cliques, of
which 80 yield O6 and 10 yield X. The ten X configurations are explicitly
encoded by choosing the two omitted indices of A. This is the finite
local case analysis in the standalone English proof, not a search over
all selected subgraphs or their partial automorphisms.

The new final sufficiency theorem is implemented pending CI. Still
needed: prove both forbidden patterns force mixed extendability in all
actual embeddings, and identify X with the original manuscript figure.
No manuscript marker changed.

## Converse for the two abstract Schläfli obstructions

The new SchlafliObstacleFull module implements both necessity arguments
and the final arbitrary-selection equivalence schlafli_eppa_iff_no_O6_X.
An ordered edge in the common four-clique of O6 is normalized to (5,11);
the remaining four vertices lie among its ten common neighbours.
An independent check of the local patterns found 240 ordered rooted
diamond configurations, all with opposite extension status.

For X, normalize the first two vertices of the first five-clique.
The vertex w adjacent to the first three and not the last two forces
the first five-clique to be extendable; all 120 rooted configurations
satisfy this. The existing structural extension theorem then normalizes
the entire first five-clique to (0,1,2,3,4). Its five cross-adjacency
signatures uniquely determine the opposite vertices (6,7,8,11,24);
their five-clique has no common neighbour. These are local coordinate
checks only, not a search over EPPA selections or automorphism groups.

The final Lean statement now treats all actual embeddings of both
abstract forbidden graphs, not just labelled representatives.
New code still awaits CI. The identification of X with the actual
manuscript figure and the other remaining Section 9 clauses are
separate tasks. No manuscript markers changed.

## Literal triangular obstruction criterion

TriangularLiteralObstacles implements the precise induced diamond
criterion and the disjoint mixed-focus two-triangle criterion.
If an extra selected edge meets a root triangle in exactly one point,
the four selected pairs induce a diamond. In a diamond-free selection,
the only edges incident with a root triangle point are its two edges
through that point. Consequently a selected three-edge star must be
disjoint from every selected root triangle. Conversely the two
triangles of a diamond have different focus types: their shared edge
determines the unique centre, and the only possible third edge not
through that centre is the closing edge of the root triangle.
The argument is structural and uniform in the ground set, not a
finite test for several orders. The final n >= 5 theorem is assembled
with the verified uniform-focus characterization.

This batch awaits CI. Small n <= 4 and concrete Taylor examples still
need the exact source-facing statements. The Schläfli figure comparison
is also still outstanding.

The small-order triangular clause is implemented separately.
For at most three ground points, disjoint two-sets would give four
points, so the host is complete. For four points, the three
complementary pairs of edges of K4 give the six-vertex complement of
3K2. Only the explicit six-vertex table uses finite decision.
Homogeneity and arbitrary-selection EPPA follow from the existing
clique-union, complement and heredity lemmas. CI pending.

## Named Taylor examples and homogeneous exception

The new NamedTaylorObstacleCertificates module uses the already
formalized one-point induction. The potential fixed points for a
map a -> b split into two classes by adjacency discrepancy. A compatible
fixed set lies in one class; it suffices to have a mover fixing that
class pointwise. Independent finite search in JavaScript produced
15 involutions on the six-point base and 30 on the ten-point base.
All 60 and 180 ordered-pair/class requirements respectively are
covered. Their explicit tables are checked in Lean, without searching
partial automorphisms. This also implements a proof of the
NamedTaylorFiniteChecks input of the main classification, which was
previously supplied as a hypothesis. Pair invariance follows from
the intrinsic-mate even-coverage lemma.

CrownExceptionalObstacles gives structural proofs for every crown
K_{n,n} minus a matching, n >= 3, and the homogeneous 2K_n exception.
No enumeration depends on n. The concrete base-model criteria for the
icosahedral and Johnson doubles are implemented; their graph-model
identifications remain a separate Lean target. CI pending.

The named host identification is now implemented in
NamedTaylorModelIsos: an explicit bijection to the two-pole/two-ring
icosahedral graph and an explicit bijection to three-subsets of Fin 6
with intersection size two. Independent checks of the displayed
labellings against all 144 and 400 ordered host adjacency pairs passed.
Both natural pair systems are retained explicitly. The model
isomorphisms and the named homogeneity certificates await CI.

The previous consolidated CI run 46179563090 was still building when
this new batch was prepared. Publish with CI skipped at the tip to
avoid cancelling that expensive run. The named-model batch still needs
its own exact-head build and axiom audit after the previous result.

## Consolidated CI repair and faster local decision

Run 46179563090 failed in TriangularLiteralObstacles on two uses
of field notation .symm on a negated equality, and in
SchlafliObstacleReduction on elaborating the recursive clique list in
the coverage proof. The latter module took 466 seconds to process.
The dependency-blocked modules did not compile, so neither complete
triangular nor complete Schläfli may yet be marked verified.

The triangular fix explicitly reverses the equality in each proof.
The Schläfli fix factors the one-step enumeration into localChildren
and rewrites with the recurrence equation rather than trying to
change to an elaborated filter. The local enumeration and outcome
test now use a 27-row bit-mask adjacency table whose equivalence to
the original double-six adjacency is checked in Lean. A soundness
lemma translates the fast decision predicate into the original
mathematical one. The clique coverage argument and statement are
unchanged. This avoids repeatedly evaluating the original
Finset-based adjacency and avoids searching for the missing vertex
outside the five-clique.

The entire named-Taylor implementation is included in the next build.
No new claim of successful compilation or axiom audit is made.

## Second consolidated build: triangular clause compiled

Run 46180596877 reached the new modules. Its only required target
failures were NamedTaylorObstacleCertificates (two distinct proof
sites: decide could not synthesize decidability of the opaque
OddBaseTriple predicate) and SchlafliObstacleReduction (the max/erase
lemma requires its nonemptiness witness explicitly).
The literal triangular and small-order modules and the crown/2Kn
module did not report failures. The global axiom audit was not reached.

The named parity checks now unfold OddBaseTriple before deciding the
concrete Boolean equalities; the Schläfli coverage proof passes the
required nonemptiness argument. The compact adjacency table reduced
the reported Schläfli module processing time from 466s to 257s.
No additional change to the mathematical criterion was needed.

The source-facing Taylor assertion that the distinguished triple
induces exactly one edge is now also an explicit declaration included
in CheckAxioms. The main-branch provenance audit
validation/section9-schlafli-figure-provenance.md identifies the
intended X figure through the solver source and actual input.
The original archived PDF has not been inspected.

Next exact-head build includes all these fixes. Do not upgrade any
remaining manuscript markers until its build and axiom audit pass.

## Final reported compilation repair

Run 46181317583 reported exactly one failing required target,
SchlafliObstacleFull, at line 80. All the named Taylor certificates,
model isomorphisms, literal triangular criteria and Schläfli sufficiency
module had no reported build errors. The equality between the two
selected vertices was passed to the wrong inferred subtype projection.
The new proof explicitly projects the selected-vertex equality to
Fin 27 before applying injectivity of the four-clique enumeration.
This is a local typing repair; the statement and proof strategy are
unchanged. The next exact-head build and global axiom audit are required.

## Exact-head validation completed

Run 46182993591 passed all steps on a039e6eefc5cce4d4f344bc4af197cbeedf1816e.
All five Theorem 9.1 clauses now have compiled declarations and passed the
named axiom audit. PR #409 was merged into main as cc38c3469a0e15b71e376c8fc12f452f50523c07.
The merged root, CheckAxioms and final Schläfli proof have identical blobs
 to the certified head. The stricter release gate using the new lockfile
remains to be run. The Schläfli figure provenance is source-based, not
inspection of the original PDF.
