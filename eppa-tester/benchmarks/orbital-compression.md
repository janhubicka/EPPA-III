# Orbital compression and shared EPPA witnesses

The complete source census up to order 47 contains 100,720,391 graphs.
With an 800 MB publication gate, the budget for a fully regenerated
archive is under 8 bytes per graph before accounting for the rest
of the website. Existing archives are around 120–145 bytes/graph.
A byte-exact historical archive and a mathematical (up to relabelling)
archive are different requirements.

## Structural coding

Fix a transitive permutation action P. Every P-invariant graph is
a union of unordered pair orbitals; each orbital meets vertex 0,
so there are at most n−1 of them. One mask of at most n−1 bits
specifies the labelled graph in the shared action coordinates.
Complement toggles the mask. Degree, connectivity and primitivity
can be computed from the action and selected orbitals.

If P=Aut(H), an EPPA selection cannot use two different edge
orbitals, or two different nonedge orbitals: the corresponding
two-point map would not extend. Thus it meets at most two orbitals.
For a set S meeting at most two orbitals, let its intrinsic property
be that all partial maps preserving the restricted orbital colours
extend to P. For any orbital mask H for which P is the full
automorphism group, S is EPPA exactly when it has this intrinsic
property and the two used orbitals, if any, receive opposite
adjacency colours. With one or zero used orbitals there is no
colouring restriction.

Proof: necessity is the two-point observation and the inclusion of
orbital-preserving partial maps among graph partial automorphisms.
Conversely when the used orbitals are distinguished by adjacency
(or only one is used), graph partial isomorphisms are precisely
the orbital-preserving partial maps. Apply the intrinsic property.
This also works as a sufficient construction for any chosen subgroup,
but the necessity and exact table reuse require the full group.

For a family of computed graphs with the same full action P, collect
the union of their maximal selection orbits in shared coordinates.
For each graph, discard candidates with incompatible orbital colours,
then discard those properly contained (up to P) in any remaining
candidate. The result is exactly that graph's full maximal orbit list:
each retained candidate is EPPA, and every original maximal orbit
is present in the union. Two-orbital maximal candidates need not be
compared across distinct pairs of orbitals, since an extension cannot
introduce a third orbital. Monochromatic candidates may require
containment tests against several two-orbital types. This is an exact
compression of the computed family, not a proof of completeness for
uncomputed colourings.

For a regular full action, no three-vertex selection can be EPPA:
every three-vertex graph has a partial automorphism swapping two
vertices and fixing the third, whereas a regular action has trivial
point stabilizers. A pair is EPPA iff it can be swapped by an
involution. In group coordinates this yields one orbit per nonidentity
involution, or the singleton orbit if there is none. No per-graph
witness description is needed. More generally, if mu<=2 for any
transitive graph, its full maximal list is computable from its full
automorphism group and the swappable pair orbitals; only a certificate
of the upper bound is needed. Neither statement assumes the
existence of a regular subgroup implies a regular full action.

## Measured pilot

Use deterministic hash-selected complete detail chunks from the pinned
archives for orders 32,36,38,39. For the byte-exact variant replace
the graph6 matrix by the first neighbourhood row and transitive
transport, intern original generator lists, selection masks and
labelling permutations, and reconstruct every original pair payload.
For the semantic variant use a cheap BFS normalization of group
generators, exact finite group closure up to 384 elements, and the
orbital mask. Group dictionary merging is by an identical full
closed action (or identical generator list for larger groups),
never merely by order or group invariants. This normalization
is not optimal conjugacy recognition and is deliberately conservative.

For small groups collect shared maximal templates and verify
reconstruction of every original maximal-orbit list under the
checked relabelling. For large groups fall back to a dictionary of
exact relabelled selection lists. Report recipes, optional source
ordinals, existing five-byte browse index and source-dependent
witness-only sizes separately, using gzip and Brotli. The source
ordinal points to the pinned original checkpoint pair order. It
does not by itself replace the old source graph6 lookup or restore
arbitrary original label choices.

The semantic pilot verifies the witness-table identity on the sample;
its binary size estimate is not yet a production reader or a
complete archive. No data are deleted, no hosting changes, no
uncomputed huge even order is started. Any future replacement needs
a complete independently decoded audit and a stable identifier/legacy
link strategy. In particular do not present graph-level size
compression as retaining original JSONL bytes if labels were normalized.

## First successful measurement (47524956026)

49,152 graphs, in 24,576 complementary groups, from 96 deterministic complete detail chunks. Every original pair payload reconstructed exactly in the dictionary test. Every normalized graph reconstructed from its orbital mask, and every maximal orbit list from a small closed-action template (or the large-group exact-list fallback). The recipe binary stream was measured but is not yet a production file format with a separately implemented decoder. The results are in [orbital-compression-pilot.json](orbital-compression-pilot.json). All figures below are bytes per graph, including both complementary orientations.

| Order | Current gzip details | Exact dictionary Brotli | Semantic recipe Brotli | Recipe + source ordinals + browse Brotli | Normalized action entries | Regular full action |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 125.37 | 83.39 | 15.82 | 17.31 | 2735 | 86.9% |
| 36 | 138.45 | 87.20 | 10.49 | 12.16 | 1460 | 91.3% |
| 38 | 121.48 | 68.34 | 1.91 | 3.46 | 72 | 79.1% |
| 39 | 113.99 | 55.13 | 2.77 | 4.09 | 208 | 4.2% |

The sample intentionally covers whole chunks and therefore has clustered
occupancy distributions. The rare exceptional maximal selections are not
fully represented. Do not extrapolate the 38/39 ratios blindly to 40–47.
The exact variant retains original payloads but is not competitive with
semantic normalization for the 8-byte target. The remaining major
obstacle is arbitrary historical vertex labellings and generator lists.

## Canonical action dictionaries, rather than BFS normalization

Holt–Royle Table 1 (https://arxiv.org/abs/1811.09015) gives only 56
transitive group conjugacy classes of degree 46, 2,113 of degree 44,
9,491 of degree 42, and 315,842 of degree 40. These are upper bounds
for the number of distinct full graph automorphism actions. The large
even orders thus have very different action/graph ratios. The existing
BFS normalization is intentionally not a group-conjugacy normal form.

For P=Aut(H), P is the exact colour-preserving automorphism group of
its partition of unordered vertex pairs into orbitals: preserving the
orbitals preserves the graph, and P itself preserves all orbitals.
Hence conjugacy of such full actions can be checked by the isomorphism
of a three-coloured incidence graph, with one class of original
vertices, one class of unordered pair vertices, and one class of
orbital vertices. Each pair vertex is incident to its two endpoints
and its orbital vertex. Orbital vertices may be permuted. A canonical
labelling of this incidence graph yields common action coordinates,
and its automorphisms induce the normalizer of the full action.
Use exact group-conjugacy identification or this incidence
canonicalizer, with a fast path for common regular groups. Compare
every new key against the original action; do not merge on a group
order, orbit lengths or abstract group isomorphism alone.

For graphs whose full action is fixed to P, two orbital masks
represent isomorphic graphs iff they are equivalent under the
normalizer of P. Thus a sorted list of canonical masks is an exact
isomorphism-class catalogue. A succinct sorted-set encoding (e.g.
Elias–Fano) can be cheaper than fixed-width masks; measure its actual
bytes. One can also test graph generation via orbital masks and
normalizer reduction, then certify the full automorphism action,
potentially avoiding many repeated generic solver computations.

Stable identity and lookup are separate problems. A recipe URL can
use action ID + orbital mask; an arbitrary original graph6 URL needs
canonicalization and an action/mask mapping or an independently
verified bridge. Source ordinals point into the exact old checkpoint
and are not by themselves a complete historical label decoder.
Keep existing exact archives and links until a fully decoded
migration audit succeeds. A source-dependent archive can instead
refer to the original immutable Holt–Royle corpus, but then it is
not a standalone catalogue and would require that external input.

Next test: canonicalize the actual full actions (especially 32 and 36),
then run a complete order-38 semantic round trip with group table,
sorted masks, every witness orbit, source provenance and real browser
lookup. Measure the data plus search structure before committing to
orders 40–46. No larger census was started by this experiment.

## Implementation of exact action coordinates

`action-index` canonicalizes the three-coloured orbital-incidence graph with nauty. A canonical partition of the unordered pairs, with orbital names reassigned by first occurrence, identifies full graph automorphism actions exactly up to conjugacy. The experiment deliberately avoids this assertion for a merely chosen transitive subgroup. `orbital-recipes.mjs` defines a versioned binary action dictionary and sorted-mask blocks, with a browser-compatible decoder and reconstruction of graph6, group generators, maximal selection orbits and browse facts. A large-group fallback stores exact transported selection lists rather than enumerating an enormous full group. No public archive is changed.


## Computing tables independently of the graphs

For a fixed full action, define an intrinsic selection to have all
partial orbital-colour-preserving bijections extend to the action.
Restrict to selections with at most two unordered pair orbitals.
The intrinsic property and this restriction are hereditary, and the
action preserves both. Enumerate their orbits by growing positive
sets one vertex at a time and checking exact extendibility. It is
enough to retain the maximal sets within each one-orbital or
two-orbital class, and the singleton only if no successful pair
exists. Every intrinsic set lies in one of these retained sets using
the same orbital colours (or a pair if it starts as a singleton).

Given any graph whose full group is the action, filter the table by
colour compatibility and remove contained sets, up to the action.
This recovers all maximal EPPA orbits: a maximal EPPA selection is
intrinsic and has at most two orbitals. If it is not maximal within
its own class, a strictly larger compatible intrinsic set contradicts
maximality. Conversely every retained compatible set is successful.
This is a way to compute a group-level table without collecting any
graph-level results first.

The new bounded oracle uses explicitly closed small groups. It
carries the exact subset of group elements extending each partial
map. Its breadth-first orbit search has a fail-closed operation
budget. The test compares every colouring in a range of small
actions against an independent brute-force graph-relative EPPA
test on every nonempty subset. Large groups and exhausted budgets
are not declared solved; an exact graph-level list fallback remains
available. This is a separate research improvement, not yet a new
production solver.

## Canonical action archive: successful complete conversion (47528654498)

The exact canonicalizer and binary reader passed the four earlier samples and the entire order-38 archive, covering 814,216 graphs in 407,108 complement groups. This time the files were actually encoded, read back and decoded. The decoded graph6 in action coordinates, every maximal orbit representative and browse facts matched their independent source-derived certificates. The 7,634,839 representative witness orbits are counted once per complementary group. The original source pair archive remains authoritative for exact historical labels. The following measurements include actual gzip file sizes; the Brotli column is an estimate on those same payloads, not an already deployed browser format.

| Order | Scope | Graphs | Actions | Original gzip details (bytes/graph) | Gzip recipes (bytes/graph) | Gzip with ordinal, browse and manifest (bytes/graph) |
|---:|---|---:|---:|---:|---:|---:|
| 32 | sample | 12,288 | 224 | 125.370 | 3.438 | 9.280 |
| 36 | sample | 12,288 | 72 | 138.454 | 2.458 | 5.467 |
| 38 | sample | 12,288 | 3 | 121.476 | 1.693 | 3.418 |
| 39 | sample | 12,288 | 8 | 113.987 | 1.315 | 2.843 |
| 38 | complete | 814,216 | 13 | 123.565 | 1.476 | 3.184 |


Order 38 uses only 13 exact canonical full actions, and 755,776
of its graphs have regular full actions. The measured gzip archive
uses 1,201,725 bytes for the dictionary and recipes and 2,592,066
bytes including source-group ordinals, browse index and manifest.
The corresponding Brotli estimates are 625,476 and 2,055,992 bytes.
The 240 graphs outside the explicitly closed small-group path use
exact lists; no mathematical information is replaced by a heuristic.
The read-only native relabelled lookup test passed 128 queries in
each of the five runs (640 total), checking the actual returned
isomorphisms. This lookup uses the original certified full group
generators transported to the query labels; a standalone browser
still needs to obtain those generators from the input graph.
The source ordinal stream is not a decoder for exact historical
labellings. Neither old data deletion nor a production site switch
was attempted.

The intrinsic solver passed 70 exhaustive comparisons of all
orbital colourings for eleven independent small action examples.
This is group-relative EPPA, including actions which may not be the
full group of a particular colouring. Next verify independently
computed intrinsic tables against all closed actions in the complete
archives, and implement actual browser automorphism extraction and
normalizer lookup before any archive migration.

## Independent order-38 verification (47529425591)

The full browser-and-intrinsic pilot passed on 5 December. Independently
computed tables agreed on 406,988 of 407,108 complement groups (813,976
of 814,216 graphs): one regular action and four explicitly closed
nonregular actions, with no exhausted intrinsic budgets. The remaining
120 groups in eight large actions use exact source-derived lists, not an
independent intrinsic computation. Chromium opened the complete browse
index in about 166 ms on the CI runner, checked nine detail records and
loaded only four recipe blocks, with no old-catalogue or source-ordinal
requests during browsing. These timings describe that runner only.

A new shared browser-compatible graph6 lookup layer accepts a backend
which computes the **full** automorphism action and canonically labels
its orbital incidence partition, then checks every returned generator,
transports the partition, and verifies the complete final isomorphism.
It batches candidate masks by compressed block, checks both complementary
orientations, and reports a budget exhaustion as unresolved rather than
absent. A native backend calls graph-index and action-index; this removes
the caller-supplied generators from the previous lookup test. A browser
WebAssembly backend is still needed before an arbitrary-input browser
lookup can replace production graph6 search. The current test fixture
checks relabelled masks, complements, nontrivial normalizer orbits, lazy
block loading, invalid backend results, and budget exhaustion.

The full native graph6 lookup run (47530694157) passed 152 independently
relabelled inputs covering all thirteen actions, including both orientations
of every action. The largest traversed induced mask orbit had 342 states.
No input carried source generators. The new WebAssembly pilot uses the
same native C++ routines with Emscripten and tests all actions from real
Chromium; it does not publish or delete any data. A successful pilot must
also establish that the 32-bit WebAssembly build uses the same canonical
orbital coordinates as the native archive builder.
