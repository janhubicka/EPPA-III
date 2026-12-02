# EPPA witness explorer

This static application uses the complement-complete EPPA witness census.
No Python service, npm installation or database server is required.
The browser performs exact induced-subgraph searches and bounded coherent
EPPA checks in Web Workers. The build uses the existing Python classification
checker to precompute the half-order theorem cases.

## Publish / run locally

The website build workflow checks out the current version of
`eppa-catalogue-data`, validates the browser algorithms, prepares exact
classification sidecars, and publishes the static files to `gh-pages`.
GitHub Pages uses **GitHub Actions** in Settings → Pages. The development
workflow builds and tests the static site; the default-branch workflow
`deploy-eppa-pages.yml` deploys that exact successful artifact. This respects
the default Pages environment's branch restrictions without merging the
development branch into main.

Download the website artifact (ZIP), unpack it, and serve the directory:

```sh
python3 -m http.server 8000
```

Open http://localhost:8000. The catalogue and sidecars are served alongside
the HTML; opening the HTML with file:// will not work with ES modules and
Web Workers.

## Mathematics and limits

* An order/size ratio search filters the stored maximal EPPA selections.
  A graph6 extension query searches for induced copies inside them, not
  merely identical maximal graph6 strings. Both complement orientations are
  searchable. A lookup of graph H permits isomorphic relabellings.
* The paper's cases are computed by the existing Python classifier, both
  for the outer graph and for each recorded maximal witness meeting the
  half threshold. For a certified proper subset above the threshold, only
  the hereditary cases 1, 2, 4(h), 4(i), 4(k) are inherited from the maximal
  witness. Unchecked or incomplete cases are explicitly labelled.
* The actual selected vertex set determines EPPA. Any subset of a known
  maximal EPPA selection, or of its ambient automorphism image, is EPPA.
  Custom selections are checked against the maximal-witness orbits.
* For a known EPPA pair, coherence holds iff the restriction map from
  the setwise stabilizer in Aut(H) to Aut(H[D]) splits for every subset
  D of the selected graph. One D per ambient orbit suffices by EPPA.
  The browser enumerates the automorphism group of H from the stored full generators
  and searches for a subgroup section of each restriction. It verifies
  consistency of all generator products, not only element orders.
  Equal-clique unions and complements have an elementary coherent
  extension; a canonical generalized clique-cover half has an explicit
  coherent extension by simultaneous block/coordinate permutations.
  An isomorphism of H with the selected vertices marked is required before using this last shortcut.
  Positive coherence is hereditary. A negative result includes the
  obstructing D and explanation; a time/group-size limit is unknown.
* Orbit expansion and score sorting are bounded in the browser; the UI
  reports when the choices are only a sample. The C++ drawing score is
  ported verbatim in `core.mjs` (crossings, distance to vertices, unique
  lengths/angles, horizontal/vertical bonuses, coincident points,
  bottom edge, goodness weights). Query display transports one chosen
  query embedding per maximal representative; it is not exhaustive
  enumeration of all query embeddings within a maximal orbit.
* Layouts can be dragged, weighted, saved as JSON and exported as SVG.
  The JSON layout is tied to the exact labelled graph6 string.

The data snapshot and classifier statuses are part of the website archive.
It is not a Lean proof or an unconditional validation of the paper.

## Shareable examples and structural coherence

A URL with `?host=<graph6>&vertices=0,1,...` restores the exact labelled
selection and checks it. The share button generates this URL. Graph H must
have the original catalogue labelling: an isomorphic lookup with a different
labelling does not silently reinterpret the vertex labels. The individual graph examples include the non-coherent C4 and a crown graph. The footer identifies
the immutable catalogue snapshot.

Crown graphs and pentagon blow-ups have constructive coherent extensions
for each of their maximal witness orbits, and hence every subset. For crowns,
use permutations of matching indices and a global side swap (on a transversal
this is a homomorphic lift of every selected-subgraph automorphism, fixing
unused indices). The exceptional matched pair uses the side swap. For a
pentagon blow-up's selected adjacent fibers, use independent permutations of
each fiber, with a fixed bijection for a possible involutory side swap. For a
transversal C5, choose representatives in the fibers, lift the quotient D5
by transporting corresponding coordinates, and note that the action of D5
on a set of at least two specified vertices has trivial pointwise stabilizer.
All singleton restrictions split trivially. These give sections for every
induced subset. The browser checks the full structure of H and the selected
set before applying either certificate; large groups need not be enumerated.
The small-family tests compare the certificates with the independent group
search. Graph6 padding and size ratio fractions are checked exactly.

## Drawing query graphs

In **Find EPPA witnesses of a graph** or **Look up a particular graph H**, open
**Draw / edit graph**. Start with an independent set, complete graph, path
or cycle; add isolated vertices, click two vertices to toggle an edge,
remove vertices in Delete mode, and drag in Move mode. The optional
adjacency matrix offers a second precise edge-editing interface. Undo and
redo apply to graph structure (not layout). Graph6 is updated immediately;
valid manually entered graph6 loads into the editor. Invalid text is never
silently replaced by a different graph. The editor supports 1–25 vertices,
without loops or multiple edges. Creating a preset replaces the query;
deleting a vertex renumbers the remaining labels. The order range of H and
size ratio still constrain search, and the editor indicates the eligible
orders. **Find witnesses of this graph** copies the currently selected
induced graph into the editor so it can be modified and searched again.

## Database scope and obstacles

By default, the search includes all published vertex-transitive witnesses H,
including disconnected graphs. Filters for properties of H use an exact
full-group orbital block-system test and homogeneity from the full maximal
list. Coherence filters refer to the actual selected copy (or a maximal orbit
when browsing witnesses or looking up H). The bounded filter may report unresolved results;
these are not classified as negative. A certified coherent maximal selection
also certifies its subsets, but non-coherent maximal selections may have
coherent subsets.

The build derives the complete minimal-obstacle orbits independently of the
solvers by taking the downward closure of maximal selection orbits, then
checking one-vertex extensions and all deletions. A type is strict iff no
positive selection has that abstract type. The native index uses nauty
canonical labels and cross-checks complementary graphs H. The per-order JSON
sidecars in analysis/ are generated for every graph H, including an empty list
for homogeneous graphs H. They are available in the published site artifact.
The viewer draws strict types in red on their own, and sensitive obstacles
in red inside the original graph H. The existing Řehořek illustration is reused
from BANANA's standalone rehorek.pdf (source blob dc8ae2565eb05b4b1820b5d24eff3755ea08f34f), rasterized during the build.

The native BFS can emit obstacles and failing partial maps directly, via
`--json result.json --obstacles`. For sensitive types it also supplies an
actual positive copy. The dual index remains an independent regression.
Coherence filters on induced queries test a representative embedding per
maximal orbit; an unmatched representative of a larger maximal witness
is unresolved, not evidence that no matching embedding exists.

Native obstacle data now include the actual failing partial automorphism and, for sensitive types, an isomorphic EPPA copy (toggle the green view). Large orders are bucketed into small checksummed files so inspecting one witness H does not download every obstacle of that order. Successful website builds cache the complete verified index using the data and solver-source fingerprints; ordinary UI changes do not rerun the search.

The public terminology follows the manuscript: induced subgraph G and EPPA witness H, with size ratio |G| / |H|. The obstacle panel is open by default, with a jump button and an exact count. Website rebuilds default to the exact dual of the verified maximal selection orbits for orders 1–25. This index includes positive copies for sensitive types. The independent native audit is not repeated on every web deployment. Use the native_obstacles workflow input to regenerate the certificates with actual nonextendible maps once that computation is complete; the viewer only displays such maps when present.

### Reset and block systems

Reset restores the original search controls (orders 8–12, size ratio 1/2, connected witness and complement, both primitive and imprimitive, no coherence or homogeneity restriction), clears graph6 and the graph editor's undo history, cancels the previous search, and reruns the default query. Drawing preferences are separate.

Enable **Show blocks of imprimitivity** to enumerate all nontrivial invariant partitions of the full automorphism group of H using its stored generators. A pair block is shown by a dashed red curve, never as an edge; larger blocks have distinct vertex colors around the usual selected/unselected centers. Choose among multiple block systems in the selector. The overlay also applies to red/green obstacle embeddings inside H, never to standalone forbidden graphs. A primitive witness has no nontrivial block systems. The algorithm closes the orbital of (0,v) to get each principal invariant equivalence, then enumerates their joins, so nonprincipal block systems are not missed. Unit tests compare against direct subset-orbit enumeration on small examples. All results are verified invariant partitions, not geometrical groupings.

### Incremental catalogue growth

The browser supports orders through 30, and its search bounds and coverage are read from the catalogue and obstacle manifests. The graph editor can construct up to 30 vertices; a search is restricted to published orders. The staged expansion runner computes one complete order at a time with bounded resource use. Only complete, checked orders are promoted. The incremental site builder reuses the existing catalogue, case and obstacle files, computes sidecars only for new orders, and retains the previous site if the new-order validation fails.

### Theorem 1.2 filters and larger orders

The classification checkboxes select the **structural form of H**, up to complement, independently of the size ratio of the selected graph G. Cases 3(a), 3(b), and 3(c) are individually selectable; Case 4 is a single sporadic group. A graph with multiple recognized forms is included if any of them is enabled. “Outside classification” means no listed form, not an unproved or timed-out classification; the latter has its own checkbox. The sparse case files are already produced by the exact structural classifier, so no new graph searches are needed. “Only unlisted” sets the checkboxes, and the Search button applies the chosen size ratio. The half-size theorem applies to pairs separately. Browser masks now use BigInt through order 37; gaps in published orders are reported and skipped explicitly.

### Standard graph names and layouts

`build_named_graphs.py` constructs standard models locally (including the manuscript's named models, polyhedra, classical cubic graphs, generalized Petersen graphs, triangular/Johnson/lattice graphs, crowns, prisms, hypercubes, Paley graphs and their complements). It uses exact canonical equality and verifies the full model-to-original-label permutation before transferring names or schematic coordinates. The compact `named-graphs.json` overlay is generated by scanning existing catalogue records, not by recomputing EPPA. Unnamed graphs remain unnamed. The induced subgraph G and minimal obstacles also receive names when a bounded exact isomorphism succeeds. Invariants only prune candidates; they never certify a name. The House of Graphs links use manually checked graph IDs; other links copy graph6 and open its public search page. No automated requests are sent to HoG. Cite K. Coolsaet, S. D'hondt and J. Goedgebeur, Discrete Applied Mathematics 325 (2023), 97–107, DOI 10.1016/j.dam.2022.10.013.

The default Automatic layout prefers a known drawing, then actual cycle order, connected/complement components or twin classes. Otherwise it compares deterministic force, grid, bipartite and block-grouped arrangements using crossings and vertex/edge clearance; dense graphs may be laid out using their sparser complement. All positions retain the original vertex labels. A block-system layout can be selected explicitly. Miniatures use inexpensive structural layouts. The old circle, grid, two-row and force choices, dragging, saved layouts, and manuscript-compatible selection ranking remain available.

### Large-order browsing and layout optimization

Large archival catalogue files are split into checked, deterministic browser-only hash buckets during publication. The archival files and their checksums are unchanged. Searches report incremental batch progress; exact labelled lookup and complement lookup need only the corresponding shard (isomorphic relabellings fall back to a full search). The browser retains the same classification and size ratio filters. Changing the layout, selected block layout, coordinates or vertex weights reselects the lowest-scoring available drawing in the chosen orbit scope. Custom/shared labelled selections are preserved until the user explicitly resumes ranked navigation. Orbit and ranking limits remain explicit.

The default witness-order range is 1–25, with an All published orders button to set the full available range. During search the progress bar counts processed catalogue records, including records rejected by filters; matches are appended as batches arrive. An exact labelled lookup can finish early without scanning every witness H. Stopped or interrupted searches explicitly retain partial results. Missing orders are not counted as negative results or included in the progress denominator.

The desktop workspace has independently scrolling results and detail panels. Search batches append rows without replacing the existing visible buttons. The thumbnails use the same labelled automatic coordinates as the main drawing, computed only as they enter the visible list and cached per graph; manual layout changes do not mutate the default. Pale edges and vertices are painted before their highlighted counterparts in both the main drawing and the obstacle view.

## Compressed publication format

The static explorer supports a lossless gzip format indicated by `site-storage.json`. The catalogue and analysis manifests remain readable JSON, and all data payloads (graph records, filters, cases, obstacle shards and names) are fetched as `.gz` and decompressed in the browser using `DecompressionStream`. Large orders are represented only by their compressed hash buckets plus a small compressed sequence of bucket indices; this is enough to reconstruct the exact original JSONL order and its SHA-256 digest. No duplicate full-order file is retained in the published snapshot. The authoritative `eppa-catalogue-data` branch continues to contain the original raw JSONL for research tools. `python scripts/eppa_site_storage.py verify site` verifies the published snapshot; `restore` recovers the raw website files, and `pack` converts a verified raw site to the compressed format. The builder and the trusted deployment verifier independently check data hashes and exact reconstruction. Modern browsers need no external library or server-side decompression.

The right-hand detail view starts with the graph name and drawing. Layout, selection, block display, ranking and vertex-weight controls are immediately underneath; graph6 codes, graph properties, classification, EPPA checks and obstacles follow. Presentation-only publication requests reuse the exact existing compressed data files, test the new interface, and deploy without rebuilding the catalogue.

## Search guide and presets

The initial and reset search browses all published orders of H, without an
size ratio, connectivity, primitivity, coherence, or classification restriction.
Order and size ratio are opt-in checkboxes. Their saved input values do not
restrict a search when unchecked. Looking up H determines its order from its graph6
and ignores both limits. Additional filters are grouped under a disclosure with
a summary of active choices. The built-in User guide explains search modes,
size ratio, the half-size theorem, the graph inspector, and unresolved checks.

The first three examples search all published orders at a size ratio >= 1/2:
sporadic forms (case 4), primitive witnesses of listed forms, and all listed
forms. The fourth searches unlisted forms at a size ratio >= 1/3. These presets
filter forms of H, not annotations of every possible pair (G,H). The result
count is the number of distinct EPPA witnesses H. The half-size theorem does
not apply below its size ratio threshold. Individual graph lookups remain
available. The presentation-only pipeline copies the updated HTML, CSS, app
module and guide while retaining and verifying the existing compressed data.

## Share a search

Every valid submitted search (including example buttons) updates the address
bar. Copy that URL, or use **Copy search link**. The link restores the form
and runs the search automatically on the recipient's current published
catalogue. Browser Back and Forward restore earlier searches. Unsubmitted
edits do not change the last submitted link. Reset filters returns to the
unrestricted catalogue URL.

For example, `?occupancy=1%2F2&classes=4` finds sporadic half-size witnesses.
Optional `min` and `max` enable the order limit; `occupancy` enables the
size ratio limit; `connected=1`, `coconnected=1`, `group=primitive`
(or `imprimitive`), `nonhomogeneous=1`, `coherence=yes` (or `no`),
and comma-separated `classes` narrow the search. Omitted restrictions
are disabled. The graph query uses `query` for an induced extension search
or `host` for a lookup of graph H, with the existing optional labelled `vertices`
selection. The URL API escapes graph6 characters correctly. Search links
do not pin the data snapshot or preserve manual drawing coordinates.

## Share drawing preferences

Blocks of imprimitivity are displayed by default when H has a
nontrivial block system. Changing a drawing preference updates the URL
immediately without restarting the catalogue search. The selected layout
(`layout=grid`, `circle`, `rows`, `blocks`, or `force`), overlay visibility
(`blocks=0` to hide), and query highlighting (`highlight=0` to hide) are
shared with the search link and selection links. A chosen nontrivial block
partition is stored as `blockHost` and `blockSystem`, keyed by the exact
labelled graph6; other graphs H keep their default block system. The
partition is verified against the actual computed block systems before use.
Default settings are omitted from the URL. Reset filters does not change
rendering preferences. Manual coordinate edits and vertex weights still use
the separate Save layout feature, not search URLs.

## Website icon

`favicon.png` is a compact 64×64 version of the approved AI-generated
Petersen-themed artwork. It is decorative, not a certified EPPA pair from
the catalogue. Both publication paths retain it, and the browser test
checks its dimensions and SHA-256 hash. The research mascot is unchanged.

## Interactive classification guide

The landing page links to `classification.html`, a separate, responsive,
web-friendly rendering of Theorem 1.2 based on the technical statement in
the project wiki. Each family has two ordinary anchors: the search at a size ratio of at least one half
 and an search without a size ratio restriction for that structural form of H. The overview
links to all listed forms and their primitive/imprimitive subcollections;
the comparison section links to unlisted forms at lower thresholds. The
eleven sporadic cards link directly to the exact original labelled
catalogue records in both orientations. The guide clearly distinguishes
the theorem's pair conditions from lookups of H alone. No data schema,
search algorithm, or catalogue coverage changes.

The presentation pipeline checks every individual link against the
published compressed case annotations and catalogue data, and tests
browser navigation. Classification labels in the graph inspector link
to the corresponding guide anchors. Later educational illustrations can
be added here without changing the research-facing catalogue landing
page or its existing mascot.

### Illustrated guide

The classification page includes nineteen examples: all three main
homogeneous forms, one triangular graph, both doubling constructions,
a generalised clique cover, two cliques with a matching, and every
sporadic case. The build-time generator reads the original graph6
labellings, exact stored maximal selections, and completed pair-case
annotations from the already verified published snapshot. It draws
every edge of H, highlights exactly the vertices and induced edges
of G, and includes a separate view of G (except when G=H). The
Petersen example uses its standard drawing and the exact selected
Petersen graph inside J(6,3).

Every illustration is an ordinary link restoring the precise labelled
pair. The figures are static inline SVG, requiring neither new image
downloads nor an additional catalogue scan in the browser. An
independent Python test reconstructs the adjacency matrices from
graph6, validates every SVG vertex, edge, coordinate endpoint and
highlight, checks the case annotation, and checks both exact pair
links. Browser tests cover the responsive layout and opening an
illustrated selection. No census data are modified. To regenerate
the guide from source, copy the template classification.html into
a verified site snapshot and run
`node webapp/build-classification-gallery.mjs site`.

### What is EPPA? — interactive lesson

The separate `eppa.html` page introduces the definition, distinguishes
a single successful extension from the universal EPPA requirement, and
explains the relation between pairs and the EPPA property of a class.
Its two diagrams are rendered from original catalogue graph6 labels.
For the three-vertex path in C5 the rotation extends the displayed
partial automorphism; a short proof covers all other maps. For the
Petersen example the two independent triples have different numbers
of common neighbours in H. Thus that particular partial automorphism
cannot extend. Both examples have exact labelled selection links to
the catalogue. A finite independent test enumerates all automorphisms,
all partial maps of the path and checks the catalogue rows. Browser
tests verify the diagrams and reveal controls. The existing Řehořek
image accompanies the guide; no new mascot is inserted on the landing
page.

The mathematical notation in the interface is G, H and |G| / |H|. The existing URL parameter `occupancy`, form IDs, graph6 fields and data schemas are retained for compatibility; this is a presentation-only terminology change.

### Original manuscript drawings

The presentation build creates a small, independent `paper-layouts.json`
overlay with exact model-to-catalogue maps. It reads the original saved
coordinate files used by the manuscript's figure-generation scripts, the
homogeneous graph generator, and the Ipe vector sources embedded in the
Clebsch, icosahedral and fourgrid PDFs. No census or compressed name
registry payload is modified. All source files are identified by path
and SHA-256; all mappings are validated on every adjacency/nonadjacency.
The automatic layout and thumbnails prefer these coordinates, including
the complementary graphs. The illustrated theorem uses the same
registry and aligns its exact selected sets to the marked source copies
where possible; otherwise a bounded orbit sample picks a clearer
highlighted embedding without changing the selected set. The actual
original polygon/ring positions are retained except for the three
coincident Schläfli vertices (separated so each can be clicked) and the
R4 grid (gently bowed to display all edges, not just the subset of edges
drawn in the printed paper). These two adaptations are explicitly
labelled in the guide and layout tooltip. The existing manual drawing
layouts, dragging, ranking and saved layouts remain available.

### Draggable mathematical diagrams and the half-size boundary

The shared `graph-drag.mjs` interaction enables mouse, touch and
keyboard movement of the vertices in the illustrated classification
and both introductory experiments. Graph edges, highlighted vertices
and exact share links never change as a consequence of dragging.
The H and G panels move independently. Reset restores the original
coordinates, including the manuscript-derived layouts. Revealing a
proof in the EPPA lesson preserves the user's drawing. The catalogue
inspector already has its own dragging and layout tools.

`half-size.html` explains the orbital counting argument underlying
the rank-at-most-three conclusion above one half (and at equality for
primitive witnesses). An interactive slider selects a consecutive
subset of C8 and displays the antipodal orbital, with dashed lines
explicitly distinguished from graph edges. It does not claim EPPA for
arbitrary slider selections. The page also shows two independently
verified pairs outside the listed forms: an independent triple in C9
at size ratio 1/3 and an antipodal pair in C8 at 1/4. Both are exact
catalogue entries. Tests verify all partial maps of the two independent
sets, all subsets of the matching illustration and the graph adjacency
and classification metadata. Browser tests check pointer and keyboard
movement, edge endpoints, resets, unchanged selections, and touch input.

### Illustrated EPPA obstacles

The obstacles.html lesson compares the same induced graph K2 plus K1
in C6 and C7. The fixed edge can be swapped only when the isolated
vertex is equidistant from both endpoints in H. All 12 copies in C6
fail ordinary EPPA. In C7, 7 of 21 copies have EPPA and 14 fail. All
failing triples of this type are minimal. The page distinguishes
strict forbidden types from embedding-sensitive obstacles relative
to a fixed H, gives explicit distance certificates and a complete
proof for the symmetric copy, and provides the exact labelled
catalogue links. The interactive diagrams use the shared geometry-only
drag control, with independent shortest-path and selection controls.
An exhaustive finite test enumerates all automorphisms and partial
maps, checks proper subsets, and compares the results with the
published complete maximal selections and minimal-obstacle index.
The original manuscript artwork and census are unchanged.

### Guided catalogue tours

The static `tours.html` page links four routes: first EPPA examples,
the half-size theorem, the research comparison at one third and one
quarter, and obstacles/coherence/block systems. Links use the existing
search URL API; exact pairs retain their original catalogue labellings.
The two lower-ratio comparison queries have identical order and structural
filters. Small-order searches are explicitly labelled samples, with
separate links across all published orders. No extra catalogue scan or
new data is required to read the guide. Static and browser tests verify
the page navigation, exact selections, matched filters, and mobile layout.

### Landing-page organization

The compact learning area above the search panel provides three entry
points: first steps, the illustrated main theorem, and guided research
tours. The existing direct links and mascot are retained. A pair of
fragment links jumps directly to the catalogue controls or the results
without changing search parameters or restarting the search. The search
form presents its normal controls first, with the existing example
queries grouped beneath the main search actions. No default filters,
URL API, drawing preferences, worker logic, catalogue schema or coverage
are changed. The responsive and keyboard-accessible entry points are
tested on desktop and mobile by `landing-browser-test.mjs`.

### Census coverage and reproducibility

`coverage.html` reads only the catalogue index, obstacle index, revision
metadata and optional gzip storage manifest. It cross-checks graph counts
and order coverage, derives all aggregate counts and explicitly shows
gaps. It never reads graph payloads or starts a search until the reader
follows an order link. The table and CSV distinguish missing values from
zero; obstacle counts are orbits, not distinct abstract graph types.
Original per-order digests, base and expansion input revisions, storage
checksum metadata and the commands to verify or reconstruct a saved site
are exposed. The dashboard reports published scope, not live Actions
progress, and does not imply completeness of coherence checks or a proof
of Theorem 1.2. Model and browser tests check consistency, CSV, mobile
layout, actual search links and fail-closed handling of mismatched data.

### Řehořek's illustrated lessons

The educational pages use separate AI-generated editorial illustrations:
the extension-cord workshop and optional blackboard on the EPPA page,
the wide-format classification studio on the theorem page, the
pigeonhole scene on the half-size page, the detective and coherence
workshop on the obstacles page, the museum guide on the guided tours
page, and the archive scene on the census coverage page. The archive
artwork deliberately contains no counts or order cutoffs that could
become stale as the manifest grows.
WebP images are kept locally in the site repository (761–1200 pixels
wide) and can be opened at their full available resolution. The
coherence workshop is accompanied by the definition of a coherent
assignment and links to the two existing catalogue examples. Captions distinguish the metaphors from mathematically
verified graph drawings; all exact diagrams, graph6 data, selection
links and proofs are unchanged. The illustrated cards are not
certified graph specimens. No new external service is required.
The publication tests check image hashes, dimensions, links and
responsive layout.

### Readable edges in grid and other layouts

Unobstructed graph edges remain straight. If the segment passes through an unrelated vertex (including an endpoint of a superposed edge), the renderer selects a pronounced solid cubic arc, preferring clear in-bounds routes and separated overlapping lanes. The edge set, vertex positions and highlighted selections do not change. Curves are recomputed while dragging, with at most one render per animation frame. Dashed block-pair curves remain independent relations, not edges. Crowded drawings or coincident dragged vertices can still make perfect clearance impossible; this is a bounded visual heuristic, not a planarity algorithm. The main view, thumbnails and obstacle drawing use the same routing rule.
During dragging, a previously selected curve is reused only after rechecking its clearance with the current vertex coordinates. A bounded fast search handles newly obstructed edges, and the complete route is refined when the drag finishes. The solid curve retains the edge's colour and endpoints; a tooltip identifies its endpoints and flags an exceptionally crowded route.

The triangular prism is recognized exactly by its two triangles and the perfect matching between them, irrespective of its labelling. Automatic layout now uses nested triangles (a planar drawing) in preference to the old two-row manuscript layout. Grid/rows still use pronounced arcs. The query editor uses the same edge geometry for both the visible stroke and its clickable target. The real catalogue entry EUxo is tested in every layout mode.

## After-hours seminar (Easter egg)

The small axe in the explorer footer opens `arcade.html`, a standalone original
pixel-art game, Sofia and the Counterexample Apocalypse. The graph enemies use
explicit Clebsch, Schläfli, rook, Johnson, Wagner, prism and clique-cover models.
The two subconstituents are actual induced subgraphs; SRG pairing and the entire
story are fictional arcade mechanics. All interactions with the cartoon research
avatars are harmless slapstick. The simulation is independent of the catalogue,
uses a seeded RNG, and has bounded waves, a 32-enemy cap, selectable upgrades,
practice mode, local-only high scores, keyboard and multitouch controls, and an
original synthesized Web Audio chiptune with explicit mute/pause. No network
requests for census data, third-party music, analytics or player information.

Run `node webapp/test-arcade.mjs` for exact graph parameters, evolution,
producer naps, DBW's assistance, movement, wave progression and deterministic
simulation. `arcade-browser-test.mjs` exercises the actual secret link,
keyboard/touch play, audio, pause, persistence and responsive layout.

Peter Cameron is an occasional breakthrough character, with an eight-second idea and a 36-second cooldown. His three ideas use exact graph complementation, Seidel switching at a vertex, and induced subconstituents; the arena's gold orbit patterns and game benefits are fictional. Chris's guest recitals use a separate original eight-bar classical-style piano melody with decaying additive synthesis. The first is scheduled after twelve seconds of active play, with later recitals spaced by a longer cooldown. During a recital, the swarm and evolution clock slow and the chiptune gives way to piano; the ordinary mute and pause controls apply to both sound modes. Short key and pointer presses are latched until the next simulation frame so that a quick dash is never lost between frames.

### Arcade difficulty and proof commentary (v3)

Primary graphs split after roughly 5 seconds in wave 1 and faster in later waves; subconstituents pair after another few seconds. Travelling beer is a fictional hazard: intercept it with the axe for points. Delivery to Honza cancels his nap, starts 12 seconds of faster production and queues a bounded extra batch; delivery to DBW imposes an 18-second sleep/ordinary wake lockout. Coffee reduces the hangover. During Chris’s recital the swarm stops chasing, evolving and dealing contact damage, and all releases and beer deliveries pause. Enemies drift into concentric arrangements; DBW and Peter wake automatically, with no repeat wake-score farming. The piano overrides noisy combat effects. A short proof report accompanies every defeated graph. Its reference and mathematical hook use the original paper’s Theorem 1.2 cases, Definition 1.6, switching classes and subconstituent induction, or the boundary census for triple covers. Transformed/paired graphs use appropriate operation jokes rather than misidentifying the new graph. All effects, dialogue and supposed counterexamples are fictional.
