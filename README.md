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
Enable GitHub Pages under Settings → Pages → Deploy from a branch →
`gh-pages` → `/ (root)` if Pages is not already configured.

Download the website artifact (ZIP), unpack it, and serve the directory:

```sh
python3 -m http.server 8000
```

Open http://localhost:8000. The catalogue and sidecars are served alongside
the HTML; opening the HTML with file:// will not work with ES modules and
Web Workers.

## Mathematics and limits

* An order/occupancy search filters the stored maximal EPPA selections.
  A graph6 extension query searches for induced copies inside them, not
  merely identical maximal graph6 strings. Both host orientations are
  searchable. A host lookup permits isomorphic relabellings.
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
  The browser enumerates the host group from the stored full generators
  and searches for a subgroup section of each restriction. It verifies
  consistency of all generator products, not only element orders.
  Equal-clique unions and complements have an elementary coherent
  extension; a canonical generalized clique-cover half has an explicit
  coherent extension by simultaneous block/coordinate permutations.
  A marked-host isomorphism is required before using this last shortcut.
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
