# EPPA witness catalogue (orders 1–25)

The catalogue contains **both orientations** with the original graph6 strings
of the input census, one JSON object per line in `catalogue/eppaNN.jsonl`.
The public index is `catalogue/index.json`, with exact host counts, completion
status, source commit and SHA-256 file digests.

Input orders 10–25: Gordon Royle and Derek Holt, *Vertex-transitive Graphs On
Fewer Than 48 Vertices*, Zenodo (2020), DOI [10.5281/zenodo.4010122](https://doi.org/10.5281/zenodo.4010122),
CC BY 4.0. Orders 4–9: the repository's nauty-generated census. Orders 1–3:
the complete graphs and their complements (one graph on one vertex).
The order-24 source is downloaded with verification of its published MD5
`ae25f5d4de95d23be208958d142362a2`, and the expected 15,506 entries.

## Computation

Build the native tools and run locally:

```sh
cd eppa-tester
make NAUTY=1 eppa eppa_transversal graph-index
python3 fetch_alltrans24.py
python3 tests/test_catalogue.py
python3 build_eppa_catalogue.py --orders 1-25 --output catalogue-output --jobs 8 --timeout 60
python3 merge_eppa_catalogue.py catalogue-output catalogue --source-commit "$(git rev-parse HEAD)"
```

The default threshold is zero, meaning **all nonempty inclusion-maximal EPPA
selections**, one representative per orbit under the full host automorphism
group. The smaller orientation is computed once; equal-density pairs use a
canonical-label tie-break. Both orientations are then emitted using their
actual census labellings. Native nauty supplies canonical labellings and
group generators. Every complement transport is checked edge-by-edge.

Disconnected vertex-transitive hosts are not sent to the expensive full-host
solver. The builder reduces to one connected component and derives the exact
maximal selections using the component argument in `build_eppa_catalogue.py`;
the complement is recovered by transport. `--skip-disconnected` instead
records both orientations as excluded. Generalised clique cover existence
certificates alone are not used as exhaustive census results.

Each record contains host_graph6, canonical_graph6, complement_graph6, order,
edge count, connected flag, automorphism generators, minimum_vertices,
computed_from, status, method, and (only on completion) witnesses. Each
witness has selected_vertices (original 0-based labels, increasing) and
subgraph_graph6 in that same order. No PDF or coordinates are involved.
A timeout or error omits the witness array; it is not an empty list.
A completed thresholded list is only complete at the stated threshold.
Index complete=true requires all requested hosts complete at minimum 1.
An initial bounded run may leave difficult graphs unfinished.

The computation can be restarted with the same output directory; compatible
complete rows are reused. After merging, `--resume-dir catalogue` allows
a later run with a longer timeout to reuse previous complete results.
Only use results from a trusted solver revision; changing the exact algorithm
requires an independent regression and possibly a fresh computation.

## Search and visualization

For an arbitrary query graph G, H is an EPPA extension iff G is isomorphic to
an induced subgraph of some maximal selection in the complete list for H.
It is not enough to compare G with the stored maximal graph6 strings.
For a threshold query, the maximum stored size suffices at or above the
computed threshold. The full group generators permit the viewer to cycle
through actual embeddings of each stored selection without storing all of
them. A browser can recompute the current drawing score after dragging
vertices, using the same formula as the existing C++ figure generator.

### Command-line search

Search a downloaded catalogue directory for EPPA extensions of a graph
given by graph6, regardless of the query's labelling. The returned JSONL
contains a query-to-host embedding inside each matching maximal witness.

```sh
python3 query_eppa_catalogue.py catalogue --graph6 'Dhc' --orders 5-25
python3 query_eppa_catalogue.py catalogue --orders 10-25 --min-occupancy 1/3
```

The first command searches for an induced copy of the specified graph inside
a known maximal EPPA selection. Both complement orientations are indexed
directly, so the query never needs manual complementation. With a query,
the occupancy constraint refers to the query's size relative to the host;
without a query, it refers to the stored maximal witness. The second
command lists the maximal selections meeting the specified fraction.
A coverage summary on stderr distinguishes no match from unknown
(incomplete host searches or insufficient computed thresholds). A result
with `all_matching_orbits_known=false` is a valid positive answer, but
the stored maximal witness list may omit other matches.
