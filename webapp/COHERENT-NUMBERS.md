# Catalogue-only EPPA separation tracker

The dedicated page `webapp/eppa-separations.html` is linked from the ordinary
numbers explorer. It intentionally works before the coherent reverse index
exists. Do not start a second coherence census for this page.

After the shared coherence metadata is ready, invert its certified embedding
results against the immutable ordinary reverse index. The required artifact is
`coherent-numbers-data.json` with schema `coherent-eppa-numbers-v1`,
`sourcePagesCommit`, `ordinarySource` (the ordinary index's source commit),
`scannedOrders` (order, hosts, source_sha256, examined, complete), and
`graphs` (one entry per ordinary canonical graph, with n, graph6, and checks
keyed by host order). Each check is yes/no/unknown; yes includes a witness
with original host graph6, order and exact vertex selection.

For each graph and order, yes needs one verified coherent embedding. No
requires a complete ordinary catalogue for that order and a proof that every
ordinary embedding of the graph is non-coherent, up to certified host
automorphisms. A maximal selection's failure is not inherited by its
subsets. An untested embedding or unknown restriction test blocks no.
Incomplete sweeps can contribute positive certificates, never negative ones.
Verify the metadata's orbit/deletion coverage, source identity, complement
transport and exact labels before constructing the reverse index.

Run `node webapp/test-coherent-numbers.mjs`, browser tests for the tracker
with missing and populated metadata, and the usual storage and publication
gates before deploying. Stage the three new web files plus the ordinary
numbers page link; stage the JSON only when the audited inversion exists.
Do not overwrite concurrent Pages publications. No new census workflow is
required for the tracker.
