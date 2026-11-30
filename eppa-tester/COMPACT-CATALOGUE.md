# Compact catalogue and index-first search (pilot)

This is a read-only prototype, not a replacement for the authoritative census or
the current public site. It uses pinned, checksum-verified published data.

## Format

* Five bytes per graph: maximum maximal-selection size, minimum enumerated size,
  status/connected/co-connected/primitive/homogeneous flags, the eight theorem
  classification groups as a bitmask, and valency. The row position identifies
  a detail shard and its offset. Rows are grouped by maximum size and properties
  so a selective query fetches few detail shards.
* The detail codec replaces repeated graph6 references and schema/field names,
  stores automorphism generators as compact vertex-label strings, and encodes
  selections as six-bit chunks of a vertex bitmask. It reconstructs the exact
  induced graph6 in the original labelling. Unusual record/witness shapes use
  an explicit unmodified fallback. All fields and label order are preserved.
* Exact graph6 lookup uses a bucketed, sorted 32-bit hash plus row identifier.
  Hash collisions cannot produce false positives: every candidate is compared
  against its original graph6. A missing exact labelling does NOT rule out an
  isomorphic graph. Isomorphism and induced-subgraph queries still require the
  existing exact embedding algorithm after prefiltering.
* Gzip remains the outer codec for browser compatibility. All binary and detail
  payloads carry lengths and SHA-256 digests. The browser reader fetches at most
  one compact index per order, pages matching identifiers, and keeps four detail
  shards in an LRU cache. No automorphism enumeration is needed for plain filters.
* Incomplete records and unknown classifications remain distinct from negatives.
  A maximum-size match is only a candidate for extension/coherence searches.

The benchmark independently compares every integer size threshold and a
representative set of property, classification, extension and coherence filters
against the existing record-based logic, plus unknown/incomplete fixtures.
It checks exact round-trip equality of all records, every lookup-table ID,
and samples of actual detail/lookup requests through the browser reader. It
reports gzip bytes as well as uncompressed bytes and an indicative Node
parse/scan comparison, not a measured browser rendering or network latency.

Run `node scripts/benchmark_compact_catalogue.mjs compact-pilot 18 22 30 37`.
The read-only workflow uploads only the report; neither census data nor Pages
is modified. The pilot works on complete published orders with property/case
sidecars. A streaming external-sort implementation and on-demand property,
classification and obstacle handling are needed before full orders 32/34/36.
The legacy page, full sidecars, and search algorithms remain intact until
integration and real browser equivalence/performance tests pass.

## Browser integration pilot

The ordinary size-ratio / structural-filter browse path uses the optional compact
registry only when all selected published orders are covered by a matching
source digest. It scans five-byte entries, keeps matching IDs, and loads only
the visible page (25 results). The per-shard facts and annotation payloads
avoid downloading whole-order filter/case objects when opening a result.
Exact host, induced-subgraph and coherence searches still use the legacy
worker. The pilot preserves unknown versus negative and unpublished orders,
and refuses index/detail mismatches. Compact browsing sorts by order and
then maximum selection size/properties; this can change result ordering.
The staging workflow is read-only: no gh-pages or census-data writes.

## Indexed exact and candidate search

The worker now uses the same checked compact index for labelled graph6 lookup,
falling back to the original exact isomorphism search if no identical labelling
is present. For induced-subgraph and coherence queries the index only removes
records the legacy algorithm would reject before any embedding/coherence work.
The original bounded exact algorithms and their unresolved semantics are unchanged.
Compact details remain packed in the cache until a particular record is needed.
The browser test compares full worker results, including counters and selections,
against the legacy path for relabelled graphs, induced queries and coherence.
General queries still stream matching full records; ID-only pagination of these
results is a further optimization. No publication is performed by staging.

## Production rollout

The initial rollout adds a verified compact overlay without deleting any legacy
public payload. The incremental publication workflow checks both source leases
and the successful pilot run, rebuilds every published order, compares the
original archive, verifies the complete payload inventory and tests Chromium.
The 700 MB warning and 800 MB stop thresholds are measured from the actual
site tree on every subsequent incremental publication, including the legacy
fallback files. A separately checked storage migration is necessary before
removing redundant files or publishing the much larger computed orders.
