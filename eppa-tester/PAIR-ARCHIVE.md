# Shared archival and browser storage

The existing compressed checkpoints are immutable. This pilot does not delete,
rewrite, or publish any data branch. It converts full order 34 and a pinned
24-shard sample of order 36 to measure the real size and performance.

The paired v2 format retains both original graph6 labellings, every original
generator, selection representative, method and metadata field. It reconstructs
the dense complement from a checked permutation, the two canonical graph6
strings from checked canonical labellings, and the dense selected sets by
transporting the sparse maximal masks. If the original record order, field
order or any value differs, the codec falls back to the exact per-record
encoding (or raw JSON). This is lossless reconstruction, not a replacement of
original representatives by arbitrary orbit representatives.

The archive's source ordinal, source-shard inventory, uncompressed SHA-256
digests and original summaries permit reconstruction in the original order and
with the original JSONL bytes. Gzip container bytes need not be identical.
The independent restore command verifies every original uncompressed shard
digest. A sampled restore is labelled incomplete and cannot masquerade as a
complete checkpoint.

The same gzip pair shards can be served by GitHub Pages, so copying them to
the website does not duplicate those Git blobs. Five-byte metadata entries
are sorted with pairs by maximum size and structural properties. Only the
visible page's pair shards are inflated; exact graph6 lookup uses hash buckets
with exact code comparison. Ordinary-only orders have complete ordinary
EPPA coverage and checked connectivity/primitivity/homogeneity metadata;
Theorem 1.2 annotations and obstacle data are explicitly unavailable, not
negative. Their five-byte index carries the unknown classification group.
Original analysis coverage and provenance remain distinct.

The builder uses disk buckets and a bounded detail chunk size. It can run
on all completed even orders with the same pair-complete checkpoint schema.
The pilot compares gzip of the old, individual compact, and shared formats,
plus Brotli on the sample. The public browser uses gzip. No website is
published until exact reconstruction, browser tests and the actual capacity
gate pass. Once the format is accepted, keep one archival copy, reuse its
compressed detail shards for the website, and separately plan Git history
and long-term archival storage. Removing old public files or rewriting
history requires explicit approval.

## First full paired publication (32 and 34)

After the order-34 and order-36 sample pilot passed, the publication runner
converts and reconstructs orders 32 and 34 in full, then stages the exact same
files on the paired-data archive branch and Pages. The two references are
advanced atomically; every original checkpoint and older public payload is
preserved. Git deduplicates the identical compressed file objects across the
two trees. These additions have complete ordinary EPPA coverage only; other
annotations remain explicitly unresolved. The older order-32 summary obtains
its source degree counts from its complete strata rather than a separate array.

Ordinary browse results now use contiguous ranges of compact record IDs, not
a JavaScript object or ID for every matching graph. The all-record browse of
an order requires exactly one three-integer interval (12 bytes) in addition
to the index, regardless of the number of graphs. The new scanner is checked
against the previous exact index scan and exercised by Chromium. This applies
only to ordinary browsing; induced and coherence searches still use the exact
candidate worker and can retain full matching records.

## Order 36: directory fan-out and compressed manifest

At 1,963,202 records, a flat detail directory would exceed GitHub's recommended
3,000 entries. The builder places at most 512 detail files per subdirectory.
The authenticated gzip manifest is used by the browser; its original JSON
remains available for offline reconstruction. The verifier checks the two
manifest representations and the exact directory inventory. The order-36
browser benchmark measures the first page's actual order-specific payload
bytes and rejects unexpected full-catalogue transfers. It retains the prior
large-order archives and the fully annotated older site, and requires the
complete final census and successful 32/34 publication before advancing both
archive and Pages references atomically. The Pages cap remains 800 MB.

Repository history is not reclaimed by a new compressed snapshot; this
publication will add only the new shared blob set, not two independent copies.
The previous data branches and source references remain available. Review the
repository size before beginning later census orders. Any destructive cleanup,
external archive migration or hosting change requires approval.

## Retiring legacy checkpoint branches

Once the full 32/34/36 conversion and Pages deployment succeed, the final
paired archive becomes the authoritative data. Retain the code and all
original source JSON summary bytes, per-shard SHA-256 hashes, original
record order, and complete paired records. Retire only the three old
order-specific raw checkpoint refs, with the approved cleanup scope.
The retirement workflow validates the exact pinned original branch heads,
accounts for every source file, compares the original summary Git object
hashes and verifies blob identity between the paired archive and the
published site. It runs a final independent byte-exact restore for every
order. The deletion is an atomic, leased Git operation coupled to a
permanent provenance receipt in eppa-paired-data. If any check fails,
there is no retirement. Source commit identifiers in the manifest remain
historical provenance; the stable data URL is the paired archive branch.

Retirement does not change the main branch, any public catalogue files,
other research branches, or the older unconverted catalogue archive.
The remote repository size may not fall immediately: unreachable Git
objects are reclaimed on the server's schedule, and other reachable refs
may retain old objects. Do not force-rewrite research history or assume
that deleting a branch immediately removes its Git objects.

## Order 38

The pass-7 checkpoint contains all 814,216 graphs (407,108 pairs), with
complete degree strata and the verified original source archive digests.
The paired publication pins the successful final census, archive and Pages
heads. In addition to the existing per-pair digest verification, the
independent restore is compared directly to every original uncompressed
shard and summary. The full staged site must contain 3,720,581 records
across orders 1–38, with order 38 explicitly ordinary-only. Both new refs
are advanced by one atomic leased push only after all checks. The raw
checkpoint remains untouched pending a separately verified deployment and
retirement receipt.

## Order 39 and odd source checkpoints

Order 39 is complete, with 48,462 graphs in 24,231 complementary pairs and no self-complementary graphs. The final timeout was resolved exactly as K3 square K13 (23 maximal orbits). The paired v2 converter now accepts the verified flat odd-order checkpoint when its source summary proves zero singleton groups; it retains the exact original shard inventory and summary and restores each original JSONL byte. The format is unchanged for the existing even orders. A source containing a singleton is deliberately rejected by this v2 path; support for mixed singleton/pair groups will be implemented and regression-tested before such an order is published. The website decoder/editor accepts orders up to 47, with the browse range still determined by actual published coverage. Every publication is gated by actual measured website bytes, with warning at 700 MB and stop at 800 MB.

## Singleton-aware mixed complement archives (v3)

The mixed format retains ordinary pair payloads unchanged and adds two singleton tags, compact and raw, for records that are their own complementary isomorphism class. The native index must certify equality of the canonical graph and canonical complement, and the original record must link to itself. Mixed orders use `eppa-compact-groups-v3` and `eppa-group-archive-v3`. All two-record groups are stored first, then all singleton groups; the 512-record chunk size is even, so no pair straddles a chunk. `pairRecords` and `singletons` define the transition. The five-byte search indexes and exact code lookup count each original graph once. Source ordinals address original groups, not sorted records. The mixed source inventory records both group and record counts, and the restore verifies the exact original uncompressed SHA-256 for each shard and the concatenation. Existing v2 archives are untouched, including order 39. Order 41 will use this format only after the independent mixed-archive regression gate passes.
