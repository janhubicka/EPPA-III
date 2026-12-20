# Order 46 recovery preparation (20 December 2026)

Pass 59 (run 50648742408) produced source checkpoint
`a83ab3cea9308b1aa4cb2b92112de05afd7c0b25` and 34,068,274/34,333,800
completed graphs. Final-tail pass 60 (run 50655102693) is in progress.
No archival pass is launched until its final merged checkpoint is complete.
The index is `5b3bb5a9a5123fe30e302f7b492c4d39587c76cf`.

The exact reconstruction code is adapted from the independently restored order
44 codec, without changing its mathematical reconstruction. Two immutable
source/index shard pairs from pass 59 (degrees 6 and 21; 4,593 complement pairs,
9,186 graphs) were retrieved, Git blob IDs verified, native labels and
complement transports reconstructed, and every raw and packed byte compared.
See pair-reconstruction-regression.json. To repeat, retrieve the indicated
four blobs to a fixture directory named
`order46_degree06_shard0000.jsonl.gz`,
`order46-index_degree06_shard0000.jsonl.gz` and corresponding degree21 files,
using the pinned result/index commits; run the test script with a portable
graph-index built from the frozen source. The regression does not exercise the
native action normalizer or the orbital pipeline.

The new workflow only triggers on a new order46 recovery batch request; no
request is created by this preparation. It checks final source/index/Pages
heads, complete exact source certificate, inventory, contiguous shard ranges,
all 4,206 result and 4,206 index shards and their metadata inventories, absence
of other census/recovery/Pages work, and prior retrieved receipt. It is
read-only and is based on the proven order44 bounded workflow. It still needs
an actual bounded full-pipeline run on the final source; failures are not
evidence of recoverability. The inventory planner passed a synthetic complete
inventory regression with rejection of wrong ranges and digests (real pass59
tree augmented with dummy missing-object entries only for the test). These
are tests only, never archive inventory.

First obtain the final pinned inventories and exact Pages file byte count.
Construct a contiguous batch request with source/index/head, source_pass,
source_graphs=34333800, source_pairs=17166900, source_archive_{md5,sha256},
source_tree_bytes, index_tree_bytes, source_inventory_sha256,
index_inventory_sha256, current_site_bytes, total_shards=4206, batch=0,
batch_tag=order46-recovery-part-0000, first_shard=0, selected_shards,
selected_packed_bytes, selected_index_packed_bytes, expected_pairs,
previous_receipt=null, retirement_authorized=false. Take shard counts from
the source certificate and index manifest, SHA256 of sorted relative
path-tab-GitOID-tab-size-newline TSVs from both trees. Begin with a bounded
small batch and tune based on actual timings and archive size. Each subsequent
request must use the exact restored prior receipt path and SHA256.

The assembly and independent assembly audit adaptations are syntax-checked
only until all parts exist. The independent audit widens action indices to
16 bits and explicitly rejects masks beyond 64 bits rather than truncating.
The final site size and all-source stream digest must be computed and
independently verified from the actual immutable release, not estimated.
Source/history retirement is prohibited until all release, independent
retrieval, Drive, history, deployment and dependency migration gates pass.
Order49 must not start solving until order46 gates and ordinary catalogue
through47 are complete. No new substantial Git storage for order49.
