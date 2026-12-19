# Order 44 exact recovery and Git history
The definitive public recovery source is [immutable release order44-exact-recovery-v1](https://github.com/janhubicka/EPPA-III/releases/tag/order44-exact-recovery-v1). Its manifest and original inventory are pinned by the publication receipt in this directory. All 28 release parts were independently retrieved and restored before deployment; all 4,791 paired shards, including the original result and index streams, labels and metadata, were checked against both original Git trees. The source certificate and original summary are preserved here and in the recovery archive.

The [public catalogue](https://janhubicka.github.io/EPPA-III/) is a semantic view, not a substitute for byte-exact archive retrieval. Publication and deployment runs: 50486179447 and 50486458150. The final ordered raw-result SHA256 is 61b50b99340446cc031056fbcab195bdf6087c6cecdfcd5b68e16c1f9fb49f8d.

The checkpoint branch histories also contained 224 superseded blobs (99 partial shard versions and 125 metadata versions), unavailable in the final tree. A separate verified recovery package contains those blobs and every exact commit and tree object of both orphan histories. See historical-drive-receipt.json for the ordered three-part independent backup, and historical-audit.json for the ancestry check. Concatenate the three downloaded parts in order; run:

```sh
cat order44-historical-delta.zip.part-0{0,1,2} > order44-historical-delta.zip
sha256sum order44-historical-delta.zip
python3 scripts/restore-order44-historical-delta.py order44-historical-delta.zip
```

For complete local Git reconstruction, recover the final packed files from the immutable ZIPs using the checked-in recovery tools. Place the original `order44/` and `order44-index/` directories beneath separate source and index root directories. Then add `--source-root /absolute/source-root --index-root /absolute/index-root --output /absolute/new-local-bare.git` to the command. The tool reconstructs exact Git objects and both original refs locally; it does not push or modify GitHub. All earlier partial checkpoints are reconstructible by their preserved original object IDs. This additional backup must not be replaced by a redundant GitHub branch.
