# Order 46: completed immutable recovery

The final order46 data and index commits were respectively
`88f43f90d5e1732a1805324aa2bfd94fc4c94685` and
`5b3bb5a9a5123fe30e302f7b492c4d39587c76cf`.

The exact packed source and index files, source certificate, all metadata and
labels are recoverable from the [immutable release](https://github.com/janhubicka/EPPA-III/releases/tag/order46-exact-recovery-v1).
All 32 parts passed independent retrieval and restoration. The complete
ordinary orbital catalogue through order 47 is live. Use
`scripts/verify-order46-published-predecessor.py` instead of querying raw Git
branches for the completed predecessor.

Historical commit and tree objects and superseded blobs from both orphaned
Git histories are preserved in eight exact ZIP segments in the independently
verified [Drive folder](https://drive.google.com/drive/folders/1j9aRVmxTlhr0k4skYpndOXKM2OI-U7z0).
Use the exact file names, byte lengths and SHA256 values in
`historical-drive-receipt.json`. Concatenate in ascending part order and
run `python3 scripts/restore-order46-historical-delta.py ARCHIVE.zip`.
It verifies 533 object IDs, all historical parent/tree links, and both
complete final trees against the immutable inventories. To reconstruct
locally, also restore every final source/index file from the immutable
release, and use the optional --source-root, --index-root and --output
arguments. No remote writes are necessary. Run 51066877871, artifact
17550687311, and the original audit bytes are preserved in the receipt.
The actual archive was independently re-downloaded in its entirety and
verified after transfer, not merely checked using Drive metadata.

The current working source branches and workflow/website files were
inspected for dependencies on the dedicated order46 branches. The published
restoration verifier now uses the original inventory digests verified by
the historical audit, so it remains usable after raw branch retirement.
The old completed source, indexed census, batch preparation, release
producer and historical packaging jobs are guarded against re-opening
the finished census. The independent published restore and site workflows
remain available; the ordinary public catalogue URLs are unchanged.

No refs were deleted by this migration. Actual retirement requires a
fresh exclusive ancestry and reachability audit and a successful
migration verification; reported repository size is not a measurement
of reclaimed space until after retirement.
