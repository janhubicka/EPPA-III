# Ancillary catalogue packaging

The live website is not the arXiv ancillary archive. Its search indices,
obstacle analyses and rendering assets are not needed to preserve the
authoritative catalogue records.

## Measured storage inventory

Published website revision `7e5e273975d3752bc4f3d1260ddd8cdc95f52abc`
has a gzip storage manifest with 2,751 payload files and total packed
website size 57,207,616 bytes. The gzip checksum inventory was decoded
and its CRC and uncompressed size checked. Summing **only** the catalogue
JSONL payloads (or their lossless browser shards and reconstruction sequence)
gives:

| Complete orders | Hosts | Compressed catalogue bytes |
|---|---:|---:|
| 1–23 | 3,489 | 414,109 |
| 1–25 | 19,459 | 3,284,975 |
| 1–26 | 23,695 | 4,005,551 |
| 1–27 | 25,129 | 4,263,018 |
| 1–28 | 50,979 | 9,866,011 |
| 1–29 | 52,161 | 10,070,516 |
| 1–30 | 98,469 | 21,120,575 |
| 1–31 | 100,661 | 21,548,475 |

Orders 32 and 34 are missing; 33 and 35 are not part of a contiguous
complete prefix. These are measured existing compressed payload totals,
not exact sizes of a newly created ancillary ZIP.

## Build a frozen archive

Use a checkout containing the authoritative catalogue-data commit. For
example, the current observed data revision is
`73357a10b366fd9c6204c9ffa58220938ea1bf83`. It is a candidate, not a
published paper release.

```sh
git fetch origin eppa-catalogue-data
python3 scripts/package_arxiv_catalogue.py /path/to/data-checkout ../eppa-catalogue.zip \
  --commit 73357a10b366fd9c6204c9ffa58220938ea1bf83 \
  --max-order 27 --min-order 23 --budget-mib 10
(cd .. && sha256sum --check eppa-catalogue.zip.sha256)
```

The packager uses exact Git objects, checks the original index and complete
per-order data digests, row counts, status, and minimum selection threshold,
and verifies the compressed archive by rereading its data. Its subset index
identifies precisely the included complete orders, and the provenance
directory preserves the original index and source attribution. It selects
the greatest complete cutoff fitting the given budget. Fixed timestamps
and ordering make the ZIP reproducible with the same Python/zlib version.

The initial 10 MiB budget is an internal catalogue budget, **not a statement
of an arXiv upload limit**. After the manuscript is approved, measure the
entire final submission, including the mandatory figures, formalisation
source archive and exact paper-specific computation certificates. The
optional general census can be reduced without losing any certificate used
by the paper. For the 27-vertex Schläfli graph in particular, preserve the
paper-specific model/check even if the catalogue cutoff is smaller.

The full catalogue stays available independently; record the immutable
source commit and preferably a dataset DOI. Use arXiv's version-specific
ancillary-file mechanism, subject to its actual submission constraints.
See https://info.arxiv.org/help/ancillary_files.html and
https://info.arxiv.org/help/sizes.html.

**Validation status:** the published size inventory is measured; the
packager has passed local synthetic Git-checkout tests using the exact
committed source blob 1ce188be24f2cf37ed3c3eb0e832bae434218ff7:
reproducible bytes, exact data and SHA-256 preservation, automatic cutoff,
budget-floor rejection, corrupt checksum rejection, threshold rejection,
and rejection of gaps. The full-data frozen checkout and actual final
package size still need checking.

## Actual ancillary archive candidate workflow

The lightweight workflow `.github/workflows/eppa-ancillary-candidates.yml`
packages exact source and catalogue Git objects, independently of the strict
Lean build. It tests complete prefixes through orders 27 and 31 of frozen
catalogue commit 73357a10b366fd9c6204c9ffa58220938ea1bf83, with internal
budgets 10 and 28 MiB respectively. These budgets are not arXiv policy limits.
The output comprises separate Lean and computational source ZIPs, catalogue
ZIPs, SHA-256 checksums, software inventories and per-order audit reports.
The optional general census can be removed without removing the paper's
specific model and regression inputs. The catalogue record audit checks
literal induced subgraph labels, automorphism-generator adjacency and
transitivity, metadata and complement references. It is an integrity audit,
not a fresh EPPA computation or proof of the producer's group maximality.
Binary base figure inputs omitted by the software packager are itemized;
review their redistribution terms before the final archive. All required
manuscript figures are already present in the separate source candidate.
The packaging workflow runs on a dedicated marker PR, avoiding another
incremental or strict Lean build. Until its results pass and the authors
approve the final scope, these remain pre-review artifacts.

## Exact candidate archives: verified

[Run 46187179431](https://github.com/janhubicka/EPPA-III/actions/runs/46187179431) completed successfully; [download candidate artifacts](https://github.com/janhubicka/EPPA-III/actions/runs/46187179431/artifacts/15279539884). All four archive checksums and catalogue record-integrity checks passed. The permanent evidence is recorded in `arxiv-ancillary-candidate-evidence.json` (exact software and catalogue revisions, hashes, byte sizes and counts).

| Archive | Bytes | Scope |
|---|---:|---|
| Lean source | 1,265,161 | 624 tracked files |
| Computational source | 421,566 | 165 tracked files |
| Catalogue 1–27 | 4,070,186 | 25,129 hosts; 252,853 selections |
| Catalogue 1–31 | 20,465,852 | 100,661 hosts; 1,264,605 selections |

With the 290,531-byte pre-review manuscript archive, the sum of the four relevant components is 6,047,444 bytes for order 27 or 22,443,110 bytes for order 31 (excluding small metadata and final container overhead). Prefer order 31 if the final submission budget allows it, otherwise 27. This is not a commitment about the arXiv submission system's actual acceptance threshold. The candidate workflow artifacts are temporary; reproduce the final archives after the approved freeze. The binary base-figure exclusions in the software inventory still require review; the main TeX candidate contains all necessary published manuscript figures.

## Include the historical producer companion

The [verified producer companion archive](arxiv-catalogue-producers.md#successful-historical-source-archive) adds 2,553,683 bytes. The strict verification evidence archive adds 156,055 bytes. Together with the previously measured manuscript, Lean, computational and catalogue archives, the total candidate component sizes are 8,757,182 bytes for the 27-prefix and 25,152,848 bytes for the 31-prefix, excluding minor metadata, final ZIP/container overhead, and any approved additional inputs. The actual submission size must still be tested in arXiv's upload system. A compact complete prefix through order 27 is the fallback; preserve the full frozen dataset and producer evidence at a permanent external location regardless of the arXiv cutoff. The live website is independent of this release snapshot.

## Software archive correction

The previous software ZIP hashes record historical candidates. The [file-specific reproduction audit](arxiv-computation-reproduction.md) identified one essential compressed Section 8 certificate omitted by the old extension filter. The revised packager requires that certificate in both source ZIPs and includes the newer release metadata and citation. Recompute the software sizes and total submission budget after the dedicated lightweight check passes. The already verified catalogue and producer archives are unaffected.

The corrected software archive workflow has passed. With the updated software ZIPs (1,615,541 and 771,723 bytes), the sum of all six main candidate components, including the TeX package, producer archive and strict audit evidence, is 9,457,719 bytes for order 27 and 25,853,385 bytes for order 31. These are measured component totals, not a guarantee of arXiv acceptance. See [updated checksums](arxiv-corrected-software-evidence.json).

The project-owned base PDFs and solver-generated SVG have now been attributed and approved for inclusion in the computation companion. The fourgrid.pdf drawing is Sofia Brenner's; the final Clebsch and icosahedron panels are solver-generated. The packager requires all four. Final software archive sizes will be refreshed after the complete extracted-source regression; the older totals remain historical.
