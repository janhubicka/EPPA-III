# EPPA III arXiv release checklist (working candidate)

This follows the [BANANA release procedure](https://github.com/janhubicka/lean-BANANA/blob/main/docs/arxiv-release.md). The paper is **not frozen**: Peter and David are reviewing the manuscript. No arXiv version tag should be published until all four authors approve the exact final text.

## A. Article

- [x] Prepare and audit Lean markers against the last successful verification snapshot.
- [x] Prepare the catalogue URL and remove review-only warnings as requested by the authors.
- [ ] Apply the agreed final marker/bibliography patches to the actual Overleaf source. A compiled pre-review source candidate has been prepared.
- [x] Check the supplied export's source completeness, all active references, citation keys and figure paths; compile both the original and proposed patch.
- [ ] Final external bibliography and AI disclosure review (EPPA II status and final software pin remain). See [pre-review source audit](arxiv-source-pre-review-audit.md).
- [ ] Receive Peter and David's review and resolve the final mathematical/editorial decisions.
- [ ] Freeze the approved TeX, bibliography, style files and figures.

## B. Lean

- [x] Checked imprimitive classification and conditional primitive classification at earlier verified snapshots.
- [x] Complete Theorem 9.1 build, named axiom audit and independent regressions: [run 46182993591](https://github.com/janhubicka/EPPA-III/actions/runs/46182993591) at a039e6eefc5cce4d4f344bc4af197cbeedf1816e, merged by PR #409 into cc38c3469a0e15b71e376c8fc12f452f50523c07. The integrated strict replay audit has also passed.
- [x] Pin direct and transitive dependencies in lake-manifest.json; candidate lockfile constructed from the pinned mathlib manifest.
- [x] Verify the lockfile and all nine pinned dependency checkouts on the integrated candidate; Lake did not alter the committed pins.
- [x] Clean project build without a cached project build passed.
- [x] Fresh kernel replay and direct project declaration inventory passed (6,703 visible declarations; 10,418 inaccessible private constants excluded from direct inventory).
- [x] Verify pre-review source/compiled marker identity for all 100 occurrences and all 1,481 named targets; [exact evidence](arxiv-release-provenance-evidence.json).
- [ ] Confirm final manuscript statement correspondence and preserve the rank-three/Gardiner and independent computation trust boundaries after coauthor approval.
- [x] Archive build logs, axiom reports, source/dependency hashes and verification command; [verified artifact evidence](arxiv-strict-audit-evidence.json). Permanent release publication remains pending.

## C. Software and catalogue

- [x] Add the same Apache-2.0 software licence as lean-BANANA, with explicit third-party boundaries.
- [x] Resolve the outstanding graphical-input attribution: fourgrid.pdf is Sofia Brenner's drawing; the final Clebsch and icosahedron panels and schafli.svg are solver-generated; the base PDFs are project-owned inputs. Preserve the recorded Holt–Royle and dependency attribution.
- [ ] Finish release README, wiki proof map and software citation authorship approval.
- [ ] Freeze a complete catalogue snapshot by immutable commit, index SHA-256 and per-order data digests. The website remains live.
- [ ] Archive the exact paper-specific model, figure, recognition and solver certificates irrespective of the optional census cutoff. The actual Schläfli obstruction and all 19 Clebsch/Schläfli panels have been checked against the supplied export; retain the paper-specific inputs in the final archive.
- [x] Independent strict finite regressions and actual catalogue-integrity checks passed. Original C++ solvers also compiled locally from the downloaded candidate; classifier, rank-three and adversarial unit tests passed.
- [x] Repackage the software sources with the required compressed Section 8 certificate and updated citation/evidence files; extracted-archive certificate and portable solver tests passed in run 46195874377. See [file-specific reproduction audit](arxiv-computation-reproduction.md). The graphical input attribution is confirmed; the next extracted-archive run will install python-igraph and execute the full figure/solver/census regression.
- [x] Measure the compressed catalogue payload by order and prepare a [size-budgeted packager](arxiv-catalogue-packaging.md).
- [x] Package and independently audit actual complete prefixes 1–27 and 1–31; both passed in run 46187179431. Record SHA-256 and exact data revision. Prefer order 31 if the final upload budget allows. Final archive freeze remains pending; preserve all paper-specific inputs regardless of cutoff.
- [ ] Publish the full immutable dataset outside arXiv, preferably with a dataset DOI, and cite it from the paper.

## D. Release and submission

- [ ] Verify exact final manuscript and formalisation source hashes and update the versioned margin links.
- [ ] Obtain authors' approval of software citation, AI disclosure and release scope.
- [ ] Publish the approved immutable arxiv-v1 software tag/release; archive sources, dependency manifest, tests, documentation and licence.
- [ ] Prepare the final arXiv source archive and optional ancillary archives, measure actual upload size, compile the TeX independently, and verify the arXiv-processed PDF. Do not omit required figures.
- [ ] Record the assigned arXiv identifier in the repository and software/data citations.

## Catalogue size policy

The catalogue is optional supplementary data, not the source of mathematical proof. Preserve the full set of paper-specific checks independently. Include only a complete prefix of the optional general census, never a silently incomplete order. Choose the final cutoff by the actual compressed package size, after allowing room for all required TeX, figures, Lean sources and computation certificates. The full website includes duplicate search/analysis material and is not the appropriate ancillary archive.

See [arXiv ancillary files](https://info.arxiv.org/help/ancillary_files.html) and [oversized submissions](https://info.arxiv.org/help/sizes.html). Ancillary files are version-specific; keep the manuscript's typesetting independent of them.

## Reproducibility

After merging the validated proof branch, use the candidate lockfile and exact-head verification. Do not run lake update during verification. Commit and record the final verification results rather than treating a prepared checklist or script as a passed audit.

## Strict release audit prepared

The workflow `.github/workflows/eppa-release-audit.yml`
is intentionally separate from the incremental development workflow. It
runs manually or on a PR changing only the release-candidate marker.
PR #409 has been integrated; the release workflow verifies the exact selected revision using the
committed transitive dependency lockfile, a clean project build, the existing
named axiom audit, a direct visible-declaration inventory, fresh Lean kernel
replay, source hygiene, module reachability and existing independent finite
checks. It archives exact-head evidence. The new audit tools are adapted
from lean-BANANA (Apache-2.0). Inaccessible private declarations are counted
separately, not silently claimed to be directly audited. The exact final
manuscript declaration crosswalk is still a separate gate.

Use `lake exe cache get` and `bash scripts/verify_release_candidate.sh`
in a clean checkout. The strict audit is implemented and the release-candidate marker PR will
trigger the integrated run. No permanent release tag is authorized until
manuscript review is complete.


The first strict run was interrupted by runner shutdown, not a Lean error.
The retry of [run 46184365388](https://github.com/janhubicka/EPPA-III/actions/runs/46184365388) passed every step, including the clean build, pinned dependencies, all visible declarations, fresh kernel replay and independent computational regressions. The downloaded ZIP was rehashed locally and its inventory independently parsed.

The [ancillary archive candidate workflow](arxiv-catalogue-packaging.md#actual-ancillary-archive-candidate-workflow) is implemented; it packages and audits the frozen 27/31 prefixes plus the software archives. Actual-data packaging and integrity checks passed. See the [evidence](arxiv-ancillary-candidate-evidence.json). Final licence clearance remains pending.

The [pre-review marker crosswalk](arxiv-marker-crosswalk.md) records all 100 active manuscript markers. The exact compiled inventory comparison passed against the strict audit evidence.

All 100 pre-review marker anchors have been individually re-read at the certified source. The 87 distinct targets in the successful named audit are identified, and the remaining 11 targets are added to CheckAxioms.lean (1481 distinct entries). All 11 newly listed targets are present in the independently re-parsed successful direct inventory. The complete automated marker crosswalk passed without another Lean build. This does not modify any formal proof.

The [catalogue producer provenance audit](arxiv-catalogue-producers.md) now verifies the six final expansion checkpoints against the frozen index. The catalogue-generation code differs from the main-branch paper solver; a separate exact producer-source companion archive has been generated and independently checked. Do not interpret a resumed final pass as a fresh run on all rows.


The final provenance workflow passed: pre-review crosswalk and all 1,481 named targets checked, and ten historical producer source trees archived. It did not invoke Lean or rerun the census. Publication remains conditional on the final author-approved freeze.

The candidate software citation metadata now matches the existing collective attribution in the supplied manuscript. Individual software authorship remains for author approval. The combined candidate components (including producer and verification evidence) total about 8.76 MB for order 27 or 25.15 MB for order 31, before final packaging overhead and any approved additional inputs.

The corrected software source ZIPs and their inventories passed all checks. Combined candidate component sizes are now 9,457,719 bytes (order 27) or 25,853,385 bytes (order 31), excluding final packaging overhead and additional approved inputs. The four graphical input paths have now been confirmed as original project work and are included in the revised computation packager. The actual TeX remains under review. The public journal record confirms the published EPPA I reference (2025, volume 170, pp. 203–224, DOI 10.1016/j.jctb.2024.09.003); no public successor to the cited EPPA II in-preparation reference was identified. Confirm EPPA II status with the authors.
- [ ] Verify the updated archive containing all four original graphical inputs, including the complete existing solver/figure/census regression from extracted sources. No Lean rebuild is needed.
