# EPPA III: arXiv validation companion release

Status: release candidate; do not tag or advertise as final before the manuscript, software, data rights and exact-head checks have been reviewed.

## Mathematical scope

The main formal endpoint is `EPPAIII.Primitive.smallWitnessNamedModelCases_iff_eppa_of_published_sources` in `EPPAIII/Primitive/PublishedRecognitionAssembly.lean`. It is a conditional equivalence for an actual embedding at the half threshold, in a vertex-transitive host. Its hypotheses include `PublishedRecognitionSources`, `OrthogonalSearchChecks`, `SmallPaleyExclusions`, `PrimitiveFiniteChecks`, and `NamedTaylorFiniteChecks`. The first packages published classification/recognition input, including Gardiner and the rank-three catalogue; the others specify finite checks. The theorem does not supply unconditional proofs of these hypotheses. See [the assumption inventory](wiki/Primitive-classification-assumptions.md) and `CheckAxioms.lean`. Python/C++ searches are independent evidence, not Lean proof terms.

The manuscript lives outside this repository. Record its final SHA (or archive checksum), statement labels and any remaining manual proof obligations before the release. Compare the released theorem statements against that exact version, including the meaning of the green validation marks.

## Reproduce the validation

Use the committed Lean toolchain and Lake manifest, without updating dependencies. The candidate manifest derives its inherited package revisions from the manifest in mathlib at the exact revision in `lakefile.toml`. Its suitability must be checked on a clean build.

```sh
bash scripts/verify_release_candidate.sh
```

The script preserves the exact commit and toolchain versions, build/axiom/finite-check logs, and software test log under `.lake/eppa-release-audit/<SHA>/`. For the complete historical figure and solver regression suite, install the additional dependencies in `eppa-tester/README.md` and run `make -C eppa-tester NAUTY=1 test` separately. Use an explicitly recorded alltrans order range and full enumeration when comparing against the classification. `--cover-shortcut` is constructive existence evidence, not exhaustive enumeration. Thresholds below one half are exploratory.

## Freeze and publish

Before tagging: obtain author approval for the statement correspondence and AI disclosure; verify third-party notices for the Holt–Royle census, figures and rank-three tables; agree on authorship and the license for original code (Apache-2.0 proposed, as in the BANANA companion); prepare citation metadata; check the exact-head CI. Keep all source data and its provenance with the release, subject to redistribution rights. Do not imply that a software license covers third-party data or manuscript figures.

Once approved, create tag `arxiv-v1` at the audited commit and make a source archive, rather than including generated Lake objects or executables:

```sh
git archive --format=tar.gz --prefix=EPPA-III/ -o EPPA-III-arxiv-v1.tar.gz arxiv-v1
sha256sum EPPA-III-arxiv-v1.tar.gz > EPPA-III-arxiv-v1.tar.gz.sha256
```

The paper should cite the exact tag and SHA, and link to the wiki as a navigable introduction. The companion archive and checksum can be uploaded as arXiv ancillary files if appropriate. Do not use the repository's moving default branch as the reproducibility identifier.

Catalogue provenance: Holt and Royle, *A census of small transitive groups and vertex-transitive graphs*, DOI `10.1016/j.jsc.2019.06.006`; [dataset](https://research-repository.uwa.edu.au/en/datasets/vertex-transitive-graphs-on-fewer-than-48-vertices/). Record source archives, order coverage and checksums; a bundled subset is not the entire census.
