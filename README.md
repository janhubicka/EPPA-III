# EPPA-III formalization

Lean formalization and independent validation notes for *[Graphs with small EPPA witnesses](https://arxiv.org/abs/2612.19397)* (David Bradley-Williams, Sofia Brenner, Peter J. Cameron and Jan Hubička, 2026), [arXiv:2612.19397](https://arxiv.org/abs/2612.19397) · [PDF](https://arxiv.org/pdf/2612.19397).

The manuscript is **not edited in this repository** by the formalization workflow.

## Suggested manuscript corrections

The author-facing, source-anchored register is
**[validation/suggested-corrections.tex](validation/suggested-corrections.tex)**.
It distinguishes confirmed errors, proposed localized replacement wording,
paper-level proof repairs, and unresolved dependencies. All entries are
*proposed* until the authors review them; no original manuscript TeX is changed.

The [16 October exceptional-case checkpoint](validation/section3-exceptional-checkpoint-2026-10-16.tex) records current C5/R3 proof boundaries and source-local repairs.

The [general C5 profile dichotomy note](validation/section3-c5-proper-profile-dichotomy.tex) records a stronger orbit-saturation proof that avoids assuming uniform cross-degree.

The [proper-profile C5 outside graph note](validation/section3-c5-proper-outside-cycle.tex) records a conditional direct proof of the complementary five-cycle, and a warning about the primitive Petersen case.

The [empty/full C5 profile proof](validation/section3-c5-empty-full-profiles.tex) handles the last profile alternative in Claim 3.19 and tracks its Lean boundary.\n\nThe [C5 remaining host-case audit](validation/section3-c5-complete-case-analysis.tex) includes reproducible primitive/imprimitive finite certificates and a short list of remaining Lean identifications.

The [canonical C5 matching case](validation/section3-c5-matching-profiles.tex) develops the cross-degree-one proof without assuming any outside labels, keeping the primitive Petersen obstruction separate.

The [canonical matching host graph identification](validation/section3-c5-matching-models.tex) records the two explicit ten-vertex models and the remaining primitive Petersen exclusion.\n\nThe [Petersen primitivity note](validation/section3-c5-petersen-primitivity.tex) gives a one-automorphism proof of the primitive exception in Lemma 3.18, with corresponding Lean certificate.

The [actual-host primitive obstruction note](validation/section3-c5-actual-host-primitive-exclusion.tex) transports the Petersen certificate through the verified matching-host equivalence.

The fuller historical audit remains in
[validation/issues.tex](validation/issues.tex), with a focused
[Section 3 report](validation/section3-rest.tex) and supporting
[finite verification scripts](checks/).

First target: generalised clique covers (Definitions 1.5--1.6, Lemma 3.7 and Claims 3.8--3.11).

Build using the pinned toolchain and dependency manifest: `lake exe cache get && lake build`. For the named-declaration audit, run `lake env lean CheckAxioms.lean > axioms.log 2>&1` followed by `python3 scripts/check_axioms.py axioms.log CheckAxioms.lean`. Do not run `lake update` in a release-verification checkout. The lockfile passed the integrated release candidate verification.

The named-axiom audit checks the listed declarations; the strict release audit also enumerates all accessible project declarations and replays the compiled environment. The main classification equivalence is conditional on the documented external recognition and finite-check inputs; the manuscript's individual printed proofs are not all independently formalized.
The exact complement-transport theorem is in `EPPAIII/EPPA/ComplementTransport.lean`; it complements both selected graph and host.

The [R3 singleton matching proof](validation/section3-r3-singleton-matching.tex) constructs the actual outside labels and induced graph forms without an assumed block action.

## Computational tools and figure generation

The [`eppa-tester/`](eppa-tester/README.md) directory packages the audited ISO C++17 EPPA solvers (`eppa` and `eppa_transversal`), paper figure reproduction scripts (`cp-all.sh`), Theorem 1.2 witness recognition (`classify_eppa_witness.py`), Lemma 7.1 rank-3 screening (`generate_rank3_screening_table.py`), bundled `alltrans` catalogue data, and automated regression tests (`make -C eppa-tester test`). See [Computational Tools](docs/wiki/Computational-Tools.md) and [Transitive Graph Catalogue](docs/wiki/Transitive-Graph-Catalogue.md).

## Reorganised manuscript (16 October 2026)

The double-cover reduction is now Lemma 5.12 in §5.3 and the remaining imprimitive classification is in §6 (Proposition 6.17). See [source map](validation/section5-6-source-map.tex) and [validation changelog](validation/CHANGELOG.md). The original manuscript remains frozen. New Lean assembled theorem: `EPPAIII.BlockSystems.transitive_eppa_double_cover_classification`.

## Section 5.1 partial two-graph switching (22 October 2026)

The complete statement of `lemma:gtg`, including arbitrary finite-domain partial injections, is now Lean-verified. See the [completion checkpoint](validation/section5-partial-switch-complete-20261022.md) for exact exported theorem names, proof dependencies, CI provenance and the frozen-manuscript review boundary.

## Structural proofs of the Clebsch and Schläfli obstacle criteria

A [standalone note (LaTeX)](notes/clebsch-schlafli-obstacles.tex) and its
[annotated Markdown proof](validation/section9-clebsch-schlafli-structural-20261128.md)
give non-enumerative proofs of the arbitrary-selection EPPA criteria in
Theorem 9.1. The complete Lean obstruction criteria passed the [exact-head
build and axiom audit](https://github.com/janhubicka/EPPA-III/actions/runs/46182993591)
and independent regressions. PR #409 integrated the proof sources. The
strict integrated release audit with the new lockfile also passed.
The recovered manuscript's Schläfli figure PDF and SVG have been checked
directly and their highlighted graph is isomorphic to the formal pattern.

## arXiv article and reproducibility

The article is available as [arXiv:2612.19397](https://arxiv.org/abs/2612.19397) ([PDF](https://arxiv.org/pdf/2612.19397)). Follow the [release checklist](docs/arxiv-release-checklist.md), which separates mathematical approval, exact-head Lean verification, independent computation and the versioned source archives. The [interactive catalogue](https://janhubicka.github.io/EPPA-III/) continues to grow independently of the article's frozen snapshot.

## Verified release candidate

The [strict release audit](https://github.com/janhubicka/EPPA-III/actions/runs/46184365388) passed at `8663029639d2d53e0e5914071747c98b4bc79954`: 562 reachable Lean source files, 6,703 directly audited visible declarations in 561 modules, clean build, dependency-pin checks, fresh kernel replay and independent regressions. The 10,418 inaccessible private constants are excluded from the direct inventory, not claimed to have been individually checked. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audited dependencies. See the [exact evidence and hashes](docs/arxiv-strict-audit-evidence.json). All 100 pre-review manuscript marker occurrences resolve to directly audited declarations, and the expanded 1,481-name audit list is covered by the same successful inventory. The historical catalogue producer archive also passed its separate [provenance audit](docs/arxiv-release-provenance-evidence.json). This audit pertains to the verified pre-review software and manuscript snapshot; for the released article, see [arXiv:2612.19397](https://arxiv.org/abs/2612.19397).

## Licence

The original project software is licensed under [Apache-2.0](LICENSE), as in lean-BANANA. See [third-party attribution and licence boundaries](THIRD-PARTY.md). The manuscript, third-party data, and imported materials retain their respective publication and distribution terms.
