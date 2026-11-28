# Pre-review arXiv source audit (28 November 2026)

This records the supplied Overleaf export only; no final manuscript approval
is implied. The private manuscript is not copied into this repository.

- Export SHA-256: 44299b9ca281ca6176bd18fbfbc9efbececc25fcda609aace55b6d93dcf2b9c9.
- main-new.tex SHA-256: ef57dd4d146dbc6f010e12eeca8a5a63076c558f96ca2a4a8df87d762f54ed51.
- small_eppa_witnesses.bib SHA-256: 54db05c8b0b992c6fbf80ab9d60d6dd3865e55f3f6ee2a07614a8ab0f05170c0.

## Source and build

All 47 active citation keys are supplied by the 70-entry BibTeX file
(23 unused entries). No duplicate bibliography keys or duplicate
labels; all active cross-reference labels and all 49 figure paths exist.
The export includes the catalogue website in Section 2.6. No active
review-only proof-warning or Rehorek note calls were found in the
document body. Historical commented review material remains.

Both the untouched source and the proposed marker/bibliography patch
compiled with pdfLaTeX/BibTeX to 71 pages, with no unresolved citations
or cross-references. The local BibTeX executable needed explicit selection
because its default symlink was broken. Some margin notes are moved by
LaTeX and there are small existing overfull boxes; the final PDF layout
must still be checked after the approved manuscript is frozen.

A 52-file pre-review source archive (main-new.tex, small_eppa_witnesses.bib,
main-new.bbl and all 49 active PDF figures) measures 290,531 bytes.
SHA-256: 419ec69d8758aa3f3dc835caff75a468cc319726d06096af21f74c9e7f58b480.
The source package is independent of ancillary data. This is a tested
pre-review candidate, not the final upload archive; remove internal
historical comments and repeat the clean build after coauthor approval.

## Proposed citation and marker changes

The 99 existing links were pinned to the earlier certified 443df39
revision. Between that revision and a039e6e, the existing linked proof
files are unchanged except for the appended Taylor triple theorem in
TaylorObstacleFull. The new patch pins the certified a039e6e revision,
updates the general Taylor, both triangular cases and final Schläfli
markers, removes the obsolete pending note, and updates the formal
verification statement and the software bibliography citation to match.
The final arxiv-v1 pin is deferred until strict release verification.

The article and dataset references for Holt–Royle are correct:
https://doi.org/10.1016/j.jsc.2019.06.006 and
https://doi.org/10.5281/zenodo.4010122.
The Guo–Vasil'ev–Wang published journal reference
(https://doi.org/10.1007/s40304-025-00456-3) remains online-first
according to the publisher; the redundant preprint note can be removed.
The Wang–Vasil'ev–Revin translation has DOI
https://doi.org/10.1134/S0081543825600772, confirmed by the original
journal's translation reference. Radziszowski's Small Ramsey Numbers
living survey has revision 18 (24 April 2026), DOI 10.37236/21.
The 2026 journal citations for the two Ramsey papers were also confirmed.
The EPPA II citation remains marked in preparation: authors should
confirm its publication status or supply an accessible reference.
A full final external reference and attribution audit remains due.

## Figure correspondence

See [the updated direct figure audit](../validation/section9-schlafli-figure-provenance.md).
The exact Schläfli obstacle PDF and SVG match the Lean pattern X.
All 19 Clebsch and Schläfli maximal-witness panels correspond to their
previously checked graph certificates.

## Strict audit run

The first strict release run 46184365388 passed the exact source and
pinned dependency setup, project-source hygiene (562 Lean files),
module reachability (zero unreachable modules) and four release
regression tests. The runner received a shutdown signal (exit 143)
during the fresh project build, without a reported Lean proof error.
The failed job was requeued. The strict audit remains incomplete;
do not infer kernel replay success from the already successful
Theorem 9.1 build and named axiom audit.
