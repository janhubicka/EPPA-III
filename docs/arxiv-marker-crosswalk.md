# Manuscript marker crosswalk (pre-review)

`arxiv-pre-review-markers.txt` records the exact source positions and
marker classes of the patched manuscript preview from the 28 November
Overleaf export, without copying the private manuscript to the repository.
It has 100 active marker occurrences, 98 distinct line anchors, in 86 Lean
source files. The linked proof revision is
`a039e6eefc5cce4d4f344bc4af197cbeedf1816e` (all ordinary build and
axiom-audit checks passed). This is not the final coauthor-approved text.

The strict release run produces `project-axioms.log`. After it passes,
obtain that exact-head artifact and in a Git checkout containing both
commits run:

```sh
python3 scripts/audit_manuscript_markers.py . \
  --audit-commit 8663029639d2d53e0e5914071747c98b4bc79954 \
  --inventory /path/to/project-axioms.log \
  --report marker-audit.json
```

Optional `--manuscript /path/to/patched/main-new.tex` checks the
manuscript SHA-256 and exact marker inventory as well. The script rejects
changed linked file blobs, non-declaration anchors, missing or ambiguous
directly audited names, and mismatched manuscript markers. Without an
inventory it checks source anchors and blobs only, not compiled axiom
coverage. The inventory must be from the supplied exact audited commit,
as established by the associated verification log and artifact manifest.

The marker inventory was extracted from the actual TeX candidate. The
automated crosswalk against the strict compiled declaration inventory
remains pending. This checks source/compiled identities; it does not
replace the final mathematical statement correspondence review. Regenerate
the inventory after Peter and David approve the manuscript and before
repinning to the immutable public release.

## Independently rechecked source anchors and named audit coverage

The patched TeX SHA-256 was rechecked against the manifest. It contains
58 verified, 33 related/conditional and 9 partial markers (100 occurrences,
98 distinct declaration anchors, 86 files). All 100 anchors were read at
the certified source revision; every anchor is a genuine declaration.
Comparing the declaration names with the 1470 individual entries in
`CheckAxioms.lean` certified in run 46182993591 gives 87 distinct linked
declarations already explicitly named. The remaining 11 declarations
were present in the successfully compiled project but were not individually
listed in that audit. They are now explicitly added to the named audit list
on main (1481 distinct entries). This adds no mathematical claims and
changes no proof source. Their individual axiom checks remain pending.
The already running strict audit covers all visible declarations in its
unchanged proof source and has not been restarted for this documentation
and audit-list refinement. Compare its complete inventory with the exact
marker manifest once available; the final release run must also check the
expanded named list.

The strict audit artifact has been downloaded, its SHA-256 matched against the Actions artifact digest, and its complete inventory independently re-parsed. All 11 newly named declaration targets occur with permitted axioms. The dedicated provenance workflow checks all 100 anchors and all 1,481 entries of the expanded named list against this exact compiled inventory. No additional Lean build is necessary for that identity check.

## Successful complete crosswalk

[Run 46194638047](https://github.com/janhubicka/EPPA-III/actions/runs/46194638047) passed. All 100 marker occurrences (98 distinct anchors in 86 files) resolve uniquely by defining module to declarations in the strict compiled inventory. All 1,481 entries of the expanded named list are present in that inventory. The downloaded artifact was rehashed and the actual patched TeX was independently matched to the crosswalk by SHA-256 and exact marker tuples. This establishes source and compiled declaration identity at the pre-review revision, not mathematical equivalence of every printed argument to its Lean counterpart. See [the verification record](arxiv-release-provenance-evidence.json). The final manuscript freeze still requires author review and regeneration if source locations change.
