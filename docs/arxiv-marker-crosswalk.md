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
