# Computational companion: release reproducibility and attribution

The successful ordinary and strict Lean runs already executed the named
finite regression checks in an exact Git checkout. The original compact
software archives passed their archive-integrity checks, but a subsequent
inspection found that the compressed Section 8 certificate had been
excluded by the extension allow-list:

`checks/section8_binary_negative_certificate.txt.gz`

Git blob `ea3b12748598792a850f3a7cf33091137bf69e9f` is an input consumed
by `checks/section8_binary_negative.py`, not a build cache or artwork.
It must be included in both source archives, independently of the
optional catalogue cutoff. The revised packager explicitly requires
it and includes citation metadata, the pre-review marker manifest and
verification/provenance documentation. The old ZIP checksums remain
valid historical evidence, not the hashes of the corrected packages.

## Portable local checks

The downloaded computation archive from run 46187179431 was unpacked
and tested locally with the original source unchanged. Both C++17
solvers compiled with g++ -O3 -std=c++17 -Wall -Wextra -pedantic.
The classifier, rank-three CSV/generator and independent two-orientation
parameter-screening tests passed using Python and NetworkX 3.6.1.
The C++ adversarial unit tests passed with -Werror.

```sh
cd eppa-tester
make -j2
python3 tests/test_classify_eppa_witness.py
python3 tests/test_rank3_pipeline.py
python3 tests/test_rank3_screening.py
g++ -O2 -std=c++17 -Wall -Wextra -Werror -pedantic tests/test_eppa_common.cpp -o /tmp/eppa-test-common
/tmp/eppa-test-common
```

The complete figure/solver/census regression in `make test` additionally
requires python-igraph and the four graphical inputs listed below.
It was not run in the local environment because igraph was unavailable.
The dedicated lightweight release workflow rebuilds the corrected archives,
checks the included Section 8 certificate from an extracted ZIP, and repeats
the portable solver tests. It does not rebuild Lean or recompute the census.

## Confirmed original graphical inputs

| Exact path | Git blob | Purpose |
|---|---|---|
| eppa-tester/data/base_figures/clebsch.pdf | 688b7cf3ab9e768fa4e26360000ea8fdc29baa92 | Solver figure input |
| eppa-tester/data/base_figures/fourgrid.pdf | 6f89f7913e496977e6e65a89c0cc2d3980557e34 | Original drawing by Sofia Brenner; copied static figure |
| eppa-tester/data/base_figures/icosahedron.pdf | f477b061e880ab2b5e3f971351a6fd047cd2f49e | Solver figure input |
| eppa-tester/data/base_figures/schafli.svg | 5859f1db85d570242f153a148fd7d51a324eb4f0 | Layout/source artwork |

These were the four excluded computation paths in the earlier candidate.
Jan Hubička clarified that fourgrid.pdf is Sofia Brenner's original
drawing. The base Clebsch and icosahedron PDF inputs belong to the
project; the final manuscript Clebsch and icosahedron panels, however,
are solver-generated. The schafli.svg input is also solver-generated. The four exact files are now required by the computation
packager. The scripts `cp-clebsch.sh` and `cp-icosahedron.sh` read the original
base PDFs and select five and four generated SVG panels respectively;
`cp-all.sh` exports these to PDF, and copies Sofia's fourgrid.pdf unchanged.
Their attribution is recorded in
[arxiv-graphical-input-attribution.json](arxiv-graphical-input-attribution.json).
The software release uses Apache-2.0, while the paper retains its
separate publication licence. All 49 figures used in the manuscript
remain in the independently tested TeX package.

Original software is Apache-2.0; Holt–Royle source census is CC BY 4.0.
The catalogue producer archive is separately verified. The release
licence for the article and authorship of the software citation remain
author decisions.

## Remaining checks

The corrected software-archive workflow passed; see the historical evidence below. With attribution confirmed, a further lightweight archive run checks all four graphical inputs and executes the existing complete solver/figure/census regression from the extracted source.
After final approval, archive these exact inputs and the approved
attribution notices, record the new archive hashes and assemble the
final arXiv source package. The `anc/` data must not be required to
typeset the article. Do not replace the final TeX compilation with a
successful computational test.

## Corrected archive checks passed

[Run 46195874377](https://github.com/janhubicka/EPPA-III/actions/runs/46195874377) passed all steps. The extracted Lean archive independently replays the compressed Section 8 certificate for the six binary orthogonal models. The extracted computational archive builds both C++ solvers and passes the portable classifier, rank-three and C++ regression tests. After downloading the [artifact](https://github.com/janhubicka/EPPA-III/actions/runs/46195874377/artifacts/15284015062), all source-file inventory hashes, nested ZIP checksums and the artifact SHA-256 were rechecked locally. The four graphical inputs were excluded from those historical ZIPs. They are now included in the updated package. The full regression from the updated archive is pending.

The corrected archives are 1,615,541 and 771,723 bytes, respectively. The previous archive sizes and hashes are historical. See [corrected software archive evidence](arxiv-corrected-software-evidence.json).
