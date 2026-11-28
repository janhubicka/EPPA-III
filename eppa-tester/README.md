# EPPA-III Computational Tools (`eppa-tester`)

This directory contains the C++ EPPA solvers, manuscript figure reproduction scripts, Theorem 1.2 witness classifier, rank-3 parameter screening generator, and vertex-transitive graph catalogue verification pipeline for *Graphs with Small EPPA Witnesses*.

## Contents

| Path | Purpose |
|---|---|
| `eppa_common.h` | Shared ISO C++17 graph, automorphism/block-system, triangular/homogeneous recognizer, layout scorer, SVG/graph6/metadata library |
| `eppa.cpp` | Inductive BFS solver enumerating all inclusion-maximal EPPA subgraphs (up to `Aut(G)`) and minimal EPPA obstructions |
| `eppa_transversal.cpp` | CEGAR solver discovering minimal EPPA obstructions and generating maximal independent sets of the obstruction hypergraph |
| `Makefile` | Builds `eppa` and `eppa_transversal`, runs `test`, or regenerates figures |
| `solve_graph.sh` | End-to-end driver (`.pdf` or `.txt` -> `get_gens.py` -> C++ solver -> `generate_pdf.py`) |
| `cp-all.sh`, `cp-*.sh` | Reproduces all SVG/PDF graph figures used in the manuscript |
| `generate_uhgraphs.py`, `generators/` | Python geometric/algebraic layout generators (Petersen, `J(6,3)`, `R_3`, `C_5`, Schläfli, GQ(2,4), diffs, rank-3 candidates) |
| `classify_eppa_witness.py` | Verifies hosts and `(H, G)` pairs against Theorem 1.2 & `classification_templates.json` |
| `generate_rank3_screening_table.py` | Generates Lemma 7.1 rank-3 parameter screen and exact subconstituent isomorphism audit from `data/rank3/small_rank3_graphs.csv` |
| `extract_alltrans.py`, `generate_alltrans.py` | Extracts Holt–Royle `alltransN.tar` archives and converts vertex-transitive graph6 catalogues into EPPA `.txt` inputs |
| `run_alltrans_catalogue.py` | Parallel batch runner executing `eppa` / `eppa_transversal` and `classify_eppa_witness.py` over vertex-transitive graph catalogues |
| `data/` | Bundled `alltrans` `.g6` files (`n = 4..23, 25, 27`), base figures (`clebsch.pdf`, `icosahedron.pdf`, `schafli.svg`, `fourgrid.pdf`), `small_rank3_graphs.csv`, and large rank-3 `.txt` inputs (`data/check/`) |
| `tests/` | Unit tests and regression suite (`test_eppa_common.cpp`, `test_classify_eppa_witness.py`, `test_rank3_pipeline.py`, `test_rank3_screening.py`, `run_regression_tests.py`) |

## Data-first quick start (recommended)

Install C++17, make, libnauty development headers and Python 3.10+ with NetworkX. For example on Ubuntu 24.04: `sudo apt install g++ make libnauty-dev pkg-config`. The native solver requires no Python automorphism wrapper. The legacy figure and Bliss workflows still require python-igraph and optional PDF tools.

```sh
make NAUTY=1
./eppa --format g6 --threshold 1/2 --json witnesses.json 'IheA@GUAo'
python3 classify_eppa_witness.py --generalised-cover graph.g6 # parameters and isomorphism
python3 classify_eppa_witness.py witnesses.json
./eppa_transversal --format g6 --threshold 1/3 --json thirds.json 'IheA@GUAo'
./eppa --format g6 --threshold 1/2 --json witnesses.json --svg 'IheA@GUAo'
python3 run_alltrans_catalogue.py --orders 4-15 --solver both --out-json census.json
python3 run_alltrans_catalogue.py --orders 16-20 --threshold 1/3 --witness-dir thirds --out-json thirds.json -j 8 --timeout 600
python3 run_alltrans_catalogue.py --orders 16-20 --cover-shortcut --out-json fast-half.json
```

The solver takes either graph6 text or a single-graph `.g6` file; `--format new` retains the coordinate-aware text format. `--threshold a/b` means at least `ceil(a*n/b)` vertices; `--half` is the old shorthand. Omitting the threshold searches all nonempty maximal selections. JSON mode skips disconnected hosts by default, with `--include-disconnected` to override; the census normally skips disconnected hosts and disconnected complements and deduplicates complements. For explicit catalogue files or `--filter-g6`, complement deduplication is disabled, so explicitly selected dense graphs are retained. Use `--include-disconnected` to include disconnected orientations too.

`eppa-witnesses-v1` records the labelled host graph6, rational threshold, search status and method, automorphism backend, and selected vertices (zero based, ascending) with their induced graph6. `complete` means maximal EPPA selections above the threshold were enumerated up to ambient automorphism; `skipped_disconnected` is not a negative EPPA result. JSON is the exchange format; SVG is optional, PDF is only a legacy input/export format. The classifier validates the labelled induced graph and treats below-half selections as outside the theorem, not classification failures.

`--cover-shortcut` uses the existing Case 3(b) classifier's shared exact recognizer to find a uniform generalized clique cover and its isomorphism, and constructs an EPPA half using simultaneous permutations of corresponding cliques. It returns `cover_certificate`, not `complete`: this certifies existence only and is prohibited with `--solver both` or thresholds other than 1/2. Homogeneous equal-clique unions and their complements have a separate exact shortcut. For independent exhaustive verification omit `--cover-shortcut`. Timeouts and errors remain explicit in the census report.

`--solver both` compares marked-host isomorphism classes (actual embedding orbits), not just abstract induced subgraph isomorphism. `--backend bliss` retains the historical Python/igraph comparison; `--backend enumeration` is intended for small graphs. Use a new witness directory for each run.

Run `make NAUTY=1 test-json` for focused data-first tests; see the historical instructions below for the full paper-figure regression.

## Legacy figure workflow and reference commands

### Dependencies

- **C++**: any C++17 compiler (`g++` or `clang++`), `make` (no external C++ libraries required)
- **Python**: Python 3.10+, `networkx`, `python-igraph`
- **Optional (for PDF extraction / report rendering / SVG-to-PDF export)**: `poppler-utils` (`pdftocairo`, `pdftotext`), `reportlab`, `svglib`, `inkscape`, and `nauty` (`geng`, `pickg`)

### Build & Test

```bash
cd eppa-tester
make
make test
```

### Solve a Single Graph

```bash
# Coordinate-aware .txt layout
./solve_graph.sh --solver both schlafli.txt

# Direct graph6 input via C++ binary
./eppa --format g6 --half --best 1 --base pet IheA@GUAo

# Classify solver output against Theorem 1.2
python3 classify_eppa_witness.py schlafli_orig_subgraph_*_v001.txt
```

### Reproduce Manuscript Figures

```bash
./cp-all.sh --svg-only   # writes SVGs to ./Pictures/
./cp-all.sh              # also exports PDFs via inkscape
```

### Run Vertex-Transitive Catalogue Verification

```bash
# Bundled catalogue subset (orders 4..15)
python3 run_alltrans_catalogue.py --orders 4-15

# Order-27 Schlaefli verification (complement orientation in alltrans27.g6)
python3 run_alltrans_catalogue.py --orders 27 --filter-g6 'Z{eCKA@_C?iiTISqIUAYPRKPJQATW@iP[spUKse`dWwDi[PJJXCIriGDUyG?'
```

See the wiki pages [Computational Tools](../docs/wiki/Computational-Tools.md) and [Transitive Graph Catalogue](../docs/wiki/Transitive-Graph-Catalogue.md) for full documentation.

## Complement-complete EPPA witness census

See [CATALOGUE.md](CATALOGUE.md) for the new native canonical-label pipeline, orders 1–25, and resumable exact search results in graph6/JSONL.

## Native performance build and catalogue regression

`make NAUTY=1 NATIVE=1` adds `-march=native` for the local machine.
The default remains portable C++17; switching the native option invalidates
the build configuration stamp. Do not distribute CPU-specific executables.

The saved-catalogue regression uses an immutable baseline data commit,
recomputes one host per complement pair and checks a bijection between
the old and new maximal selection orbits in **both** original labellings.
A matching graph6 type or a matching count alone is not sufficient. The
same component reduction is used for disconnected vertex-transitive hosts.
The six baseline timeouts are explicitly excluded, not counted as passes.
This is a regression check, not a new independent mathematical proof.

```sh
make NAUTY=1 NATIVE=1 eppa graph-index
python3 regression_catalogue.py /path/to/pinned/catalogue --output regression --jobs 4
```
For order 24, put the verified original alltrans24.g6 in data/alltrans/.
The GitHub Actions workflow fetches it from the pinned data snapshot.

### GCC profile-guided optimization (experimental)

`make NATIVE=1 pgo` builds a separate `eppa-pgo` executable with
`-fprofile-generate` and `-fprofile-use`, using a freshly instrumented solver
and a deterministic mixture of graph families. Both stages use the same
absolute output path; missing/mismatched GCC profiles are treated as errors.
`-fprofile-partial-training` preserves normal optimization of cold paths
(including drawing and parsing). The script requires GCC and native nauty.
The generated binary is specific to the compiler and machine; do not
distribute it as a portable release binary.

```sh
make NATIVE=1 pgo-benchmark
# Or customize the corpus / repetition counts:
python3 train_pgo.py --native --training-file train.g6 --benchmark
```

Training includes rook, Johnson, triangular, prism, cube, generalized clique
cover, circulant, homogeneous and nontransitive hosts. Benchmark cases are
not used for training (even up to complementation/isomorphism). Every
successful benchmark compares marked-host witness orbits; elapsed time,
CPU time, full graph6 inputs, compiler flags and repetitions are recorded
in `pgo-report.json`. Compare with the same CPU-native unprofiled binary.
The slower cases are reported too. The PGO binary is opt-in, not the
default solver: performance improvements are workload-dependent.

The CI job trains and tests on one runner (CPU-native binaries must not
be copied to runners with different architectures), then recomputes the
19,453 completed baseline entries. Six previously incomplete baseline
hosts are not counted as passes.

### Exact family shortcuts

JSON-only searches recognize crown graphs and uniform independent blow-ups of C5 (also complements), and return every inclusion-maximal witness orbit. See [the proof](benchmarks/exact-family-shortcuts.md). Use `--no-family-shortcuts` to force the generic solver. These rules require no automorphism-group enumeration and do not rely on the paper's half-size classification.

### Generic automorphism extension search

For hosts of order at most 64, the extension checker uses bitset domain propagation and minimum-domain-first branching. Larger hosts retain the legacy exact recursion. Compile with `-DEPPA_LEGACY_EXTENSION` to compare the old decision algorithm. See [the profiling report](benchmarks/domain-propagation-profile.md).

### Target symmetry pruning

For the BFS checker, a transposition of two selected vertices is used to prune target choices only after an exact check that it extends to an automorphism of the host fixing every other selected vertex. See [proof and benchmark](benchmarks/target-symmetry-pruning.md). Compile with `-DEPPA_NO_TARGET_SYMMETRY` for a domain-only benchmark. Catalogue regression can disable all crown/pentagon family shortcuts with `--no-family-shortcuts`.

### Diagnostic builds and fail-closed behavior

`make NAUTY=1 SANITIZE=1 SANITY=1 test-json` enables fatal ASan/UBSan diagnostics and expensive independent invariants. Both are disabled by default. See [adversarial audit](benchmarks/adversarial-safety-audit.md). Graph inputs and group hints are validated in all builds; JSON output is atomically published, and exit status must be checked.

### Native minimal EPPA obstacles

`./eppa --format g6 --include-disconnected --obstacles --json result.json host.g6` saves all minimal obstacle orbits, failing partial automorphisms, strictness and a positive copy for sensitive types. It supports the ordinary solver bound of 128 vertices; graph-index now also supports extended graph6. See [algorithm and proof](benchmarks/native-obstacles.md). The threshold filters the positive witness list only. Nonhomogeneous structural shortcuts are bypassed when saving failing maps. The transversal solver does not yet expose this option.

### Restartable batches of larger graphs

```sh
make NAUTY=1 NATIVE=1 eppa graph-index
python3 search_obstacles.py larger-hosts.g6 --output obstacle-results --jobs 4 --timeout 600 --resume
```

The driver accepts arbitrary graph6 lists, independently of alltrans. Each completed labelled host is saved atomically, and failures/timeouts are explicit in runs.jsonl. Resume reuses only matching complete host/threshold records. Native and standalone solvers support order 128; graph-index supports extended graph6 as well. Worst-case search is still exponential. The existing order-25 dual obstruction index remains an independent cross-check, not a prerequisite for larger searches.

For a supplied alltrans directory, use `python3 search_obstacles.py --orders 27 --output order27 --resume --timeout 600`. Arbitrary-order input is explicit: the driver records source SHA-256 hashes and the solver binary hash, rather than claiming completeness for a census that has not been provided. Checkpoint filenames include solver and threshold identities. The website index builder accepts `--native --checkpoint-dir DIR` and writes checksummed per-order shards; `--verify-only` checks coverage before publication.
