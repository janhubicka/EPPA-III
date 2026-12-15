# Computational tools, figure generation, and witness recognition

The `eppa-tester/` directory provides the standalone C++17 and Python computational suite developed alongside *[Graphs with small EPPA witnesses](https://arxiv.org/abs/2612.19397)* ([arXiv:2612.19397](https://arxiv.org/abs/2612.19397)). It complements the Lean formalization in `EPPAIII/` by:

1. Computing all inclusion-maximal EPPA induced subgraphs (and minimal EPPA obstructions) of concrete graphs up to 128 vertices;
2. Reproducing the symmetric SVG/PDF diagrams included in the manuscript;
3. Automatically recognizing whether any witness pair `(H, G)` matches Theorem 1.2; and
4. Screening and auditing the Lemma 7.1 small rank-3 parameter table.

> **Trust boundary:** C++ and Python outputs provide computational discovery, visual figure generation, and regression cross-checks; they do **not** bypass or replace Lean proof obligations (`lake build` and `CheckAxioms.lean`).

---

## 1. C++ EPPA solvers (`eppa` and `eppa_transversal`)

Build both ISO C++17 binaries (no external C++ libraries required) with:

```bash
cd eppa-tester
make
```

Both executables share [`eppa_common.h`](../../eppa-tester/eppa_common.h) and expose identical CLI flags:

```text
./eppa [options] <graph_file_or_g6> [<generators_file>]
./eppa_transversal [options] <graph_file_or_g6> [<generators_file>]
```

| Flag | Description |
|---|---|
| `--format gap\|new\|g6` | Input format: GAP edge-pair list (`gap`, default), coordinate-aware text (`new`), or graph6 file/string (`g6`) |
| `--base <name>` | Prefix for output files `<base>_subgraph_NNN_vMMM.{svg,txt}` and `<base>_failure_NNN_vMMM.{svg,txt}` |
| `--half` | Restrict output (and CEGAR search lower bound) to subgraphs of order at least `ceil(n/2)` |
| `--best <n>` | Rank all `Aut(G)`-embeddings of each maximal class by layout penalty score and emit the top `n` variants |
| `--width <w>` | Rescale input 2D coordinates horizontally to span width `w` before scoring and rendering |
| `-n, --no-blocks` | Suppress block-system overlays in generated SVGs |

### Solver algorithms

- **`eppa.cpp` (Inductive BFS + orbit pruning):** Seeds singletons (just `{0}` when vertex-transitive; one representative per vertex orbit otherwise) and explores induced subgraphs in increasing order of size. By induction, when testing `H = S ∪ {v}`, partial automorphisms avoiding `v` already extend on `S`; every partial automorphism with `v` in its range has an inverse with `v` in its domain. Thus enumerating maximal extensions inside `H` with `v` mapped first and verifying extension in `Aut(G)` is both sound and complete. Monotonicity (`failed_by_vertex` containment pruning) skips supersets of known failures, and `raw_failures` are filtered for minimal obstructions and tested for strictness (whether *every* isomorphic embedding in `G` fails EPPA).
- **`eppa_transversal.cpp` (CEGAR minimal-obstruction transversals):** Seeds small obstructions up to size 6, enumerates all inclusion-maximal independent sets of the current obstruction hypergraph of size $\ge \lceil n/2 \rceil$, and runs a restricted BFS inside each candidate set `M` to detect the smallest non-EPPA obstruction. Whenever a counterexample is found, its full `Aut(G)`-orbit is added to the hypergraph and the loop repeats until all candidate transversals verify.

### Coordinate-aware input format (`--format new`)

Each vertex `0..n-1` occupies one line:

```text
x y [goodness] [v1 v2 v3 ...]
```

- `x y` are 2D floating-point drawing coordinates.
- `goodness` (optional, default `1.0`) divides the variant layout score (`> 1.0` prefers placing the vertex inside the highlighted subgraph).
- `[v1 v2 ...]` is a space-separated list of 0-indexed neighbor vertices.

---

## 2. Single-graph pipeline (`solve_graph.sh`)

`solve_graph.sh` automates: (1) extracting coordinates/edges from a PDF if needed (`parse_pdf_graph.py`), (2) computing Bliss automorphism generators (`get_gens.py`, `python-igraph`), (3) running `eppa`, `eppa_transversal`, or cross-checking both (`--solver both`), and (4) assembling multi-page inspection PDFs (`generate_pdf.py`).

```bash
# Run both C++ solvers on the Schlaefli layout and verify exact isomorphism agreement
./solve_graph.sh --solver both schlafli.txt

# Process a vector PDF diagram (page 1), rescaled to width 170
./solve_graph.sh data/base_figures/clebsch.pdf 1 --width 170

# Run multiple .txt layouts in parallel without assembling report PDFs
./solve_graph.sh -j 8 --no-pdf c5-1.txt c5-2.txt c5-3.txt
```

---

## 3. Reproducing the manuscript figures

All figure SVGs and PDFs used in the paper can be regenerated from the bundled layout files (`wagner.txt`, `c5-*.txt`, `r3_*.txt`, `petersen.txt`, `g8-002.txt`, `g10-004*.txt`, `johnson-petersen.txt`, `schlafli.txt`, `taylor-double.txt`), `generate_uhgraphs.py`, and base PDFs (`data/base_figures/`):

```bash
cd eppa-tester
./cp-all.sh --svg-only   # writes all SVGs into ./Pictures/ (or $PICTURES_DIR)
./cp-all.sh              # additionally exports PDFs with inkscape when SVGs change
```

To copy exported figures into another directory (for example, a manuscript checkout's `Pictures/` directory), set `PICTURES_DIR`:

```bash
PICTURES_DIR=/path/to/paper/Pictures ./cp-all.sh
```

Individual figure scripts (`cp-schlafli.sh`, `cp-clebsch.sh`, `cp-johnson.sh`, `cp-icosahedron.sh`, `cp-petersen.sh`, `cp-r3.sh`, `cp-c5.sh`, `cp-g10.sh`, `cp-g8.sh`, `cp-wagner.sh`, `cp-taylor-double.sh`, `cp-uhgraphs.sh`) can also be run directly. Helper scripts in `generators/` rebuild the `.txt` layouts (e.g., `generators/generate_schlafli.py`, `generators/generate_all_r3_layouts.py`, `generators/generate_petersen_layout.py`) and Schläfli geometric analyses (`generators/geometric_eppa_generator.py`, `generators/universal_generator.py`, `generators/svg_diff_canonical.py`).

---

## 4. Witness recognition (`classify_eppa_witness.py`)

`classify_eppa_witness.py` checks hosts `H` and pairs `(H, G)` against all cases of Theorem 1.2 (up to simultaneous complementation) using exact graph isomorphism and `classification_templates.json`:

```bash
# Check an explicit (H, G) graph6 pair
python3 classify_eppa_witness.py --pair 'IheA@GUAo' 'Dhc'

# Verify all solver certificate files emitted for Schlaefli
python3 classify_eppa_witness.py schlafli_orig_subgraph_*_v001.txt

# Classify outer host structure only
python3 classify_eppa_witness.py --outer 'OHO\KrCsDO@QOoGXADoGu'
```

Use `--literal-maximal-cliques` to test the stricter pre-revision Definition 1.5 wording (rejecting connection matrix entries `1`).

---

## 5. Rank-3 subconstituent screening (`generate_rank3_screening_table.py`)

Rebuilds the Lemma 7.1 parameter-compatibility table and performs exact subconstituent isomorphism checks against `data/rank3/small_rank3_graphs.csv`:

```bash
python3 generate_rank3_screening_table.py --output verification-csv
python3 generate_rank3_screening_table.py --output latex-screening
```

---

## 6. Running unit and regression tests

```bash
cd eppa-tester
make test
```

This runs:
- `tests/test_classify_eppa_witness.py` — Theorem 1.2 classifier unit tests across Cases 1, 2, 3(a–c), and 4(a–k);
- `tests/test_rank3_pipeline.py` and `tests/test_rank3_screening.py` — rank-3 table consistency and Lemma 7.1 audits;
- `tests/run_regression_tests.py` — adversarial C++ unit tests (`test_eppa_common.cpp`, including $T(8)$ vs. the three 28-vertex Chang graphs, multi-block-system relabellings of $C_6 \mathbin{\square} K_2$, non-transitive graphs, and $N=64$ graph6 round-trips), cross-solver agreement (`eppa` vs. `eppa_transversal`), full paper figure regeneration (`cp-all.sh --svg-only`) including all 14 maximal EPPA subgraphs and 2 strict minimal forbidden subgraphs of the Schläfli graph, and an end-to-end `alltrans` catalogue regression over orders $4\text{--}15$ plus order-27 Schläfli.

