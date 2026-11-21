# Re-running EPPA verification on the transitive graph catalogue

This guide explains how the computational suite in `eppa-tester/` tests vertex-transitive graphs from the Holt–Royle census (`alltrans`) and `nauty`, filters redundant cases using symmetry and complement invariance, runs the C++ EPPA solvers, and verifies every surviving pair `(H, G)` against Theorem 1.2 using [`classify_eppa_witness.py`](../../eppa-tester/classify_eppa_witness.py).

---

## 1. Data sources

### Bundled subset (`eppa-tester/data/alltrans/`)

For immediate, reproducible testing without external downloads, the repository bundles:

- `alltrans4.g6` through `alltrans9.g6` (all vertex-transitive graphs of orders $4 \le n \le 9$, generated via `nauty`'s `geng -q n | pickg -t`);
- `alltrans10.g6` through `alltrans23.g6`, `alltrans25.g6`, and `alltrans27.g6` (5,382 graphs total across orders $4\text{--}23, 25, 27$, including the 27-vertex Schläfli graph);
- `census_metadata.json` summarizing graph counts and valencies up to order 30.

### Full Holt–Royle census archives (`alltransN.tar`)

For larger orders ($24, 26, 28, \dots, 47$) from the Holt–Royle census of vertex-transitive graphs, place the downloaded `alltransN.tar` archives into `eppa-tester/alltrans-database/` and unpack them with `extract_alltrans.py`:

```bash
cd eppa-tester
python3 extract_alltrans.py            # unpacks all archives into alltransN/
python3 extract_alltrans.py 24 26 28   # unpacks only specific orders
```

Each extracted `alltransN/` directory contains degree-split `alltransN_k=XX.gz` files (graph6 format), which `generate_alltrans.py` and `run_alltrans_catalogue.py` detect automatically (taking precedence over `data/alltrans/alltransN.g6` when present).

---

## 2. Automated batch verification (`run_alltrans_catalogue.py`)

Build the C++ solver first (or let `run_alltrans_catalogue.py` invoke `make`):

```bash
cd eppa-tester
make
```

Run the catalogue pipeline over a range of vertex counts:

```bash
# Verify orders 4..18 using all CPU cores
python3 run_alltrans_catalogue.py --orders 4-18 --out-json results_4_18.json --out-tsv results_4_18.tsv

# Verify specific orders with both solvers (eppa and eppa_transversal)
python3 run_alltrans_catalogue.py --orders 10 12 15 --solver both -j 8

# Include disconnected hosts and complement pairs explicitly (no filtering)
python3 run_alltrans_catalogue.py --orders 4-12 --include-disconnected --include-complements
```

### What `run_alltrans_catalogue.py` does per order `n`

1. **Catalogue loading:** Reads graph6 entries from `alltransN/` (if unpacked), `data/alltrans/alltransN.g6` (bundled), or `geng -q n | pickg -t` (`n <= 9`).
2. **Default symmetry reductions** (can be disabled via `--include-disconnected` / `--include-complements`):
   - Separates graphs where `H` or $\overline{H}$ is disconnected;
   - Drops the denser half when $|E(H)| > \frac{1}{2}\binom{n}{2}$ and deduplicates self-complementary-edge-count pairs by exact isomorphism (`nx.is_isomorphic`), since Theorem 1.2 is invariant under simultaneous complementation of `(H, G)`.
3. **Generator computation & EPPA solving:** Computes Bliss automorphism generators via `python-igraph` and invokes `./eppa --format new --half --best 1` (and `./eppa_transversal` when `--solver both`) in an isolated temporary directory.
4. **Theorem 1.2 recognition:** Parses each emitted `*_subgraph_*_v001.txt` certificate and asserts that `classify_eppa_witness.classify_pair(H, G)` returns at least one matching case of Theorem 1.2. Any unclassified `(H, G)` pair causes a non-zero exit code and is logged to `stderr`.

### Testing larger orders or individual graph families

Runtime grows rapidly with vertex count `n` on dense/highly symmetric graphs (e.g., orders $\ge 24$ have tens of thousands of vertex-transitive graphs). You can run specific slices, filter by graph6, or test an arbitrary `.g6` file:

```bash
# Test only the Schlaefli complement graph in alltrans27.g6 (135 edges; sparser half)
python3 run_alltrans_catalogue.py --orders 27 \
  --filter-g6 'Z{eCKA@_C?iiTISqIUAYPRKPJQATW@iP[spUKse`dWwDi[PJJXCIriGDUyG?'

# Test an external .g6 file at order 24
python3 run_alltrans_catalogue.py --orders 24 --g6-file /path/to/custom24.g6 -j 16
```

---

## 3. Exporting coordinate `.txt` files and inspecting PDFs (`generate_alltrans.py`)

To export individual `gN-XXX.txt` (connected and co-connected) and `dN-XXX.txt` (disconnected or co-disconnected) files in EPPA coordinate format for visual inspection:

```bash
cd eppa-tester
python3 generate_alltrans.py 12 --out-dir ./alltrans12_txt
./solve_graph.sh ./alltrans12_txt/g12-000.txt
```

This produces `g12-000_orig_subgraph_*.svg`, `.txt` metadata certificates, and a multi-page PDF summary (`g12-000_orig_*_subgraphs.pdf`) showing every maximal EPPA subgraph of order $\ge 6$ and minimal obstructions.
