# dejavu 2.1 versus nauty (5 December 2026)

CI run: 47535223231. Source: all five independently audited semantic archives
(orders 32, 34, 36, 38, 39). dejavu is pinned at
89365be6a1c080f5795a4d8e7bfd5b8133cdaaef; nauty is Ubuntu's 2.8.8.
One runner, identical randomly relabelled input, three repeated calls (pseudo
seeds 0, 1, 2), error-bound parameter 40, same C++ process. Timings include
graph setup and generator collection but not validation or output.
The sample spans populations and rare action classes; it is not a population-
weighted estimate of the entire database. Each generated permutation is
checked against the original coloured graph; independent exact Schreier-Sims
via SymPy compares generated group orders on the faithful vertex action.
The main comparison is dense nauty automorphism-only, as used by the solver.

| Input | Cases | nauty median | dejavu median | dejavu strong median | Aggregate dejavu speedup | Exact hybrid speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary transitive graphs | 982 | 13.33 us | 30.75 us | 30.09 us | 0.537x | 0.534x |
| Coloured orbital-incidence graphs | 173 | 8.29 ms | 1.09 ms | 1.12 ms | 5.07x | 1.51x |

There were 2,946 ordinary and 519 incidence runs per method. All dejavu and
dejavuStrong runs generated exactly the full nauty group. The deterministic
termination flag was true on 2,925/2,946 ordinary and 276/519 incidence
runs, with no resource-limit termination. The hybrid modeled here uses
dejavu only if it terminated deterministically, otherwise calls nauty.
This is a timing model of group-only calls, not an implemented canonicalizer.
Dejavu's default generator checking (and its stronger certification mode)
does not by itself prove group completeness after probabilistic termination.

Conclusions:
- Keep nauty for the ordinary small-graph EPPA census: it is 1.86x faster
  by aggregate median runtime in this sample. No production change.
- The substantial incidence-group speedup is real, but does not supply
  canonical labels for orbital partitions. The archive's current exact
  canonicalization still needs nauty. Investigate sparse nauty or Traces,
  and use dejavu only for exact group-only subroutines or a certified
  hybrid. Never use a probabilistically incomplete group for EPPA.
- Results are a bounded pilot, not a proof of dejavu's global correctness
  or an end-to-end benchmark of catalogue computation.
