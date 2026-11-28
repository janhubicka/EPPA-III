# Reconstructing Theorem 9.1 (28 November 2026)

The local November 22 proof package was not recovered. This branch restores the
existing hereditary/minimal-obstruction and invariant-fibre sources from PRs
383 and 386 and adds the positive Taylor argument. New declarations are not
certified until exact-head CI passes.

Independent exhaustive C++ regression (not Lean; no external graph database):
the rook graph has 1152 automorphisms, 61 positive subset orbits, 4 maximal
positive orbits and one minimal obstruction (mask 3091, K2 + P3).
The Clebsch graph has 1920 automorphisms, 57 positive subset orbits, 6 maximal
positive orbits and one minimal obstruction (mask 5187, K2 + 3K1).
The Schläfli graph has 51840 automorphisms, 1069 positive subset orbits,
22 maximal positive orbits and two minimal obstruction orbits (masks
65567, 16779743, sizes 6 and 10). The six-point obstruction is K6 minus one
edge; the ten-point one has 26 edges. Its identification with the paper
figure still needs to be verified. No subset of any maximal positive
representative is abstractly isomorphic to either relevant bad representative.
The computed finite regression does not replace kernel-checked certificates.

Next: complete the arbitrary-selection triangular criterion, named Taylor
examples and finite Lean certificates. Do not mark Theorem 9.1 as released
on the basis of this intermediate branch.

## Reproduce the finite regression

From the repository root:

```sh
g++ -O3 -std=c++17 checks/section9_rebuild.cpp -o /tmp/eppa91
mkdir -p /tmp/eppa91-results
for graph in rook clebsch schlafli; do
  /tmp/eppa91 "$graph" > "/tmp/eppa91-results/eppa91_$graph.txt"
done
python3 checks/section9_obstruction_types.py /tmp/eppa91-results
```

Observed finite graph-type checks: rook 350 positive subsets, Clebsch 552,
Schläfli six-point 70906 and ten-point 39116; zero matches to the respective
bad representative in each test. The two Schläfli graph6 encodings in the
local labelling are `E~|w` and `I~}AHKFxw`. No half-order assumption is used.
The searches were completed locally, not in GitHub Actions.
