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
