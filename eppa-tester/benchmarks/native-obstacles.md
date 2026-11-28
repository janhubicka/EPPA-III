# Native obstacle output

At the time a set F is rejected in the breadth-first search, it is an
extension by one vertex v of a verified set. Thus any failing proper
subset must contain v. Every smaller minimal bad subset orbit has already
been discovered and expanded under the full ambient automorphism group;
the per-vertex obstruction cache would have rejected F before the
partial-isomorphism test. Consequently each raw failure is minimal.
Every minimal failing selection has a good one-vertex deletion; the BFS
tests a copy of it by orbit-representative seeding, unless an equivalent
failure has already been recorded. Raw failures are complete and orbit-distinct.

A nonextendible partial isomorphism on F must have domain-image union F,
otherwise that union is a smaller failing selection. The JSON writer checks
the support and the induced partial bijection; with SANITY=1 it rechecks
nonextendibility. A type is strict iff no positive selection of that
abstract type exists. All positive ambient orbits are represented among
BFS candidates, so degree signatures followed by exact canonical labelling
(or exact isomorphism search) suffice. No enumeration of nonminimal bad
embeddings or a separate Boolean lattice is required.

The native method supports the ordinary solver's 128-vertex bound; the
previous <=25 dual index remains an independent audit. Runtime is still
exponential in the worst case. `--threshold` filters the positive list
only; obstacles are exhaustive. `--obstacles` bypasses nonhomogeneous
family shortcuts to obtain actual failing partial maps. Homogeneous
shortcuts return the certified empty list. JSON is atomically published.
