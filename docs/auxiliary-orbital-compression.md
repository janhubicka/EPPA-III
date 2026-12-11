# Compressing the complete auxiliary EPPA archive

## Minimal obstacles also use few pair orbitals

Let H be a finite graph and let the full automorphism group of H act on its
unordered vertex pairs. Call the orbits *pair orbitals*. For S a set of vertices
write c(S) for the number of pair orbitals represented in S.

If H witnesses EPPA for the induced copy on S, then c(S) <= 2: every two
edges of S can be mapped to one another by a partial automorphism of the
induced graph on S, and likewise for nonedges. If exactly two pair orbitals
occur, their adjacency colours must be different.

**Lemma.** If T is an inclusion-minimal failing EPPA selection, then
c(T) <= 3. Moreover, c(T) <= 2 whenever |T| >= 5.

**Proof.** Put t=|T| and k=c(T). Every one-vertex deletion of T is positive,
so it uses at most two pair orbitals. Thus each deletion eliminates at least
k-2 orbital classes. A nonempty class of unordered pairs can be eliminated
by deleting at most two different vertices; it is eliminated at two vertices
only if it consists of a single pair. Counting incidences between deleted
vertices and eliminated classes gives

    t(k-2) <= 2k.

For t<=3 the desired k<=3 follows directly from the number of pairs.
For t=4 the inequality gives k<=4. Equality k=4 would require every
class to consist of a single pair, contradicting the six pairs of a
four-element set. For t>=5 the inequality gives k<=3. If k=3, every
vertex must eliminate a class. For t>=7 this is impossible, and for
t=6 it would require three singleton classes. For t=5 at least two
classes must consist of a single pair. The remaining class then contains
eight pairs and cannot all be incident with one vertex of T. Hence it
cannot be eliminated by any vertex deletion, so the three classes can
cover at most four deleted vertices, a contradiction. QED.

The argument only uses heredity and the pair-orbital necessary condition
for positive sets. It does not assume that condition is sufficient.

## A unified type-pattern representation

For an exact full action and a verified maximal-selection profile W, compute
the downset of positive selection orbits P and its minimal negative orbits B.
These sets depend only on the action and W, not on the adjacency colouring
among hosts with that same profile.

For each S in P or B, store:
- its representative vertex mask (shared across all hosts of the profile);
- the pair-orbital indices actually used by S;
- a small table of exact canonical induced graph types indexed by the
  adjacency colours of those pair orbitals.

The lemma bounds the table size by eight for *all minimal obstacles*.
In fact obstacles of size at least five need at most four entries; positive
sets need at most two compatible nontrivial two-orbital patterns.

Given a host recipe, evaluate these tables using its orbital adjacency mask.
An obstacle is strict exactly when its canonical type is absent from the
types of P (at the corresponding size). If it is embedding-sensitive, a
representative of the matching positive orbit provides the positive copy.
Taking complements flips the queried colour bits and preserves the underlying
positive and obstacle masks. This avoids storing millions of repeated
graph6 strings or recomputing canonical labels per host.

The tables may contain colour combinations that are not realized by any
host of a profile; that is harmless. They are only consulted on verified
recipes for that profile. Counts and strictness must be audited for each
actual recipe, or by an exact equivalent aggregation of colour predicates.
Unverified profiles must remain unknown, not be advertised as complete.

## Coherence via a shared downset

For a known ordinary EPPA set S, all transports between its isomorphic
induced substructures extend to the ambient group. Coherent extension
exists iff for every nonempty subset D of S the restriction homomorphism
from the setwise stabilizer of D to its induced permutation group on D
splits. This is the same criterion used by the existing browser checker.

For each positive ambient set orbit, compute that restriction-splitting
predicate once. Then propagate the result on the orbit-deletion DAG:
a positive selection orbit is coherent iff its own restriction splits
and every smaller orbit reachable by deletion is coherent. A proved
nonsplitting restriction propagates upward; an unresolved restriction
must not be turned into a negative or positive result without an
independent certificate. For any exact regular action, all positive
sets have at most two vertices and their nontrivial pair swap is
realized by an involution, so all are coherent.

This also records genuinely noncoherent sub-selections rather than
assuming that a noncoherent maximal witness has only noncoherent subsets.
Large actions require an exact stabilizer/restriction algorithm or a
verified structural certificate, not uncontrolled full-group enumeration.

## Implementation and verification status (2026-12-11)

The complete reverse dictionaries and the missing theorem annotations
were built successfully in Actions run 48738296842 (44 orders,
14,147,781 hosts). The first full browser-overlay publication attempt
48743446539 stopped at a versioned import staging assertion; the
corrected retry 48747602285 is separate from this mathematical note.
The additional host-signature compression was verified during staging,
but public deployment remains conditional on browser checks.

The obstacle/coherence pilot independently compared 74 order-32 and
32 order-42 profiles against the original native dual implementation.
The full profile table, orbit-level coherence propagation and the
new minimal-obstacle colour-pattern compression described above still
need implementation and independent full verification.
