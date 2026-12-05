# Orbital compression and shared EPPA witnesses

The complete source census up to order 47 contains 100,720,391 graphs.
With an 800 MB publication gate, the budget for a fully regenerated
archive is under 8 bytes per graph before accounting for the rest
of the website. Existing archives are around 120–145 bytes/graph.
A byte-exact historical archive and a mathematical (up to relabelling)
archive are different requirements.

## Structural coding

Fix a transitive permutation action P. Every P-invariant graph is
a union of unordered pair orbitals; each orbital meets vertex 0,
so there are at most n−1 of them. One mask of at most n−1 bits
specifies the labelled graph in the shared action coordinates.
Complement toggles the mask. Degree, connectivity and primitivity
can be computed from the action and selected orbitals.

If P=Aut(H), an EPPA selection cannot use two different edge
orbitals, or two different nonedge orbitals: the corresponding
two-point map would not extend. Thus it meets at most two orbitals.
For a set S meeting at most two orbitals, let its intrinsic property
be that all partial maps preserving the restricted orbital colours
extend to P. For any orbital mask H for which P is the full
automorphism group, S is EPPA exactly when it has this intrinsic
property and the two used orbitals, if any, receive opposite
adjacency colours. With one or zero used orbitals there is no
colouring restriction.

Proof: necessity is the two-point observation and the inclusion of
orbital-preserving partial maps among graph partial automorphisms.
Conversely when the used orbitals are distinguished by adjacency
(or only one is used), graph partial isomorphisms are precisely
the orbital-preserving partial maps. Apply the intrinsic property.
This also works as a sufficient construction for any chosen subgroup,
but the necessity and exact table reuse require the full group.

For a family of computed graphs with the same full action P, collect
the union of their maximal selection orbits in shared coordinates.
For each graph, discard candidates with incompatible orbital colours,
then discard those properly contained (up to P) in any remaining
candidate. The result is exactly that graph's full maximal orbit list:
each retained candidate is EPPA, and every original maximal orbit
is present in the union. Two-orbital maximal candidates need not be
compared across distinct pairs of orbitals, since an extension cannot
introduce a third orbital. Monochromatic candidates may require
containment tests against several two-orbital types. This is an exact
compression of the computed family, not a proof of completeness for
uncomputed colourings.

For a regular full action, no three-vertex selection can be EPPA:
every three-vertex graph has a partial automorphism swapping two
vertices and fixing the third, whereas a regular action has trivial
point stabilizers. A pair is EPPA iff it can be swapped by an
involution. In group coordinates this yields one orbit per nonidentity
involution, or the singleton orbit if there is none. No per-graph
witness description is needed. More generally, if mu<=2 for any
transitive graph, its full maximal list is computable from its full
automorphism group and the swappable pair orbitals; only a certificate
of the upper bound is needed. Neither statement assumes the
existence of a regular subgroup implies a regular full action.

## Measured pilot

Use deterministic hash-selected complete detail chunks from the pinned
archives for orders 32,36,38,39. For the byte-exact variant replace
the graph6 matrix by the first neighbourhood row and transitive
transport, intern original generator lists, selection masks and
labelling permutations, and reconstruct every original pair payload.
For the semantic variant use a cheap BFS normalization of group
generators, exact finite group closure up to 384 elements, and the
orbital mask. Group dictionary merging is by an identical full
closed action (or identical generator list for larger groups),
never merely by order or group invariants. This normalization
is not optimal conjugacy recognition and is deliberately conservative.

For small groups collect shared maximal templates and verify
reconstruction of every original maximal-orbit list under the
checked relabelling. For large groups fall back to a dictionary of
exact relabelled selection lists. Report recipes, optional source
ordinals, existing five-byte browse index and source-dependent
witness-only sizes separately, using gzip and Brotli. The source
ordinal points to the pinned original checkpoint pair order. It
does not by itself replace the old source graph6 lookup or restore
arbitrary original label choices.

The semantic pilot verifies the witness-table identity on the sample;
its binary size estimate is not yet a production reader or a
complete archive. No data are deleted, no hosting changes, no
uncomputed huge even order is started. Any future replacement needs
a complete independently decoded audit and a stable identifier/legacy
link strategy. In particular do not present graph-level size
compression as retaining original JSONL bytes if labels were normalized.
