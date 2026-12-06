# The EPPA-number sequence and an eight-vertex lower bound

**Update (6 December 2026):** The seventh positive-index term is now bounded by 128 <= eppa(7) <= 224; see [the new lower-bound proof](eppa-seven-lower128.md). It is still not an exact data term.

The extremal EPPA-number sequence (including the empty graph) currently begins

    0, 1, 2, 4, 9, 27, 64, ...

The previously recorded results give 128 <= eppa(7) <= 224, with
eppa(F~r??)=119. The new calculation gives eppa(8) >= 202, conditional
on the preceding exact small-order results.

## Exact certificate for the eight-vertex lower bound

Let G have graph6 code G~r?F{. This is F~r?? with a universal vertex
7 adjoined. Let H be an EPPA witness. For t subset of [8], let x_t
be the number of vertices of H whose adjacency profile to G is t.
Write l_t for the number of selected vertices with profile t.
Then x_t >= l_t.

As before, I(U) = sum_{t containing U} x_t is invariant under
isomorphisms of induced selected subgraphs. The cell C(U,p)
counts the host vertices with neighbours p in U. It contains a
witness for the induced selected graph in that cell outside U,
plus any selected anchor vertices in the cell itself. Thus

    C(128,128) >= 119
    C(192,128) >= 57
    C(193,129) >= 27.

The first cell contains the seven-vertex graph F~r??; the second
contains the six-vertex graph complementary to E}??, with the
additional anchor vertex 6; the third contains the five-vertex
graph D{_. Masks encode subsets of the eight selected vertices.

The exact verifier ../scripts/verify-eight-lower202.py checks these
three induced graph types, the anchor contributions, and 154
unmarked common-neighbour equalities. Multiply the three cell bounds
by 110, 460, and 40, respectively. Adding the specified equality
combination leaves the coefficient of each x_t at most 204.
The nonnegative residual coefficients applied to l_t contribute
exactly 690. Hence

    204 |H| >= 110*119 + 460*57 + 40*27 + 690 = 41080.

Therefore |H| >= ceil(41080/204) = 202. The certificate is verified
by exact integer arithmetic, with no numerical optimization
dependency. The new inequality is a lower bound, not an exact
eighth term.

## Seven-vertex search

An exploratory search over explicit permutation generators in the
pinned GAP PrimGrp gps1.g and gps2.g files (upstream revision
4ce779157c2a89b2ef513caf1efb2afb905baf2b) covered 120 entries of
degrees 65--223, of which 108 yielded at least two symmetric
orbitals. Across three target graph types F~a??, FJY??, F~z_?,
698 ordered orbital-pair tests were made, with a cap of 20,000
accepted search nodes per test. Nineteen tests hit the cap.
The search required pair orbital consistency and equality of
common-neighbour counts of isomorphic selected subsets.
Twelve initial profile hits, in degrees 112, 156 and 165, all
concerned F~z_?. Exact coloured graph isomorphism rejected the
first tested placement in each of these three host orders:
the proposed witnesses fail an explicit partial-isomorphism
extension test. No new upper bound is claimed. This is not a
complete enumeration of primitive or imprimitive witnesses.

## Candidate OEIS submission

Name: Maximum, over simple graphs G on n vertices, of the minimum
number of vertices in a finite simple graph H containing G as an
induced subgraph such that every isomorphism between induced
subgraphs of G extends to an automorphism of H.

Data (offset 0,1): 0, 1, 2, 4, 9, 27, 64

Comments: The quantity is denoted eppa(n). Complementation
preserves the EPPA number of an individual graph. With the empty
graph allowed as a witness, a(0)=0. Known bounds from the current
research notes are 128 <= a(7) <= 224 and a(8) >= 202; neither
bound is an additional exact data term. The small-order
computer-assisted results should be audited before submission.

Reference: D. Bradley-Williams, P. J. Cameron, J. Hubicka,
and M. Konecny, EPPA numbers of graphs, Journal of Combinatorial
Theory, Series B 170 (2025), 203--224.
DOI: 10.1016/j.jctb.2024.09.003.

Keywords: nonn, more.

Searches of web-indexed OEIS content did not reveal an entry
with this definition. The direct OEIS sequence search was
inaccessible, so absence of a duplicate has not been certified.
No submission has been made.
