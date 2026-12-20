# Order 49 source preflight (20 December 2026)

This is a full *source enumeration*, not EPPA solver results or a published catalogue.
No GitHub runner was used. Order 46 remains independent and running.
No large data belongs in Git.

## Completeness argument

Order 49 = 7² is a Cayley number: each vertex-transitive graph of this
order is a Cayley graph on C49 or C7 × C7. See Marušič, *Vertex transitive
graphs and digraphs of order p^k* (1985), and D. W. Morris,
https://deductivepress.ca/dmorris/talks/vert-trans-primepower.pdf.

The 24-bit connection-set masks represent the 24 unordered nonidentity
inverse pairs. For C49 enumerate all multiplier orbits. In the exceptional
case S=8S, the unit and nonunit layers can be normalized independently
(the prime-square circulant isomorphism theorem of Klin–Liskovets–Pöschel,
https://www.mat.univie.ac.at/~slc/wpapers/s36klp.html).
The 798,960 ordinary multiplier orbits include 24 exceptional orbits,
which normalize to 16. Result: 798,952 cyclic classes, independently
matching https://oeis.org/A049287.

For C7 × C7 enumerate all GL(2,7) orbits of inverse-pair subsets.
There are 17,794. A graph also circulant exactly when it is a
lexicographic product of two order-seven circulants (Joseph/Morris,
Klin–Muzychuk; see Morris's notes, appendices A and B). On the vector
side, this is equivalent to being a union of whole cosets outside a
one-dimensional subgroup. There are exactly 16 common classes from
each enumeration. Remove only those from the vector list. Completeness
does not require assuming that every distinct linear orbit is a graph
isomorphism class: we independently check that all retained canonical
graph6 labels are distinct across both families.

Each graph has its complement in the enumeration; 90 classes are
self-complementary. Use one work unit per unordered complementary
isomorphism pair, including one work unit for each self-complementary
class. 408,320 two-graph pairs + 90 singleton units = 816,730 graphs.
The self-complement cases require a separate exact transport and
record-count regression before adapting the even-order solver workflow.

## Reproduce

Build the frozen graph-index from EPPA-III commit
1d2b46c74aae8343dac3fc66bebd38a9e78d2cba (or the verified bundled tool).
Run:

    g++ -O3 -std=c++17 generate49.cpp -o generate49
    ./generate49 --emit > pairs.txt 2> report.txt
    python3 verify49.py --workdir . --graph-index ./graph-index --native-lib ./native-lib > canonical-audit.json

The checker runs the exact nauty canonicalizer on both original
Cayley labels, compares both directions of canonical complement
matching, checks every label and edge count, verifies global
uniqueness and all valency counts. Its 166,834,098-byte canonical pair
stream SHA256 is 17a8d98701e27e6da9e809286057b281915cdfafee6604996a8b5e3f2fcf23ab.
The original masks remain recoverable from the generator. No solver
results, annotations or existing catalogue records are altered.

## Next steps

After order 46, independently regression-test odd-order and
self-complementary cases, build disjoint bounded workers without large
Git checkpoint branches, persist recoverable archives outside Git,
and publish only after exhaustive exact validation. No order 48 census
is implied. Current Pages capacity looks ample for 49, but actual
order-49 compressed result and working storage sizes are not yet measured.
