# Odd-order census extension

The order-38 census and exact paired publication are complete, and its raw
checkpoint has been retired under the recorded immutable lease. The next
approved order is 39 (48,462 graphs). The remaining approved odd-order
counts and original archive MD5 values are pinned in odd_preflight.py from
Holt--Royle Table 3 and Zenodo DOI 10.5281/zenodo.4010122.

This first workflow is read-only and does not start a census or write a data
branch. It verifies the actual downloaded source, native order support,
complement singleton and pair handling, and independent exhaustive EPPA
maxima on small vertex-transitive graphs. Orders 39, 43 and 47 cannot have
self-complementary regular graphs: their required middle degree is odd.
Orders 41 and 45 can. At those orders the central degree must be grouped
by reciprocal canonical complements rather than divided by two.

Before starting a census, implement and test deterministic complement-group
shards (singletons counted once), exact source and record membership,
monotone resumable checkpoint validation, bounded worker submission and
single-writer immutable leases on a separate order data branch. Use the
existing exact solver and retain all previously completed records. Do not
reuse the even-order assumption of two graphs per group. No expensive even
order is authorised. Publication remains independently gated on exact
restoration and actual capacity.
