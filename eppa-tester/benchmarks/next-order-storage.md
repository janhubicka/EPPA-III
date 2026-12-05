# Extension plan after the orbital migration

Exact census counts are the pinned Holt--Royle constants in
`build_eppa_catalogue.py`. The already approved odd orders are relatively
small: 41 = 52,488; 43 = 99,880; 45 = 399,420; 47 = 364,724.
Order 41 has 56 self-complementary classes, requiring the verified mixed
complement-group codec (one record each). A byte-exact mixed archive is
a safe first publication format; the current orbital recipe format is
pair-only and must not silently double-count singletons.

The uncomputed even orders are much larger: 40 = 13,104,170;
42 = 9,462,226; 44 = 39,134,640; 46 = 34,333,800. At the measured
3.30 bytes per graph of the five completed pilot orders, these four
would hypothetically require about 317 MB; this is only a planning
estimate, not a measured compression ratio or guarantee for those
orders. The original graph-by-graph paired codec would be too large for
an intermediate GitHub checkpoint. An exact streaming action-based
encoder is the preferred next research step: compute the full group,
cache verified intrinsic witness tables per action, emit sorted masks
and use the original solver for exceptional actions. Benchmark and
independently certify this approach on existing complete archives
before authorizing multi-million-graph computations.
