# Runner throughput benchmark (5 December 2026)

Run 47539882114. All runners used the same deterministic sample of
1,079 complement groups (2,102 order-41 graphs), input SHA-256
d376105c21588462c6812118c718cf1b4cbd1934ffb7b8e3c5467d6878cf6df8.
All maximal witness orbits matched the certified checkpoint exactly.
The timing measures full solve-group calls, not only nauty or a graph
index microbenchmark. Source loading/build time and orbit verification
are excluded, index time is reported separately.

| Runner | 2 worker threads (graphs/s) | Best tested threads | Best graphs/s |
| --- | ---: | ---: | ---: |
| ubuntu-24.04 x64 | 191.86 | 4 | 196.49 |
| ubuntu-24.04-arm | 159.07 | 4 | 171.08 |
| macos-15 ARM64 | 88.17 | 3 | 105.41 |

Keep Linux x64 for production, with independent job-level parallelism.
The two-thread to four-thread gain on Linux x64 was only about 2.4% in
this sample. The four-shard per order plan uses the previously validated
two solver threads per runner; it preserves the immutable native solver
and only generalizes partition stride, worker count and preflight SHA.
No paid or larger runners are requested. Different host allocations and
library/compiler versions can influence these measurements; do not treat
one run as a universal platform ranking.
