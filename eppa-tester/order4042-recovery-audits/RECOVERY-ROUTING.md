# Completed orders 40 and 42

Use the immutable exact-recovery releases, not the retired census branches:
- [Order 40](https://github.com/janhubicka/EPPA-III/releases/tag/order40-exact-recovery-v1)
- [Order 42](https://github.com/janhubicka/EPPA-III/releases/tag/order42-exact-recovery-v1)

The publication receipts enumerate all parts and SHA-256 digests. Each part contains its restore tools, manifest and checksums. The published-audit scripts independently restore each part. Historical Git objects are separately preserved in the Drive files listed by the order-specific history-drive receipts. The 103 legacy order-42 shards have no index rows; restore them with the included legacy verifier, without synthesizing rows.

Browse the [live orbital catalogue](https://janhubicka.github.io/EPPA-III/). The former census and publication workflows are frozen; use the immutable recovery and verification tools for completed orders.
