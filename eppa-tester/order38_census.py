#!/usr/bin/env python3
"""Checksum-pinned even-order worker, with the verified order-36 merge rules."""
import order36_census as S

if __name__=="__main__":
    S.select_order(38)
    S.main()
