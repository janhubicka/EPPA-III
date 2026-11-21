#!/usr/bin/env python3
"""
Extract alltransN.tar archives from alltrans-database/ into alltransN/ directories.

Usage:
    python3 extract_alltrans.py              # extract all tars
    python3 extract_alltrans.py 12 15 20     # extract only specific n values
    python3 extract_alltrans.py --db-dir /path/to/tars --out-dir /path/to/dest 24 26
"""
from __future__ import annotations

import argparse
import glob
import os
import sys
import tarfile
from pathlib import Path


def main() -> int:
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db-dir", type=Path, default=base / "alltrans-database",
                        help="Directory containing alltransN.tar archives")
    parser.add_argument("--out-dir", type=Path, default=base,
                        help="Parent directory where alltransN/ subdirectories are created")
    parser.add_argument("orders", nargs="*", type=int, help="Optional specific vertex counts N")
    args = parser.parse_args()

    if not args.db_dir.is_dir():
        print(f"ERROR: alltrans-database directory not found at {args.db_dir}", file=sys.stderr)
        return 1

    if args.orders:
        tar_files = []
        for n in args.orders:
            p = args.db_dir / f"alltrans{n}.tar"
            if p.is_file():
                tar_files.append(p)
            else:
                print(f"WARNING: {p.name} not found in {args.db_dir}", file=sys.stderr)
    else:
        tar_files = sorted(Path(p) for p in glob.glob(str(args.db_dir / "alltrans*.tar")))

    if not tar_files:
        print("No tar files found.")
        return 0

    print(f"Found {len(tar_files)} tar archive(s) to extract.\n")
    for tar_path in tar_files:
        tar_name = tar_path.name
        n_str = tar_name.replace("alltrans", "").replace(".tar", "")
        dest_dir = args.out_dir / f"alltrans{n_str}"
        dest_dir.mkdir(parents=True, exist_ok=True)

        try:
            with tarfile.open(tar_path, "r:*") as tf:
                members = [m for m in tf.getmembers() if m.isfile()]
        except Exception as e:
            print(f"ERROR reading {tar_name}: {e}", file=sys.stderr)
            continue

        already = sum(1 for m in members if (dest_dir / os.path.basename(m.name)).is_file())
        if already == len(members):
            print(f"  {tar_name}: all {len(members)} file(s) already extracted — skipping.")
            continue

        print(f"  {tar_name} -> {dest_dir}/ ({len(members)} file(s)) ...", end=" ", flush=True)
        try:
            with tarfile.open(tar_path, "r:*") as tf:
                for member in members:
                    member.name = os.path.basename(member.name)
                    tf.extract(member, path=dest_dir, filter="fully_trusted")
            print("OK")
        except Exception as e:
            print(f"ERROR: {e}", file=sys.stderr)

    print("\nDone.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

