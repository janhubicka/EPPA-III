#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf wagner.txt
cp wagner_orig_subgraph_001_v001.svg "$PICTURES_DIR/wagner.svg"

