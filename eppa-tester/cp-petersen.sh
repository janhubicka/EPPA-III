#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf petersen.txt
cp petersen_orig_subgraph_001_v001.svg "$PICTURES_DIR/petersen-1.svg"
cp petersen_orig_subgraph_002_v002.svg "$PICTURES_DIR/petersen-2.svg"

