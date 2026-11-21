#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf c5-1.txt c5-2.txt c5-3.txt
cp c5-1_orig_subgraph_001_v001.svg "$PICTURES_DIR/c5-1.svg"
cp c5-2_orig_subgraph_001_v001.svg "$PICTURES_DIR/c5-2.svg"
cp c5-3_orig_subgraph_001_v001.svg "$PICTURES_DIR/c5-3.svg"

