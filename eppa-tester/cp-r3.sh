#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf r3_1.txt r3_2.txt r3_4.txt r3_5.txt
cp r3_1_orig_subgraph_001_v001.svg "$PICTURES_DIR/r3-1.svg"
cp r3_2_orig_subgraph_001_v001.svg "$PICTURES_DIR/r3-2.svg"
cp r3_4_orig_subgraph_001_v001.svg "$PICTURES_DIR/r3-3.svg"
cp r3_4_orig_subgraph_001_v001.svg "$PICTURES_DIR/r3-4.svg"
cp r3_5_orig_subgraph_001_v001.svg "$PICTURES_DIR/r3-5.svg"

