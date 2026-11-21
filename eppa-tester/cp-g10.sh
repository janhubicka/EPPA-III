#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf g10-004-pretty.txt g10-004_comp.txt
cp g10-004-pretty_orig_subgraph_001_v003.svg "$PICTURES_DIR/g10-1.svg"
cp g10-004-pretty_orig_subgraph_002_v003.svg "$PICTURES_DIR/g10-2.svg"
cp g10-004-pretty_orig_subgraph_003_v001.svg "$PICTURES_DIR/g10-3.svg"
cp g10-004_comp_orig_subgraph_001_v001.svg "$PICTURES_DIR/g10-comp-1.svg"
cp g10-004_comp_orig_subgraph_002_v001.svg "$PICTURES_DIR/g10-comp-2.svg"
cp g10-004_comp_orig_subgraph_003_v001.svg "$PICTURES_DIR/g10-comp-3.svg"

