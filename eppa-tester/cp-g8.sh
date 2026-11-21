#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf g8-002.txt
cp g8-002_orig_subgraph_001_v001.svg "$PICTURES_DIR/g8-002.svg"

