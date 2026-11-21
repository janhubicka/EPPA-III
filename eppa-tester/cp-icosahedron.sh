#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf data/base_figures/icosahedron.pdf 1 --width 120 --no-blocks
cp icosahedron_subgraph_002_v007.svg "$PICTURES_DIR/icosahedron-1.svg"
cp icosahedron_subgraph_004_v001.svg "$PICTURES_DIR/icosahedron-2.svg"
cp icosahedron_subgraph_001_v001.svg "$PICTURES_DIR/icosahedron-3.svg"
cp icosahedron_subgraph_003_v005.svg "$PICTURES_DIR/icosahedron-4.svg"

