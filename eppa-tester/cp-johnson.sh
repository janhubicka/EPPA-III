#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf --width 170 johnson-petersen.txt
cp johnson-petersen_orig_subgraph_001_v001.svg "$PICTURES_DIR/johnson-1.svg"
cp johnson-petersen_orig_subgraph_002_v001.svg "$PICTURES_DIR/johnson-2.svg"
cp johnson-petersen_orig_subgraph_003_v001.svg "$PICTURES_DIR/johnson-3.svg"
cp johnson-petersen_orig_subgraph_004_v004.svg "$PICTURES_DIR/johnson-4.svg"
cp johnson-petersen_orig_subgraph_005_v016.svg "$PICTURES_DIR/johnson-5.svg"
cp johnson-petersen_orig_subgraph_006_v007.svg "$PICTURES_DIR/johnson-6.svg"
cp johnson-petersen_orig_subgraph_007_v016.svg "$PICTURES_DIR/johnson-7.svg"
cp johnson-petersen_orig_subgraph_008_v012.svg "$PICTURES_DIR/johnson-8.svg"
cp johnson-petersen_orig_subgraph_009_v002.svg "$PICTURES_DIR/johnson-9.svg"
cp johnson-petersen_orig_subgraph_010_v003.svg "$PICTURES_DIR/johnson-10.svg"

