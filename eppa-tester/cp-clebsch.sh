#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf data/base_figures/clebsch.pdf 1 --width 170
cp clebsch_subgraph_001_v001.svg "$PICTURES_DIR/clebsch-1.svg"
cp clebsch_subgraph_002_v001.svg "$PICTURES_DIR/clebsch-2.svg"
cp clebsch_subgraph_003_v003.svg "$PICTURES_DIR/clebsch-3.svg"
cp clebsch_subgraph_004_v003.svg "$PICTURES_DIR/clebsch-4.svg"
cp clebsch_subgraph_005_v001.svg "$PICTURES_DIR/clebsch-5.svg"

