#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
./solve_graph.sh --no-pdf schlafli.txt
cp schlafli_orig_subgraph_001_v011.svg "$PICTURES_DIR/schlafli-1.svg"
cp schlafli_orig_subgraph_002_v008.svg "$PICTURES_DIR/schlafli-2.svg"
cp schlafli_orig_subgraph_003_v001.svg "$PICTURES_DIR/schlafli-3.svg"
cp schlafli_orig_subgraph_004_v007.svg "$PICTURES_DIR/schlafli-4.svg"
cp schlafli_orig_subgraph_005_v003.svg "$PICTURES_DIR/schlafli-5.svg"
cp schlafli_orig_subgraph_006_v002.svg "$PICTURES_DIR/schlafli-6.svg"
cp schlafli_orig_subgraph_007_v002.svg "$PICTURES_DIR/schlafli-7.svg"
cp schlafli_orig_subgraph_008_v002.svg "$PICTURES_DIR/schlafli-8.svg"
cp schlafli_orig_subgraph_009_v006.svg "$PICTURES_DIR/schlafli-9.svg"
cp schlafli_orig_subgraph_010_v001.svg "$PICTURES_DIR/schlafli-10.svg"
cp schlafli_orig_subgraph_011_v001.svg "$PICTURES_DIR/schlafli-11.svg"
cp schlafli_orig_subgraph_012_v009.svg "$PICTURES_DIR/schlafli-12.svg"
cp schlafli_orig_subgraph_013_v001.svg "$PICTURES_DIR/schlafli-13.svg"
cp schlafli_orig_subgraph_014_v020.svg "$PICTURES_DIR/schlafli-14.svg"
cp schlafli_orig_failure_002_v008.svg "$PICTURES_DIR/schlafli-failure-1.svg"

