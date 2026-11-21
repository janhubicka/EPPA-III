#!/bin/bash
set -e
cd "$(dirname "$0")"
PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"
python3 generate_uhgraphs.py
cp uhgraphs-1.svg "$PICTURES_DIR/uhgraphs-1.svg"
cp uhgraphs-2.svg "$PICTURES_DIR/uhgraphs-2.svg"
cp uhgraphs-3.svg "$PICTURES_DIR/uhgraphs-3.svg"

