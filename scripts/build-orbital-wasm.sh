#!/usr/bin/env bash
# Build from the same nauty source version as the native archive tool.
# Usage: bash scripts/build-orbital-wasm.sh /path/to/configured/nauty-source output.mjs
set -euo pipefail
src=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
mkdir -p "$(dirname "$out")"
# nauty's dense implementation needs these five C translation units.
for name in nauty nautil naugraph schreier naurng; do
  emcc -O3 -DWORDSIZE=32 -I"$src" -c "$src/$name.c" -o "$work/$name.o"
done
em++ -O3 -std=c++17 -fexceptions -DWORDSIZE=32 -I"$src" \
  "$root/eppa-tester/orbital_wasm.cpp" "$root/eppa-tester/nauty_backend.cpp" "$work"/*.o \
  --no-entry -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web,worker,node \
  -sALLOW_MEMORY_GROWTH=1 -sDISABLE_EXCEPTION_CATCHING=0 \
  -sEXPORTED_RUNTIME_METHODS=ccall,UTF8ToString -o "$out"
