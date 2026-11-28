#!/bin/bash

# Driver script for the EPPA Graph Analysis Toolchain
# Usage:
#   For PDF input:  ./solve_graph.sh [-j/--jobs N] [-w/--width W] [-n|--no-blocks] [--no-pdf] [--solver old|new|both] <pdf_file> [page_num] [additional eppa args...]
#   For TXT inputs: ./solve_graph.sh [-j/--jobs N] [-w/--width W] [-n|--no-blocks] [--no-pdf] [--solver old|new|both] <txt_file1> [txt_file2] ...

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR" || exit 1

MAX_JOBS=$(nproc 2>/dev/null || echo 1)
SOLVER="old"
NO_PDF=0
WIDTH_ARGS=()
BLOCK_ARGS=()

FILES=()
while [[ "$#" -gt 0 ]]; do
    case "$1" in
        -j|--jobs)
            if [[ -n "$2" && "$2" =~ ^[1-9][0-9]*$ ]]; then
                MAX_JOBS=$2
                shift 2
            else
                echo "Error: -j/--jobs requires a positive integer argument"
                exit 1
            fi
            ;;
        -w|--width)
            if [[ -n "$2" ]]; then
                WIDTH_ARGS=("--width" "$2")
                shift 2
            else
                echo "Error: -w/--width requires a width argument"
                exit 1
            fi
            ;;
        -n|--no-blocks)
            BLOCK_ARGS=("--no-blocks")
            shift 1
            ;;
        --no-pdf)
            NO_PDF=1
            shift 1
            ;;
        --solver)
            if [[ "$2" == "old" || "$2" == "new" || "$2" == "both" ]]; then
                SOLVER=$2
                shift 2
            else
                echo "Error: --solver must be old, new, or both"
                exit 1
            fi
            ;;
        -h|--help)
            echo "Usage (PDF): $0 [-j/--jobs N] [-w/--width W] [-n|--no-blocks] [--no-pdf] [--solver old|new|both] <pdf_file> [page_num] [additional eppa args...]"
            echo "Usage (TXT): $0 [-j/--jobs N] [-w/--width W] [-n|--no-blocks] [--no-pdf] [--solver old|new|both] <txt_file1> [txt_file2] ..."
            exit 0
            ;;
        *)
            FILES+=("$1")
            shift 1
            ;;
    esac
done

if [ "${#FILES[@]}" -lt 1 ]; then
    echo "Usage (PDF): $0 [-j/--jobs N] [-w/--width W] [-n|--no-blocks] [--no-pdf] [--solver old|new|both] <pdf_file> [page_num] [additional eppa args...]"
    echo "Usage (TXT): $0 [-j/--jobs N] [-w/--width W] [-n|--no-blocks] [--no-pdf] [--solver old|new|both] <txt_file1> [txt_file2] ..."
    exit 1
fi

if [[ "$SOLVER" == "old" || "$SOLVER" == "both" ]]; then
    make -s eppa || exit 1
fi
if [[ "$SOLVER" == "new" || "$SOLVER" == "both" ]]; then
    make -s eppa_transversal || exit 1
fi

FIRST_ARG=${FILES[0]}

run_single_txt() {
    local TXT_FILE=$1
    if [ ! -f "$TXT_FILE" ]; then
        echo "Error: File not found: $TXT_FILE"
        return 1
    fi
    local BASE_NAME
    BASE_NAME=$(basename "$TXT_FILE" .txt)
    local OUTPUT_BASE="${BASE_NAME}"

    echo "================================================"
    echo "Processing text file: $TXT_FILE"
    echo "================================================"

    rm -f "${OUTPUT_BASE}_orig_subgraph_"* "${OUTPUT_BASE}_orig_failure_"* \
          "${OUTPUT_BASE}_trans_subgraph_"* "${OUTPUT_BASE}_trans_failure_"*

    cp "$TXT_FILE" "${BASE_NAME}_parsed.txt" || return 1

    echo "[$BASE_NAME] --- Step 1.5: Generating automorphism generators ---"
    python3 get_gens.py "${BASE_NAME}_parsed.txt" "${BASE_NAME}_gens.txt"
    local GENS_STATUS=$?
    if [ $GENS_STATUS -ne 0 ]; then
        echo "[$BASE_NAME] Warning: Could not generate generators using igraph."
        GENS_ARG=""
    else
        GENS_ARG="${BASE_NAME}_gens.txt"
    fi

    local EPPA_STATUS=0
    if [[ "$SOLVER" == "old" || "$SOLVER" == "both" ]]; then
        echo "[$BASE_NAME] --- Step 2a: Solving with original EPPA ---"
        ./eppa --format new --half --best 20 --base "${OUTPUT_BASE}_orig" "${WIDTH_ARGS[@]}" "${BLOCK_ARGS[@]}" "${BASE_NAME}_parsed.txt" $GENS_ARG > /dev/null 2> "${OUTPUT_BASE}_orig_time.err"
        EPPA_STATUS=$?
    fi

    local TRANS_STATUS=0
    if [[ "$SOLVER" == "new" || "$SOLVER" == "both" ]]; then
        echo "[$BASE_NAME] --- Step 2b: Solving with Transversal EPPA ---"
        ./eppa_transversal --format new --half --best 20 --base "${OUTPUT_BASE}_trans" "${WIDTH_ARGS[@]}" "${BLOCK_ARGS[@]}" "${BASE_NAME}_parsed.txt" $GENS_ARG > /dev/null 2> "${OUTPUT_BASE}_trans_time.err"
        TRANS_STATUS=$?
    fi

    if [ $EPPA_STATUS -ne 0 ] || [ $TRANS_STATUS -ne 0 ]; then
        echo "[$BASE_NAME] Error: One of the solvers failed."
        return 2
    fi

    if [[ "$SOLVER" == "both" ]]; then
        local ORIG_COUNT
        local TRANS_COUNT
        ORIG_COUNT=$(ls -1 "${OUTPUT_BASE}_orig_subgraph_"*"_v001.txt" 2>/dev/null | wc -l)
        TRANS_COUNT=$(ls -1 "${OUTPUT_BASE}_trans_subgraph_"*"_v001.txt" 2>/dev/null | wc -l)
        if [ "$ORIG_COUNT" -ne "$TRANS_COUNT" ]; then
            echo "[$BASE_NAME] MISMATCH ERROR: Original found $ORIG_COUNT subgraphs, Transversal found $TRANS_COUNT."
            return 2
        fi
        python3 - "$OUTPUT_BASE" << 'PY'
import glob, sys, networkx as nx
base = sys.argv[1]
def load_g6s(prefix):
    out = []
    for p in sorted(glob.glob(f"{prefix}_subgraph_*_v001.txt")):
        for line in open(p):
            if line.startswith("Graph6:"):
                out.append(nx.from_graph6_bytes(line.split(":", 1)[1].strip().encode("ascii")))
                break
    return out
a = load_g6s(f"{base}_orig")
b = load_g6s(f"{base}_trans")
used = set()
for ga in a:
    match = next((j for j, gb in enumerate(b) if j not in used and nx.is_isomorphic(ga, gb)), None)
    if match is None:
        print(f"[{base}] MISMATCH ERROR: isomorphism mismatch between solvers")
        sys.exit(2)
    used.add(match)
print(f"[{base}] VERIFICATION SUCCESS: Both solvers agree ({len(a)} maximal subgraphs).")
PY
        if [ $? -ne 0 ]; then
            return 2
        fi
    fi

    if [ "$NO_PDF" -eq 0 ]; then
        echo "[$BASE_NAME] --- Step 3: Combining results into PDF report ---"
        if [[ "$SOLVER" == "new" ]]; then
            python3 generate_pdf.py "${OUTPUT_BASE}_trans"
        else
            python3 generate_pdf.py "${OUTPUT_BASE}_orig"
        fi
        if [ $? -ne 0 ]; then
            echo "[$BASE_NAME] Error: PDF generation failed."
            return 3
        fi
    fi

    return 0
}

if [[ "$FIRST_ARG" == *.txt ]]; then
    echo "Running in parallel mode using up to $MAX_JOBS thread(s)..."
    # Keep each PID until its status has actually been collected.
    declare -A basenames
    pids=()
    for TXT_FILE in "${FILES[@]}"; do
        name=$(basename "$TXT_FILE" .txt)
        if [[ -n "${basenames[$name]+x}" ]]; then
            echo "Error: duplicate output basename $name"; exit 1
        fi
        basenames[$name]=1
    done
    finish_oldest() {
        local pid="${pids[0]}"
        if wait "$pid"; then
            pids=("${pids[@]:1}")
        else
            local status=$?
            echo "Error: solver task $pid failed (status $status)."
            for pid in "${pids[@]:1}"; do kill "$pid" 2>/dev/null || :; done
            for pid in "${pids[@]:1}"; do wait "$pid" 2>/dev/null || :; done
            exit 1
        fi
    }
    for TXT_FILE in "${FILES[@]}"; do
        while (( ${#pids[@]} >= MAX_JOBS )); do finish_oldest; done
        run_single_txt "$TXT_FILE" &
        pids+=("$!")
    done
    while (( ${#pids[@]} )); do finish_oldest; done
    echo "All text files processed successfully!"
else
    PDF_FILE=${FILES[0]}
    PAGE_NUM=${FILES[1]:-1}
    echo "================================================"
    echo "Processing PDF file $PDF_FILE page $PAGE_NUM"
    echo "================================================"

    BASE_NAME=$(basename "$PDF_FILE" .pdf)
    BASE_NAME=$(basename "$BASE_NAME" .txt)
    OUTPUT_BASE="${BASE_NAME}"

    rm -f "${OUTPUT_BASE}_subgraph_"* "${OUTPUT_BASE}_failure_"*

    echo "--- Step 1: Parsing Graph from PDF ---"
    python3 parse_pdf_graph.py "$PDF_FILE" "$PAGE_NUM" > "${BASE_NAME}_parsed.txt"
    if [ $? -ne 0 ]; then
        echo "Error: Parser failed."
        exit 1
    fi

    echo "--- Step 1.5: Generating automorphism generators ---"
    python3 get_gens.py "${BASE_NAME}_parsed.txt" "${BASE_NAME}_gens.txt"
    if [ $? -ne 0 ]; then
        echo "Warning: Could not generate generators using igraph."
        GENS_ARG=""
    else
        GENS_ARG="${BASE_NAME}_gens.txt"
    fi

    echo "--- Step 2: Solving for maximal EPPA subgraphs (size >= n/2) ---"
    EXTRA_ARGS=("${FILES[@]:2}")
    SOLVER_BIN="./eppa"
    if [[ "$SOLVER" == "new" ]]; then
        SOLVER_BIN="./eppa_transversal"
    fi
    echo "$SOLVER_BIN" --format new --half --best 20 --base "$OUTPUT_BASE" "${WIDTH_ARGS[@]}" "${BLOCK_ARGS[@]}" "${BASE_NAME}_parsed.txt" $GENS_ARG "${EXTRA_ARGS[@]}"
    "$SOLVER_BIN" --format new --half --best 20 --base "$OUTPUT_BASE" "${WIDTH_ARGS[@]}" "${BLOCK_ARGS[@]}" "${BASE_NAME}_parsed.txt" $GENS_ARG "${EXTRA_ARGS[@]}" > /dev/null
    if [ $? -ne 0 ]; then
        echo "Error: Eppa solver failed. Terminating."
        exit 1
    fi

    if [ "$NO_PDF" -eq 0 ]; then
        echo "--- Step 3: Combining results into PDF report ---"
        python3 generate_pdf.py "$OUTPUT_BASE"
        if [ $? -ne 0 ]; then
            echo "Error: PDF generation failed."
            exit 1
        fi
    fi
fi

