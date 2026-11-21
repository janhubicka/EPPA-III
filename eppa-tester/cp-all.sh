#!/bin/bash
set -e
cd "$(dirname "$0")"

SVG_ONLY=0
FORCE_PDF=0
export PICTURES_DIR="${PICTURES_DIR:-./Pictures}"
mkdir -p "$PICTURES_DIR"

while [[ "$#" -gt 0 ]]; do
    case "$1" in
        --svg-only)
            SVG_ONLY=1
            shift
            ;;
        --force-pdf)
            FORCE_PDF=1
            shift
            ;;
        -h|--help)
            echo "Usage: $0 [--svg-only] [--force-pdf]"
            exit 0
            ;;
        *)
            echo "Unknown option: $1"
            exit 1
            ;;
    esac
done

SCRIPTS=(
    cp-uhgraphs.sh
    cp-taylor-double.sh
    cp-wagner.sh
    cp-c5.sh
    cp-r3.sh
    cp-petersen.sh
    cp-g10.sh
    cp-g8.sh
    cp-icosahedron.sh
    cp-clebsch.sh
    cp-johnson.sh
    cp-schlafli.sh
)

TARGETS=()
while IFS= read -r fname; do
    TARGETS+=("$PICTURES_DIR/$fname")
done < <(awk '/^cp / { sub(/.*\//, "", $NF); print $NF }' "${SCRIPTS[@]}" | sort -u)

declare -A PRE_HASH
for svg in "${TARGETS[@]}"; do
    if [ -f "$svg" ]; then
        PRE_HASH["$svg"]=$(sha256sum "$svg" | awk '{print $1}')
    else
        PRE_HASH["$svg"]=""
    fi
done

for script in "${SCRIPTS[@]}"; do
    echo "=== Running $script ==="
    bash "./$script"
done

# Copy static base figures (e.g., fourgrid.pdf) if present
if [ -f "data/base_figures/fourgrid.pdf" ] && [ ! -f "$PICTURES_DIR/fourgrid.pdf" ]; then
    cp "data/base_figures/fourgrid.pdf" "$PICTURES_DIR/fourgrid.pdf"
fi

if [ "$SVG_ONLY" -eq 1 ]; then
    echo "Skipping PDF export (--svg-only)."
    exit 0
fi

CONVERTED=0
for svg in "${TARGETS[@]}"; do
    if [ ! -f "$svg" ]; then
        echo "Error: Expected target SVG missing: $svg"
        exit 1
    fi
    pdf="${svg%.svg}.pdf"
    post_hash=$(sha256sum "$svg" | awk '{print $1}')
    if [ "$FORCE_PDF" -eq 1 ] || [ ! -f "$pdf" ] || [ "${PRE_HASH[$svg]}" != "$post_hash" ]; then
        echo "Exporting PDF: $svg -> $pdf"
        inkscape "$svg" --export-type=pdf -o "$pdf"
        CONVERTED=$((CONVERTED + 1))
    fi
done

echo "Done. Converted $CONVERTED PDF(s) across ${#TARGETS[@]} target SVG(s)."

