#!/usr/bin/env python3
"""Combine EPPA solver subgraph/failure SVG and metadata files into a PDF report."""
import glob
import os
import re
import sys
from reportlab.graphics import renderPDF
from reportlab.lib.pagesizes import letter
from reportlab.lib.units import inch
from reportlab.pdfgen import canvas
from svglib.svglib import svg2rlg


def detect_graph_type(base_name):
    txts = sorted(glob.glob(f"{base_name}_subgraph_*_v*.txt"))
    if not txts:
        return []
    all_tokens = []
    seen = set()
    for txt_path in txts:
        try:
            with open(txt_path, "r", errors="replace") as f:
                for line in f:
                    if line.startswith("Label:"):
                        raw = line.split(":", 1)[1].strip()
                        tokens = [t.strip().replace(" ", "-") for t in raw.split(",")]
                        for t in tokens:
                            if t and t not in seen:
                                seen.add(t)
                                all_tokens.append(t)
        except OSError:
            pass
    return all_tokens


def generate_pdf(base_name):
    tokens = detect_graph_type(base_name)
    if tokens:
        tag = "_".join(tokens)
        pdf_filename = f"{base_name}_{tag}_subgraphs.pdf"
    else:
        pdf_filename = f"{base_name}_subgraphs.pdf"

    c = canvas.Canvas(pdf_filename, pagesize=letter)
    width, height = letter

    metadata_files = sorted(glob.glob(f"{base_name}_subgraph_*_v001.txt"))
    if not metadata_files:
        print(f"No metadata files found matching {base_name}_subgraph_*_v001.txt")
        return

    processed_sub_ids = set()
    for meta_file in metadata_files:
        match = re.search(r"_subgraph_(\d+)_v001\.txt", meta_file)
        if not match:
            continue
        sub_id = match.group(1)
        if sub_id in processed_sub_ids:
            continue
        processed_sub_ids.add(sub_id)

        with open(meta_file, "r", encoding="utf-8") as f:
            lines = f.readlines()

        c.setFont("Helvetica-Bold", 16)
        c.drawString(1 * inch, height - 1 * inch, f"Subgraph {sub_id}")

        c.setFont("Helvetica", 12)
        y = height - 1.5 * inch
        for line in lines:
            if line.startswith("Graph6:"):
                g6 = line.split(":", 1)[1].strip()
                c.drawString(1 * inch, y, "Graph6 Code:")
                y -= 0.2 * inch
                text = c.beginText(1 * inch, y)
                text.setFont("Courier", 8)
                text.setLeading(10)
                for i in range(0, len(g6), 80):
                    text.textLine(g6[i : i + 80])
                c.drawText(text)
                y = text.getY() - 0.3 * inch
            else:
                c.drawString(1 * inch, y, line.strip())
                y -= 0.25 * inch

            if y < 1 * inch:
                c.showPage()
                y = height - 1 * inch
                c.setFont("Helvetica", 12)

        c.showPage()

        svg_files = sorted(glob.glob(f"{base_name}_subgraph_{sub_id}_v*.svg"))
        for svg_file in svg_files:
            match_v = re.search(r"_v(\d+)\.svg", svg_file)
            if not match_v:
                continue
            v_id = match_v.group(1)

            c.setFont("Helvetica-Bold", 14)
            c.drawString(1 * inch, height - 0.75 * inch, f"Subgraph {sub_id} - Variant {v_id}")

            try:
                drawing = svg2rlg(svg_file)
                sc = min((width - 2 * inch) / drawing.width, (height - 2 * inch) / drawing.height)
                drawing.width *= sc
                drawing.height *= sc
                drawing.scale(sc, sc)
                x_off = (width - drawing.width) / 2
                y_off = (height - drawing.height) / 2 - 0.5 * inch
                renderPDF.draw(drawing, c, x_off, y_off)
            except Exception as e:
                c.drawString(1 * inch, height - 2 * inch, f"Error rendering SVG: {e}")

            c.showPage()

    c.save()
    print(f"Success! Final report generated: {pdf_filename}")


def generate_failure_pdf(base_name):
    pdf_filename = f"{base_name}_failures.pdf"
    metadata_files = sorted(glob.glob(f"{base_name}_failure_*_v001.txt"))
    if not metadata_files:
        print(f"No failure metadata files found matching {base_name}_failure_*_v001.txt")
        return

    c = canvas.Canvas(pdf_filename, pagesize=letter)
    width, height = letter

    processed_ids = set()
    for meta_file in metadata_files:
        match = re.search(r"_failure_(\d+)_v001\.txt", meta_file)
        if not match:
            continue
        fail_id = match.group(1)
        if fail_id in processed_ids:
            continue
        processed_ids.add(fail_id)

        with open(meta_file, "r", encoding="utf-8") as f:
            lines = f.readlines()

        c.setFont("Helvetica-Bold", 16)
        c.drawString(1 * inch, height - 1 * inch, f"Minimal Failure {fail_id}")

        c.setFont("Helvetica", 12)
        y = height - 1.5 * inch
        for line in lines:
            if line.startswith("Graph6:"):
                g6 = line.split(":", 1)[1].strip()
                c.drawString(1 * inch, y, "Graph6 Code:")
                y -= 0.2 * inch
                text = c.beginText(1 * inch, y)
                text.setFont("Courier", 8)
                text.setLeading(10)
                for i in range(0, len(g6), 80):
                    text.textLine(g6[i : i + 80])
                c.drawText(text)
                y = text.getY() - 0.3 * inch
            else:
                c.drawString(1 * inch, y, line.strip())
                y -= 0.25 * inch

            if y < 1 * inch:
                c.showPage()
                y = height - 1 * inch
                c.setFont("Helvetica", 12)

        c.showPage()

        svg_files = sorted(glob.glob(f"{base_name}_failure_{fail_id}_v*.svg"))
        for svg_file in svg_files:
            match_v = re.search(r"_v(\d+)\.svg", svg_file)
            if not match_v:
                continue
            v_id = match_v.group(1)

            c.setFont("Helvetica-Bold", 14)
            c.drawString(1 * inch, height - 0.75 * inch, f"Failure {fail_id} - Variant {v_id}")

            try:
                drawing = svg2rlg(svg_file)
                sc = min((width - 2 * inch) / drawing.width, (height - 2 * inch) / drawing.height)
                drawing.width *= sc
                drawing.height *= sc
                drawing.scale(sc, sc)
                x_off = (width - drawing.width) / 2
                y_off = (height - drawing.height) / 2 - 0.5 * inch
                renderPDF.draw(drawing, c, x_off, y_off)
            except Exception as e:
                c.drawString(1 * inch, height - 2 * inch, f"Error rendering SVG: {e}")

            c.showPage()

    c.save()
    print(f"Success! Failure report generated: {pdf_filename}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python3 generate_pdf.py <base_name> [--failures]")
        sys.exit(1)
    base = sys.argv[1]
    if "--failures" in sys.argv:
        generate_failure_pdf(base)
    else:
        generate_pdf(base)
        if glob.glob(f"{base}_failure_*_v001.txt"):
            generate_failure_pdf(base)

