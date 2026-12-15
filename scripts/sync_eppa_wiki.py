#!/usr/bin/env python3
"""Overlay versioned Markdown onto a cloned wiki, preserving unrelated pages.

A caller commits the overlay on the cloned HEAD and uses a normal Git push.
"""
import argparse
from pathlib import Path
import re

LINK = re.compile(r"(\]\()([^\s()]+)(\))")
FENCE = re.compile(r"^\s*(`{3,}|~{3,})")

def render(source, names, base):
    fence = None
    lines = []
    def link(match):
        prefix, url, suffix = match.groups()
        path, sep, fragment = url.partition("#")
        if path.startswith("../../"):
            path = base + path[6:]
        elif path == "README.md":
            path = "Home"
        elif path in names:
            path = path[:-3]
        else:
            return match.group()
        return prefix + path + sep + fragment + suffix
    for line in source.splitlines(keepends=True):
        marker = FENCE.match(line)
        if marker:
            token = marker.group(1)
            if fence is None:
                fence = token
            elif token[0] == fence[0] and len(token) >= len(fence):
                fence = None
            lines.append(line)
        elif fence is None:
            lines.append(LINK.sub(link, line))
        else:
            lines.append(line)
    return "".join(lines)

def overlay(src, dst, base):
    pages = sorted(src.glob("*.md"))
    names = {p.name for p in pages}
    if "README.md" not in names or "_Sidebar.md" not in names:
        raise ValueError("Missing versioned wiki home or sidebar")
    for p in pages:
        name = "Home.md" if p.name == "README.md" else p.name
        target = dst / name
        if target.is_symlink():
            raise ValueError("Unexpected wiki symlink: " + name)
        target.write_text(render(p.read_text(encoding="utf-8"), names, base), encoding="utf-8")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("wiki", type=Path)
    parser.add_argument("base_url")
    args = parser.parse_args()
    overlay(args.source, args.wiki, args.base_url.rstrip("/") + "/")

if __name__ == "__main__":
    main()
