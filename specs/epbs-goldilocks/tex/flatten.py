#!/usr/bin/env python3
"""Expand the shared sections of an ePBS Goldilocks TeX source on stdout."""
import pathlib
import re
import sys

src = pathlib.Path(sys.argv[1])
for line in src.read_text().splitlines(keepends=True):
    m = re.fullmatch(r'\\input\{((?:\.\./\.\./goldilocks/tex/)?shared/[\w-]+)\}\n', line)
    sys.stdout.write((src.parent / (m[1] + '.tex')).read_text() if m else line)
