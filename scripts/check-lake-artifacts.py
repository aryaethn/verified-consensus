#!/usr/bin/env python3
"""Read-only check that the local Lake module outputs are the artifacts their traces name.

Usage: check-lake-artifacts.py [--fix] [BUILD_DIR] (default .lake/build); LAKE_CACHE_DIR names the cache.
--fix unlinks each shared .trace/.hash and the .trace of each module with a STALE or MISSING output
(names in BUILD_DIR only; the cache and the other tree keep their files), so the next `lake build`
re-fetches or rebuilds exactly those modules, then exits 0.
Fails (exit 1) on
  SHARED   a .trace or .hash file with more than one hard link: another tree's build rewrites it in place;
  STALE    a local output hard-linked into the cache, but not to the entry its trace names;
  MISSING  a local output whose trace names a cache entry that does not exist (cannot be checked).
A local output with one link (built here or unpacked from CI) is counted as UNLINKED and not checked.
"""
import json, os, sys
from pathlib import Path

args = sys.argv[1:]
fix = "--fix" in args
args = [a for a in args if a != "--fix"]
build = Path(args[0] if args else ".lake/build")
to_unlink = set()
cache_dir = os.environ.get("LAKE_CACHE_DIR", "")
cache = Path(cache_dir) / "artifacts"
lib = build / "lib" / "lean"
counts = {"ok": 0, "unlinked": 0}
problems = {"SHARED": 0, "STALE": 0, "MISSING": 0}

def report(kind, msg):
    problems[kind] += 1
    if problems[kind] <= 20:
        print(f"{kind} {msg}")

for p in build.rglob("*"):
    if p.suffix in (".trace", ".hash") and p.is_file() and p.stat().st_nlink > 1:
        report("SHARED", f"{p} has {p.stat().st_nlink} hard links")
        to_unlink.add(p)

for trace in (lib.rglob("*.trace") if cache_dir else []):
    try:
        outs = json.loads(trace.read_text()).get("outputs")
    except (OSError, ValueError):
        continue
    if not isinstance(outs, dict) or "o" not in outs:
        continue  # not a module trace
    stem = str(trace)[: -len(".trace")]
    olean = outs["o"] if isinstance(outs["o"], list) else [outs["o"]]
    pairs = list(zip([".olean", ".olean.server", ".olean.private"], olean))
    if "i" in outs:
        pairs.append((".ilean", outs["i"]))
    for ext, name in pairs:
        local = Path(stem + ext)
        if not local.exists():
            continue
        ls = local.stat()
        if ls.st_nlink == 1:
            counts["unlinked"] += 1
            continue
        try:
            cs = (cache / name).stat()
        except FileNotFoundError:
            report("MISSING", f"{local}: trace names {name}, not in {cache}")
            to_unlink.add(trace)
            continue
        if (cs.st_dev, cs.st_ino) == (ls.st_dev, ls.st_ino):
            counts["ok"] += 1
        else:
            report("STALE", f"{local}: trace names {name}, local file is another inode ({ls.st_ino}, {ls.st_nlink} links)")
            to_unlink.add(trace)

if not cache_dir:
    print("check-lake-artifacts: LAKE_CACHE_DIR unset: only shared .trace/.hash files checked")
print(f"check-lake-artifacts: {counts['ok']} linked outputs match their trace, "
      f"{counts['unlinked']} unlinked (not checked); problems: "
      + ", ".join(f"{k} {v}" for k, v in problems.items()))
if fix:
    for p in to_unlink:
        p.unlink(missing_ok=True)
    print(f"check-lake-artifacts: --fix unlinked {len(to_unlink)} files; run lake build")
    sys.exit(0)
sys.exit(1 if any(problems.values()) else 0)
