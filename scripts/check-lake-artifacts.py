#!/usr/bin/env python3
"""Read-only check that the local Lake module outputs are the artifacts their traces name.

Usage: check-lake-artifacts.py [--fix] [--required-modules FILE] [BUILD_DIR] (default .lake/build).
FILE lists required module names, one per line; LAKE_CACHE_DIR names the cache.
--fix unlinks each shared .trace/.hash and the .trace of each module with a STALE or MISSING output
(names in BUILD_DIR only; the cache and the other tree keep their files), so the next `lake build`
re-fetches or rebuilds exactly those modules, then exits 0.
Fails (exit 1) on
  SHARED   a .trace or .hash file with more than one hard link: another tree's build rewrites it in place;
  STALE    a local output hard-linked into the cache, but not to the entry its trace names;
  MISSING  a local output whose trace names a cache entry that does not exist (cannot be checked),
           or an absent required module output (checked even without LAKE_CACHE_DIR).
Required modules need an .olean and every output their trace declares. Missing local outputs alone
do not invalidate a trace in --fix: Lake can restore them using that trace.
A local output with one link (built here or unpacked from CI) is counted as UNLINKED and not checked.
"""
import argparse, json, os, sys
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fix", action="store_true")
parser.add_argument("--required-modules", type=Path)
parser.add_argument("build", nargs="?", type=Path, default=Path(".lake/build"))
args = parser.parse_args()
fix, build = args.fix, args.build
required = set(args.required_modules.read_text().split()) if args.required_modules else set()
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

traces = set(lib.rglob("*.trace")) if cache_dir else set()
traces.update(lib.joinpath(*m.split(".")).with_suffix(".trace") for m in required)
for trace in sorted(traces):
    is_required = ".".join(trace.relative_to(lib).with_suffix("").parts) in required
    stem = str(trace)[: -len(".trace")]
    missing_olean = is_required and not Path(stem + ".olean").exists()
    if missing_olean:
        report("MISSING", f"{stem}.olean: required module output absent")
    try:
        outs = json.loads(trace.read_text()).get("outputs")
    except (OSError, ValueError):
        continue
    if not isinstance(outs, dict) or "o" not in outs:
        continue  # not a module trace
    olean = outs["o"] if isinstance(outs["o"], list) else [outs["o"]]
    pairs = [(Path(stem + ext), name) for ext, name in
             zip([".olean", ".olean.server", ".olean.private"], olean)]
    if "i" in outs:
        pairs.append((Path(stem + ".ilean"), outs["i"]))
    # Lake's ModuleOutputDescrs: metadata `m` is not a file; native outputs live under ir/.
    if is_required:
        for key, ext in (("rs", ".ir.sig"), ("r", ".ir"), ("c", ".c"),
                         ("b", ".bc"), ("l", ".ltar")):
            if key in outs:
                base = lib if key in ("rs", "r") else build / "ir"
                pairs.append((base / trace.relative_to(lib).with_suffix(ext), outs[key]))
    for local, name in pairs:
        if not local.exists():
            if is_required and not (missing_olean and local == Path(stem + ".olean")):
                report("MISSING", f"{local}: required trace-declared output absent")
            continue
        # Preserve the original cache-verdict scope (olean parts and ilean only).
        if not cache_dir or local.suffix in (".sig", ".ir", ".c", ".bc", ".ltar"):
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
    print("check-lake-artifacts: LAKE_CACHE_DIR unset: shared .trace/.hash and required output presence checked")
print(f"check-lake-artifacts: {counts['ok']} linked outputs match their trace, "
      f"{counts['unlinked']} unlinked (not checked); problems: "
      + ", ".join(f"{k} {v}" for k, v in problems.items()))
if fix:
    for p in to_unlink:
        p.unlink(missing_ok=True)
    print(f"check-lake-artifacts: --fix unlinked {len(to_unlink)} files; run lake build")
    sys.exit(0)
sys.exit(1 if any(problems.values()) else 0)
