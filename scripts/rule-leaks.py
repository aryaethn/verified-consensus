#!/usr/bin/env python3
"""Report Goldilocks rule-body and Specific import dependencies without running Lean."""

import argparse
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import re
import sys
import tomllib


SCRIPTS = Path(__file__).resolve().parent
LIBRARIES = ("ConsensusLean", "ConsensusLeanTest")
ATOM = r"(?:[^\W\d][\w'!?]*|«[^»\n]+»)"
NAME = ATOM + rf"(?:\.{ATOM})*"
HEADER = re.compile(rf"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?({NAME})")
NOISE = re.compile(r'/-|--[^\n]*|«[^»\n]*»|"(?:\\.|[^"\\])*"|' r"(?<![\w'])'(?:\\.|[^'\n\\])'")
COMMENT = re.compile(r"/-|-/")
EVENT = re.compile(
    r"«[^»\n]*»|(?P<command>^[^\W\d][\w']*)|"
    r"(?<![\w.'`«])(?P<tactic>unfold|delta|simp_all|simp_rw|simp|simpa|dsimp|rw|rwa)"
    r"[!?]*(?![\w.'!?»])",
    re.M,
)
IDENT = re.compile(rf"\s*({NAME})")
EQUATION = re.compile(r"\.(?:eq_def|eq_\d+)\Z")
OPEN = re.compile(rf"[ \t]+({NAME})(?:[ \t]*(\())?")
OPTIONS = re.compile(rf"\s*(?:only\b|[+-]{ATOM}|(\()\s*{ATOM}\s*:=)")
LIST_START = re.compile(r"\s*\[")
DELIMITER = re.compile(r"«[^»\n]*»|[()\[\]{}⟨⟩,]")
CLOSE = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
ENTRY = re.compile(rf"\s*(?:[↓↑←@(]\s*|<-\s*)*({NAME})")
# Frame's distinctive named field in `{ ... }`, `{ ... with ... }`, or a `where` body.
FRAME_FIELD = re.compile(r"(?:^|[{,]|\bwith\b)\s*viableHeads\s*:=", re.M)


def strip_comments(source):
    """Blank comments and literals at the same offsets, leaving quoted identifiers intact."""
    parts, pos = [], 0
    while match := NOISE.search(source, pos):
        start, end = match.span()
        parts.append(source[pos:start])
        if match[0] == "/-":
            depth = 1
            for token in COMMENT.finditer(source, end):
                depth += 1 if token[0] == "/-" else -1
                if depth == 0:
                    end = token.end()
                    break
            else:
                end = len(source)
        parts.append(source[start:end] if match[0].startswith("«") else
                     re.sub(r"[^\n]", " ", source[start:end]))
        pos = end
    return "".join(parts) + source[pos:]


def imports(code):
    opening = re.match(r"\s*(?:module\b\s*)?(?:prelude\b\s*)?", code)
    pos = opening.end()
    while match := HEADER.match(code, pos):
        yield match[1]
        pos = match.end()


def list_args(code, start):
    """Yield top-level list item spans, not commas in arguments to a rewrite lemma."""
    stack = [CLOSE[code[start]]]
    pos = start + 1
    for token in DELIMITER.finditer(code, pos):
        if token[0] in CLOSE:
            stack.append(CLOSE[token[0]])
        elif token[0] == stack[-1]:
            stack.pop()
            if not stack:
                yield pos, token.start()
                return
        elif token[0] == "," and len(stack) == 1:
            yield pos, token.start()
            pos = token.end()


def tactic_args(code, match):
    pos = match.end()
    if match["tactic"] in ("unfold", "delta"):
        column = match.start() - code.rfind("\n", 0, match.start())
        while arg := IDENT.match(code, pos):
            # Lean's continuation identifiers must be indented past the tactic.
            start = arg.start(1)
            newline = code.rfind("\n", pos, start)
            if arg[1] == "at" or (newline >= 0 and start - newline <= column):
                break
            yield arg
            pos = arg.end()
    else:
        while option := OPTIONS.match(code, pos):
            pos = option.end()
            if option[1]:
                for _, end in list_args(code, option.start(1)):
                    pos = end + 1
        opening = LIST_START.match(code, pos)
        if opening:
            for lo, hi in list_args(code, opening.end() - 1):
                if arg := ENTRY.match(code, lo, hi):
                    yield arg


def prefixes(namespace):
    parts = namespace.split(".") if namespace else []
    return [".".join(parts[:i]) for i in range(len(parts), -1, -1)]


def qualify(prefix, name):
    return f"{prefix}.{name}" if prefix else name


def name_uses(code, known):
    """Resolve the ordinary namespace/open cases; surface unresolved homonyms, not guesses."""
    namespaces = {prefix for name in known for prefix in prefixes(name.rpartition(".")[0])}
    by_tail = defaultdict(set)
    for name in known:
        by_tail[name.rsplit(".", 1)[-1]].add(name)
    namespace, opened, stack = "", [], []
    local_opens, local_pending = [], False
    for event in EVENT.finditer(code):
        pos = event.end()
        command = event["command"]
        if command:
            if local_opens and not local_pending:
                local_opens.clear()
            if command != "open":
                local_pending = False
        if command in ("namespace", "section", "mutual") or (
            command in ("public", "private", "noncomputable") and re.match(r"[ \t]+section\b", code[pos:])
        ):
            stack.append((namespace, opened.copy()))
            if command == "namespace" and (arg := OPEN.match(code, pos)):
                namespace = qualify(namespace, arg[1])
        elif command == "end" and stack:
            namespace, opened = stack.pop()
        elif command == "open":
            added = []
            while arg := OPEN.match(code, pos):
                word, paren = arg.groups()
                if word == "in":
                    local_opens.extend(added)
                    local_pending = True
                    break
                if word in {"scoped", "hiding", "renaming"}:
                    break
                pos = arg.end()
                selected = None
                if paren:
                    end = code.find(")", pos)
                    if end == -1:
                        break
                    selected = set(IDENT.findall(code, pos, end))
                    pos = end + 1
                for prefix in prefixes(namespace):
                    target = qualify(prefix, word)
                    if target in namespaces:
                        added.append((target, selected))
                        break
            else:
                opened.extend(added)
        elif event["tactic"]:
            for arg in tactic_args(code, event):
                name = EQUATION.sub("", arg[1])
                absolute = name.startswith("_root_.")
                name = name.removeprefix("_root_.")
                candidates = by_tail.get(name.rsplit(".", 1)[-1])
                if not candidates:
                    continue
                resolved = set()
                for prefix in [""] if absolute else prefixes(namespace):
                    if (target := qualify(prefix, name)) in candidates:
                        resolved.add(target)
                        break
                if not resolved and not absolute:
                    resolved = {qualify(ns, name) for ns, selected in opened + local_opens
                                if (selected is None or name in selected) and qualify(ns, name) in candidates}
                if not resolved and not absolute:
                    # Unqualified homonyms without lexical evidence are ambiguous. A unique
                    # qualified suffix is useful even in contexts we do not model (e.g. aliases).
                    resolved = {target for target in candidates if target.endswith("." + name)}
                if resolved:
                    yield name, arg.start(1), resolved


def report(root, config):
    base = Path(config["base"])
    rules = config["rules"]
    by_name = {rule["name"]: label for label, rule in rules.items() if not rule.get("construction")}
    constructors = {label: re.compile(rf"(?<![\w.']){re.escape(rule['name'])}(?![\w'])|"
                                      rf"(?<![\w.']){re.escape(rule['name'].split('.')[-2])}\.mk(?![\w'])")
                    for label, rule in rules.items() if rule.get("construction")}
    known = set(by_name) | set(config.get("names", {}).get("other", []))
    parts = {label: {library: {"unfolds": [], "specific_imports": [], "ambiguous": []}
                     for library in LIBRARIES} for label in rules}
    for label in constructors:
        for part in parts[label].values():
            part["constructions"] = []
    sources = {}
    for library in LIBRARIES:
        for file in sorted([root / f"{library}.lean", *(root / library).rglob("*.lean")]):
            if file.is_file():
                path = file.relative_to(root).as_posix()
                sources[path] = library, strip_comments(file.read_text())
    # Review tests can reach the library through Solution, which is not itself counted.
    if (solution := root / "Solution.lean").is_file():
        sources[solution.name] = None, strip_comments(solution.read_text())

    owners, specific = {}, {}
    for label, rule in rules.items():
        files = {(base / p).as_posix() for p in [rule["spec"], *rule.get("owners", [])]}
        if contract := rule.get("contract"):
            stem = (base / contract).as_posix()
            files.add(stem + ".lean")
            files.update(path for path in sources if path.startswith(stem + "/"))
            specific[label] = stem + "/Specific.lean"
        owners[label] = files

    imported_by = defaultdict(set)
    for path, (library, code) in sources.items():
        for dep in imports(code):
            imported_by[dep.replace(".", "/") + ".lean"].add(path)
        if library is None or path == library + ".lean":  # generated aggregate, not a consumer
            continue
        hits = set()
        for name, offset, candidates in name_uses(code, known):
            for candidate in candidates:
                label = by_name.get(candidate)
                if label is None or path in owners[label]:
                    continue
                if len(candidates) == 1:
                    hits.add(label)
                else:
                    parts[label][library]["ambiguous"].append({
                        "file": path, "line": code.count("\n", 0, offset) + 1,
                        "name": name, "candidates": sorted(candidates),
                    })
        for label in hits:
            parts[label][library]["unfolds"].append(path)
        for label, constructor in constructors.items():
            part = parts[label][library]
            if path not in owners[label] and (constructor.search(code) or FRAME_FIELD.search(code)):
                part["constructions"].append(path)

    for label, target in specific.items():
        if target not in sources:
            continue
        pending = [target]
        seen = set(owners[label])
        while pending:
            for path in sorted(imported_by[pending.pop()] - seen):
                seen.add(path)
                pending.append(path)
                library, _ = sources[path]
                # The citation index imports the library root to resolve names, not to prove a test.
                if library is not None and path not in (library + ".lean", "ConsensusLeanTest/Index.lean"):
                    parts[label][library]["specific_imports"].append(path)
        for library in LIBRARIES:
            parts[label][library]["specific_imports"].sort()
    return parts


def counts(part):
    return (len(part.get("constructions", part["unfolds"])), len(part["specific_imports"]),
            len({hit["file"] for hit in part["ambiguous"]}))


def table(results):
    width = max(map(len, results))
    print("Modules outside the rule's owners (unfolds / Specific imports / ambiguous files)")
    print(f"{'Rule':<{width}}  {'ConsensusLean':>18}  {'ConsensusLeanTest':>18}")
    for label, parts in results.items():
        lib, test = (" / ".join(map(str, counts(parts[library]))) for library in LIBRARIES)
        print(f"{label:<{width}}  {lib:>18}  {test:>18}")


def list_files(results, label):
    for library, part in results[label].items():
        print(f"{label} — {library}")
        for heading in ("constructions" if "constructions" in part else "unfolds", "specific_imports", "ambiguous"):
            print(f"  {heading}:")
            for hit in part[heading]:
                if heading == "ambiguous":
                    hit = f"{hit['file']}:{hit['line']}: {hit['name']} → {', '.join(hit['candidates'])}"
                print(f"    {hit}")


def selftest():
    fixture = SCRIPTS / "fixtures/rule-leaks"
    config = tomllib.loads((fixture / "rules.toml").read_text())
    actual = report(fixture, config)
    expected = json.loads((fixture / "expected.json").read_text())
    if actual != expected:
        print("rule-leaks self-test: unexpected file verdicts", file=sys.stderr)
        print(json.dumps(actual, indent=2), file=sys.stderr)
        return 1
    with redirect_stdout(StringIO()) as output:
        table(actual)
    labels = [line.split()[0] for line in output.getvalue().splitlines()[2:]]
    if labels != list(expected):
        print(f"rule-leaks self-test: expected one table row per rule, got {labels}", file=sys.stderr)
        return 1
    print("rule-leaks self-test: PASS (exact file verdicts and unique table labels)")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=SCRIPTS.parent, help="source tree to scan")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="emit structured file verdicts")
    mode.add_argument("--list", metavar="RULE", help="list files for one rule")
    mode.add_argument("--selftest", action="store_true", help="check the fixture verdicts")
    args = parser.parse_args()
    if args.selftest:
        return selftest()
    if not args.root.is_dir():
        parser.error(f"not a source directory: {args.root}")
    config = tomllib.loads((SCRIPTS / "rule-contracts.toml").read_text())
    if args.list is not None and args.list not in config["rules"]:
        parser.error(f"unknown rule {args.list}; choose from {', '.join(config['rules'])}")
    results = report(args.root, config)
    if args.json:
        print(json.dumps(results, indent=2))
    elif args.list:
        list_files(results, args.list)
    else:
        table(results)
        if "Frame.construction" in results:
            print("Frame.construction counts Frame.mk and named viableHeads assignments, not anonymous constructors.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
