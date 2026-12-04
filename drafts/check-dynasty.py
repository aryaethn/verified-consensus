#!/usr/bin/env python3
"""Typecheck the isolated draft, including with Lake's shared artifact cache.

No Lake library is added, so the certified target inventory stays unchanged.
Build the imports first; this script only queries their setup and runs Lean.
"""

import json
from pathlib import Path
import subprocess
import tempfile


def query(target):
    return json.loads(subprocess.check_output(["lake", "query", "--json", target]))


def main():
    source = Path("drafts/DynastyContract.lean")
    imports = [line.removeprefix("public import ").strip()
               for line in source.read_text().splitlines() if line.startswith("public import ")]
    artifacts = {}
    setup = None
    for module in imports:
        setup = query(f"+{module}:setup")
        artifacts.update(setup["importArts"])
        artifacts[module] = [[query(f"+{module}:olean")], []]
    setup.update(name="drafts.DynastyContract", isModule=True, importArts=artifacts)
    with tempfile.TemporaryDirectory(prefix="dynasty-contract-") as temporary:
        setup_path = Path(temporary) / "draft.setup.json"
        setup_path.write_text(json.dumps(setup))
        return subprocess.run([
            "lake", "env", "lean", str(source), "--setup", str(setup_path),
            "-DwarningAsError=true",
        ]).returncode


if __name__ == "__main__":
    raise SystemExit(main())
