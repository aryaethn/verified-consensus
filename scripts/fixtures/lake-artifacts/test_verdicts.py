#!/usr/bin/env python3
"""Exercise the artifact-check CLI against private cache/build/other-tree fixtures."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[2] / "check-lake-artifacts.py"
OUTPUTS = {"o": ["new.olean", "new.olean.server", "new.olean.private"], "i": "new.ilean"}
EXTENSIONS = (".olean", ".olean.server", ".olean.private", ".ilean")


class ArtifactVerdicts(unittest.TestCase):
    def test_verdicts_and_local_only_repair(self):
        for kind in ("SHARED", "STALE", "MISSING", "clean"):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build, cache, other = (root / n for n in ("build", "cache", "other"))
                lib = build / "lib/lean"
                artifacts = cache / "artifacts"
                for d in (lib, artifacts, other):
                    d.mkdir(parents=True)
                trace = lib / "Probe.trace"
                trace.write_text(json.dumps({"outputs": OUTPUTS}))
                hashfile = lib / "Probe.olean.hash"
                hashfile.write_text("new hash\n")
                if kind == "SHARED":
                    os.link(trace, other / trace.name)
                    os.link(hashfile, other / hashfile.name)
                for ext in EXTENSIONS:
                    expected = artifacts / ("new" + ext)
                    if kind != "MISSING":
                        expected.write_text("current " + ext)
                    source = expected
                    if kind in ("STALE", "MISSING"):
                        source = artifacts / ("old" + ext)
                        # Same bytes deliberately: this detector checks inode identity, not contents.
                        source.write_text("current " + ext)
                    os.link(source, lib / ("Probe" + ext))
                preserved = {p: p.read_bytes() for d in (artifacts, other) for p in d.iterdir()}
                local_outputs = {p: (p.stat().st_ino, p.read_bytes())
                                 for p in lib.iterdir() if p.suffix != ".trace" and p != hashfile}
                env = dict(os.environ, LAKE_CACHE_DIR=str(cache))

                def run(*args):
                    return subprocess.run(["python3", "-I", str(TOOL), *args, str(build)],
                                          env=env, text=True, capture_output=True)

                checked = run()
                self.assertEqual(checked.returncode, 0 if kind == "clean" else 1, checked.stderr)
                findings = [line.split()[0] for line in checked.stdout.splitlines()
                            if line.startswith(("SHARED ", "STALE ", "MISSING "))]
                expected_count = 0 if kind == "clean" else 2 if kind == "SHARED" else 4
                self.assertEqual(findings, [kind] * expected_count, checked.stdout)
                self.assertTrue(trace.exists(), "plain check must not remove traces")
                fixed = run("--fix")
                self.assertEqual(fixed.returncode, 0, fixed.stderr)
                self.assertEqual(trace.exists(), kind == "clean")
                self.assertEqual(hashfile.exists(), kind != "SHARED")
                for p, contents in preserved.items():
                    self.assertEqual(p.read_bytes(), contents, str(p))
                for p, (inode, contents) in local_outputs.items():
                    self.assertEqual((p.stat().st_ino, p.read_bytes()), (inode, contents))
                self.assertEqual(run().returncode, 0)
                self.assertIn("--fix unlinked 0 files", run("--fix").stdout)

    def test_unlinked_and_absent_outputs_and_unset_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lib = root / "build/lib/lean"
            lib.mkdir(parents=True)
            trace = lib / "Probe.trace"
            # Scalar olean descriptors also occur; missing local outputs are not a stale build.
            trace.write_text(json.dumps({"outputs": {"o": "absent.olean", "i": "absent.ilean"}}))
            (lib / "Probe.olean").write_text("unlinked local output")
            env = dict(os.environ, LAKE_CACHE_DIR=str(root / "cache"))
            checked = subprocess.run(["python3", "-I", str(TOOL), str(root / "build")],
                                     env=env, text=True, capture_output=True)
            self.assertEqual(checked.returncode, 0, checked.stderr)
            self.assertIn("1 unlinked (not checked)", checked.stdout)
            del env["LAKE_CACHE_DIR"]
            os.link(trace, root / "other.trace")
            checked = subprocess.run(["python3", "-I", str(TOOL), str(root / "build")],
                                     env=env, text=True, capture_output=True)
            self.assertEqual(checked.returncode, 1, checked.stderr)
            self.assertIn("SHARED ", checked.stdout)
            self.assertIn("LAKE_CACHE_DIR unset", checked.stdout)


if __name__ == "__main__":
    unittest.main()
