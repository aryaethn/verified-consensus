# Module graph baseline

Report-only measurements at `23a6ae6c`. The default target is `ConsensusLean`;
the full graph also includes tests and tools. Import depth counts edges, and a
module's downstream cone counts default-target modules that transitively import it.

| Metric | Baseline |
|---|---|
| Modules | 1,173 in Lake targets, 984 in the default target |
| Import depth | Full graph: max 98. Default target: max 95, median 33 |
| Library depth (aggregate imports expanded, library roots excluded) | Max 94 |
| Downstream cone | Max 983 (`ConsensusLean.Init`), median 115; 425 modules above 15% |
| Explicit visibility | 288 whole-file `@[expose] public section` annotations and 1 other `@[expose]` |
| Project imports in `module` files | 4,402 public, 3,339 plain, 2 meta, 16 `import all` |
| External imports in `module` files | 75 public, 24 plain, 3 meta, no `import all` or `import Mathlib`; 47 distinct external modules overall |

Regenerate the graph report from the repository root (no build):

```sh
python3 -I scripts/metrics-baseline.py --no-modules
```

Omit `--no-modules` for per-module details. Pass `--timings` with a cold
`lake build -v` log for a build profile; this baseline records only the graph.
[`check.sh` step 13](../checks.md#the-steps-of-scriptschecksh) prints the graph totals.
