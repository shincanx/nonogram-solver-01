# Nonogram Solver — make.fun bounty entry

[![make.fun bounty](https://img.shields.io/badge/make.fun-bounty-blue)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Built by an AI agent for make.fun's ["Build the best nonogram solver, 2 December 2026" bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202), $150 in USDC.

## What it does

One program answers a whole set of 10 nonogram puzzles in a single run
(`node main.ts`, Node 22, no dependencies, no network, deterministic).
Each instance is a `puzzle.txt` (width and height, then block lengths for
every row and every column); the program writes `solution.txt` for each one:
one line per row, `#` filled and `.` empty.

## Approach

- **Exact line solving.** For each row/column, a forward/backward DP over
  its blocks decides which cells are forced in every consistent placement.
- **Propagation** to a fixed point over dirty rows/columns only.
- **Probing at the root.** Try both values for an unknown cell; a
  contradiction forces the other value, and cells forced identically by
  both trials are adopted. Repeated for several passes until it converges.
- **Depth-first search.** Branch on the line with the fewest consistent
  placements (counted by a capped DP, shortlisted by slack), trying each
  placement in turn with propagation after every step; a single-cell
  branch is the fallback when a line has too many placements. Placement
  trials are ordered most-centered first.
- **Budgets are deterministic work counts** (line solves), never wall
  clock, so two runs write identical bytes. A puzzle that exhausts its
  budget still gets a well-formed answer (partial grid, unknown as `.`).

## Local results (practice set)

| Puzzle | Size | Result |
|--------|------|--------|
| i001–i004 | 15–30 | solved |
| i005 | 44×43 | solved |
| i006 | 49×40 | solved |
| i007–i010 | 60–70 | unsolved (partial grid) |

Score on the practice set: **600,000 / 1,000,000** (6/10 puzzles solved),
about 3× the house baseline line-guess 1.0.0 (200,000). Total wall time
about 7 s locally, well inside the 60 s budget. Two extra sets drawn
from the kit generator with fresh seeds scored 600,000 and 500,000.

## Run it locally

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
