# Reach data (track B1)

Produced by `tools/reach/reach.c`. Build and run:

```
clang -O3 -o tools/reach/reach tools/reach/reach.c
tools/reach/reach 5 48            # table to stdout, ~50 s on 10 cores
tools/reach/reach 4 24 --check    # also cross-checks every cell count against a naive simulator
```

Every seed in the k×k box (all 2^(k²)) is run on the infinite plane. A 64×64 window with
dead cells outside is exact by the Lean theorem `reach_bound`, and the program checks at
run time that the margin beyond the bound stays dead (it always has).

| File | Contents |
|---|---|
| `reach_k{k}_T48.txt` | per generation t ≤ 48: max reach, proved bound, number of seeds attaining it, smallest witness seed |
| `reach_k{k}_T24.json` | t ≤ 24: distance histogram, witnesses, and for every cell the number of seeds that light it (the puzzle's solution counts) |

Seed encoding: bit `i*k + j` is the cell (x = j, y = i), with y growing downward.

## Maximum reach beyond the box (empirical, exhaustive, t ≤ 48)

"Reach" is the largest Chebyshev distance from the box of any live cell at generation t.

| k | observed max reach | proved upper bound |
|---|---|---|
| 1 | dies at t = 1 | — |
| 2 | 0 for all t (nothing leaves the box) | ⌈t/2⌉ |
| 3 | ⌈t/2⌉ up to t = 16; below it afterwards, ⌊t/2⌋ − 2 at t = 48; not monotone (8 at t = 17, 7 at t = 18) | ⌈t/2⌉ (`small_box_reach`) |
| 4 | ⌈t/2⌉ for all t ≤ 32 and all even t ≤ 48; ⌊t/2⌋ at odd t from 33 to 47 | ⌈t/2⌉ (`small_box_reach`) |
| 5 | ⌊t/2⌋ + 1 for every 1 ≤ t ≤ 48 | ⌊t/2⌋ + 1 (`box5_reach`), so the bound is exact here |

Selected witnesses:
- **k = 5, seed 80287** (`#####/..##./.###./.#...`) keeps reach exactly ⌊t/2⌋ + 1 out to
  t = 300 (checked with a separate Python simulator). From generation 4 it is a single
  middle-weight spaceship (MWSS) with no debris. A plain LWSS placed anywhere in the box only
  reaches ⌈t/2⌉, so the MWSS predecessor is what makes `box5_reach` tight.
- **k = 4, seed 407** (`###./#..#/#...`) attains the maximum for t = 9–16, then stalls.
  Seed 7147 attains it for t = 32–48, then collapses to reach 15 by t = 100. Whether any
  4×4 seed keeps ⌊t/2⌋ forever is open.

Validation: k = 4 counts of attaining seeds at odd t = 1…15 (36240, 7582, 686, 376, 288,
224, 180, 148) match the original independent brute force (`~/reports/Game of Life theory and
Lean.md`), and `--check` agrees with a naive byte-grid simulator on every cell count for k ≤ 4.
