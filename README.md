# life-lean

Conway's Game of Life and the Life-like rules, formalized in Lean 4 (core only, no Mathlib yet).

```
lake build                         # ~30 s
lake env lean scripts/Axioms.lean  # axiom audit of the headline theorems
```

| Module | Contents |
|---|---|
| `Life/Basic.lean` | boards `ℤ×ℤ → Bool`, Life-like rules, `step`, `evolve` |
| `Life/Locality.lean` | light cone, translation invariance |
| `Life/Finite.lean` | list-based simulator and the bridge theorem `toBoard_stepF` |
| `Life/Patterns.lean` | block, blinker, glider (moves (n,n) in 4n generations) |
| `Life/Symmetry.lean` | the 8 symmetries of the square commute with every rule |
| `Life/Front.lean` | diagonal front theorem Σ(Fᵗb) ≤ Σ(b)+⌈t/2⌉ |
| `Life/Reach.lean` | four fronts, puzzle reach bound, impossibility theorem |
| `Life/SmallBox.lean` | exact reach ⌈T/2⌉ for boxes up to 4×4 |
| `Life/Box5.lean` | reach ⌊T/2⌋+1 for boxes up to 5×5; 2×2 seeds stay put |

Plan: [docs/EXEC_PLAN.md](docs/EXEC_PLAN.md) · Decisions: [docs/DECISIONS.md](docs/DECISIONS.md)
