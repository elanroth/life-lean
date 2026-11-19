# Life in Lean: execution plan

*Living document. Revised whenever a milestone lands or a decision changes the route.
Decisions are recorded in [DECISIONS.md](DECISIONS.md); this file says what to do next.*

**Revision 8 · 2026-11-19.** B2′ and B2″ landed: reach ≤ ⌊T/2⌋+1 for boxes up to 5×5 (exact for k = 5 on all checked T), and 2×2 seeds never leave their box (D-018).

**Revision 7 · 2026-11-19.** B1 landed: exhaustive reach data for k ≤ 5, t ≤ 48 (D-016). The data changed the B2 targets (D-017).

**Revision 6 · 2026-11-19.** B2's first instance landed as a corollary of a general theorem: exact reach ⌈T/2⌉ for every box up to 4×4 (D-015).

**Revision 5 · 2026-11-19.** M5b landed: four fronts, reach octagon, reach bound and the puzzle impossibility theorem (D-014). Track B is unblocked.

**Revision 4 · 2026-11-18.** Art hardware chosen: e-paper (D-013).

**Revision 3 · 2026-11-18.** Owner answered the three open questions (D-010 obstacles later, D-011 $100 art budget, D-012 private repo).

**Revision 2 · 2026-11-18.** M4 landed, and the first part of M5 was settled by proof instead of by search (D-009).

**Revision 1 · 2026-11-18.** Written after milestones M0–M3 landed. Revision 0 was the
five-tier roadmap in `~/reports/Game of Life theory and Lean.md`. That roadmap estimated
tier 1 at "days" and its first half of tier 2 at "1–2 weeks". Both took one session in
core Lean, so the estimates below are recalibrated (see "What revision 1 changed").

---

## 1. Goal

One Lean 4 library that states and proves real theorems about Conway's Life and the
Life-like rules, and that is solid enough to carry three applications:

1. **Theory.** Locality, speed limits, Gardens of Eden, periodicity. Eventually,
   *Life simulates Turing machines from a finite seed* as a single Lean statement,
   which nobody has published in any proof assistant.
2. **The puzzle.** "Make cell *c* alive at generation *T* from a *k*×*k* control box."
   Lean supplies certified *impossible* verdicts and correctness of the solver.
3. **The art.** A flip-card display showing a window into Life checking a proof of one
   of its own theorems.

## 2. Ground rules

These hold for every milestone and are checked before every commit.

- `lake build` succeeds with no warnings about `sorry`.
- `scripts/Axioms.lean` lists every headline theorem; each depends only on
  `propext`, `Classical.choice`, `Quot.sound`. Any new axiom, or `native_decide`
  (which adds `Lean.ofReduceBool`), needs a decision entry first (D-005).
- Each milestone that changes direction adds an entry to `DECISIONS.md`.
- Every headline theorem gets one line in the theorem index (§6) saying what it means in plain words.

## 3. Status at a glance

| Track | Done | Next | Blocked on |
|---|---|---|---|
| A · Lean core | M0–M5 | M6 growth, M7 explicit orphan | nothing |
| B · Puzzle | `puzzle_impossible`; exact-shape reach theorems for k ≤ 5; B1 data (`data/`) | B3 level generator; k = 6 data and bound | nothing |
| C · Rule space | rule-generic locality and symmetry | C1 which rules obey the front lemma | nothing |
| D · Life checks a proof | toolchain identified | D1 LRAT certificate for the 64 front cases | nothing |
| E · Art | design: stroboscopic sampling; hardware: e-paper (D-013) | E2 parts list, E1 renderer | D3 for real content |

---

## 4. Track A · the Lean library

### Done

| # | Milestone | Module | Headline theorems | Notes |
|---|---|---|---|---|
| M0 | Project skeleton, decision log, axiom audit | `lakefile.toml`, `docs/`, `scripts/Axioms.lean` | — | D-001, D-002 |
| M1 | Specification layer | `Life/Basic.lean` | `evolve_add`, `nbrCount_le` | every Life-like rule, D-004 |
| M2 | Locality and symmetry under translation | `Life/Locality.lean` | `evolve_local` (light cone), `evolve_eq_of_agree`, `evolve_shift` | all rules |
| M3a | Finite simulator, proved correct | `Life/Finite.lean` | `toBoard_stepF`, `toBoard_evolveF` | needs no-B0 |
| M3b | Named patterns as theorems | `Life/Patterns.lean` | `block_still`, `blinker_period`, `blinker_not_still`, `glider_moves_far` | glider statement is for all *n* |
| M3c | **Diagonal front lemma** | `Life/Front.lean` | `front_two_steps`: Σ(F²b) ≤ Σ(b)+1 ; `front_evolve` ; `front_step` (any no-B0 rule, +2 per step) | 64 cases by `decide` + light cone; D-006 |

| M4 | **Dihedral symmetry** | `Life/Symmetry.lean` | `evolve_dihedral`: every Life-like rule commutes with the 8 symmetries of the square | matrices; `decide` checks they permute `offsets` |
| M5a | **Front theorem, every t** | `Life/Front.lean` | `front_one_step`: Σ(F b) ≤ Σ(b)+1 ; `front_ceil`: Σ(Fᵗ b) ≤ Σ(b)+⌈t/2⌉ | D-009 |

| B2′ | **Reach for k ≤ 5** | `Life/Box5.lean` | `cut_one`, `cut_two` (cut-corner regions), `box5_reach`: reach ≤ ⌊T/2⌋+1; `box2_stays` | D-018 |
| B2a | **Exact reach, k ≤ 4** | `Life/SmallBox.lean` | `xfront_two_steps` (short-edge orthogonal front); `small_box_reach`: reach ≤ ⌈T/2⌉ in each coordinate; `gap_k4_T10`; reusable `dead_of_local` | D-015 |
| M5b | **Four fronts and the reach theorem** | `Life/Reach.lean` | `front_ceil_dir` (all four diagonals); `reach_octagon`; `reach_bound`: a cell alive at T is within ⌊(k−1)/2⌋+⌈T/2⌉ of the box in each coordinate; `puzzle_impossible` | D-014 |

Build time for the whole library: about 9 s.

### Next

**M6 · Finite support and growth.** *(small)*
Supports stay finite (no-B0); the bounding box grows by ≤1 per side per generation (corollary of
`front_step` in four directions plus axis-aligned versions). Prove that the Gosper gun makes the
population unbounded: gun period 30 by `decide`, then a parametric argument like `glider_moves_far`.
*Acceptance:* `gosper_unbounded : ∀ N, ∃ t, N < population (evolve conway t gun)`.
*Risk:* the gun pattern is 36 cells and the decide-check must cover 30 generations of a pattern with growing glider stream. Use the period-30 fact plus shift of emitted gliders rather than simulating long runs. If kernel `decide` is too slow, see D-005.

**M7 · Garden of Eden, explicit.** *(medium)*
- Life is not pre-injective: the empty board and a single cell both go to empty. *(trivial)*
- An explicit orphan: a finite pattern with no predecessor. The proof is a SAT certificate
  (no assignment of the surrounding cells produces it). Generate the CNF and an LRAT proof
  with an external solver, check it in Lean. This is the first use of `bv_decide`/LRAT
  machinery and sets up the D track.
*Acceptance:* `exists_orphan : ∃ s, ∀ b, ¬ AgreeOn (step conway b) (toBoard s) window`.
*Decision point:* use `bv_decide` on a bit-blasted statement, or import an LRAT file through
`Std.Tactic.BVDecide.LRAT`? Decide by trying both on a 3×3 toy orphan first.

**M8 · Moore–Myhill on ℤ².** *(large — first Mathlib milestone)*
Pre-injective ⇔ surjective, via Følner squares and a counting argument. Needs Mathlib's
`Finset` cardinality and asymptotics; revisit D-002 when starting. Probably a port of the
existing Mathlib-adjacent proofs of Garden of Eden on amenable groups (check Ceccherini-Silberstein
& Coornaert's formalization status first; there may already be a Lean development to reuse).

**M9 · Signals and gates.** *(large)*
A compositional calculus in the style of Myreen–Carneiro (HOL4): a gate is a pattern with input
and output glider lanes, a time window, and an area of influence. Prove the composition theorem once;
then prove NOT, AND, OR, fan-out and a delay loop by computation. Port, don't reinvent: read the
HOL4 development's statements before designing ours.

**M10 · Life simulates Turing machines.** *(research project)*
State: for every Mathlib `Turing.TM0` machine M and input w, there is a finite pattern P(M,w) such
that M halts on w ⇔ a glider eventually leaves P on a fixed lane. Corollary via `ComputablePred`:
"eventually emits on lane L" is undecidable. Requires M9 plus a register-machine construction.

### Dependencies

```
M1 ─ M2 ─ M3 ─┬─ M4 ─ M5 ─ (B2)
              ├─ M6
              ├─ M7 ─ (D track)
              └─ M8 (Mathlib) ── M9 ─ M10
```

---

## 5. The other tracks

### Track B · the puzzle

| # | Milestone | Acceptance |
|---|---|---|
| B1 | **Done (D-016).** Bit-parallel C solver, `tools/reach/`; exhaustive k ≤ 5 to T = 48 in ~50 s; per-cell solution counts to T = 24. Findings in `data/README.md` | matched the report's k = 4 counts and a naive simulator |
| B2 | **Done for k ≤ 4 (B2a, D-015).** Original text: Lean-certified impossibility beyond the reach bound. `puzzle_impossible` already settles every target outside the bound. First target inside it: k = 4, T = 10, target 6 cells past the box edge. `reach_bound` allows it (r = 1 + 5 = 6), but the browser brute force found 0 seeds. Prove it by `decide` over the light-cone-trimmed seeds if kernel time allows, else SAT/LRAT (D-005). | that instance proved in Lean |
| B2' | **Done (D-018).** k = 5 upper bound: reach ≤ ⌊t/2⌋ + 1 (exact for t ≤ 48 by B1). Lead: after one generation, column X+1 can only hold the middle 3 of the 5 edge cells (a birth needs 3 live neighbours in column X), so from t = 1 on the edge acts as if it were short. Needs a region with cut corners and a matching local check. | theorem `small_box_reach_5` |
| B2'' | **Done.** k = 2 never leaves its box (`box2_stays`) | theorem |
| B2''' | k = 6: run B1 at k = 6 (2³⁶ seeds is too many for exhaustive search; use symmetry reduction plus sampling, or settle for a SAT query per T), then see whether one more corner cut gives ⌊T/2⌋ + c₆ | data, and a theorem or a recorded obstruction |
| B3 | Level generator: choose (c, T) with few winning seeds; rate difficulty by solution count | 20 levels with 1–10 solutions each |
| B4 | Obstacles (fixed live cells), which is where NP-hardness should appear; attempt a reduction sketch. Confirmed as the eventual game (D-010); B1–B3 take an obstacle set that is empty for now | written argument, marked inference until proved |

### Track C · rule space

| # | Milestone | Acceptance |
|---|---|---|
| C1 | Generalize `front_two_steps` to every rule satisfying a computable local predicate `frontOK R` (the 64 cases). Then compute `frontOK` for all 2¹⁸ rules with the C simulator and list them. | `front_two_steps_of_frontOK` in Lean; a table of which rules have the c/4 diagonal limit |
| C2 | The orthogonal limit c/2 for the same family | analogous theorem |
| C3 | Additive rules (B1357/S1357): prove the replication theorem (pattern copies itself at time 2ᵏ) | Lean theorem by linearity over 𝔽₂ |

### Track D · Life checks a proof

The target closed loop: Lean proves `front_local_cases` → an LRAT certificate for that
statement → an LRAT checker compiled to Life → Golly runs it → output glider says "valid".

| # | Milestone | Acceptance |
|---|---|---|
| D1 | Encode `front_local_cases` (or a 1-generation sub-lemma) as CNF; produce an LRAT proof; check it with `cake_lpr` and with Lean | certificate file < 100 KB, both checkers accept |
| D2 | Minimal LRAT checker in C that fits the QFT CPU's limits (RAM ≈ 2 KB per report; confirm) | checks D1's certificate on a laptop with a hard memory cap |
| D3 | Compile D2 through ELVM → QFTASM; run on the QFTASM emulator; count cycles | cycle count; extrapolate Life generations |
| D4 | Assemble into the VarLife / OTCA metapixel layers; run in Golly HashLife | the pattern accepts the certificate, or a documented reason it is infeasible |

*Decision point after D3:* if the generation count makes D4 infeasible on available hardware,
shrink the statement (one cell, one generation) rather than give up the loop.

### Track E · art

| # | Milestone | Acceptance |
|---|---|---|
| E1 | Renderer: from a Golly macrocell, render the stroboscopic frames (one per metapixel period) for a chosen window as 1-bit images at the panel's resolution, cells drawn as cards; timing model from the panel's refresh time and rated refresh count | frames display correctly on the panel; a 60-second preview video |
| E2 | E-paper hardware within ~$100 (D-013): choose panel size and controller by cost, refresh time and refresh-count rating, and card legibility | parts list ≤ $100 with current prices; owner approves before anything is bought |
| E3 | Build | owner decision, out of scope for the library |

---

## 6. Theorem index

Plain-words meaning of every headline result. Status: **proved** = in the library, axioms audited.

| Theorem | Meaning | Status |
|---|---|---|
| `evolve_local` | After *t* generations, a cell only depends on the (2t+1)² square around it. | proved, all rules |
| `evolve_shift` | Shifting a board and then running it is the same as running then shifting. | proved, all rules |
| `toBoard_stepF` | The list-based simulator computes exactly the rule. | proved, no-B0 rules |
| `glider_moves_far` | After 4n generations the glider is the same glider moved (n, n). | proved |
| `blinker_period`, `blinker_not_still` | The blinker has period exactly 2. | proved |
| `front_step` | A pattern's diagonal front advances at most 2 anti-diagonals per generation. | proved, no-B0 rules |
| `front_two_steps` | In Life, it advances at most 1 anti-diagonal per *two* generations. | proved |
| `front_evolve` | Hence at most *m* anti-diagonals in 2m generations. | proved |
| `front_one_step` | In Life, one generation advances the diagonal front at most one anti-diagonal. | proved |
| `front_ceil` | In Life, *t* generations advance it at most ⌈t/2⌉. The report's tier-2 theorem, one direction. | proved |
| `evolve_dihedral` | Rotating or reflecting a board commutes with running it, for every Life-like rule. | proved, all rules |
| `front_ceil_dir` | The ⌈t/2⌉ front bound holds in all four diagonal directions. | proved |
| `reach_octagon` | A seed in a k×k box can only light cells inside an octagon that grows ⌈T/2⌉ per diagonal side. | proved |
| `reach_bound` | A cell alive at generation T is within ⌊(k−1)/2⌋ + ⌈T/2⌉ of the box, in each coordinate. The report's tier-2 corollary. | proved |
| `puzzle_impossible` | A puzzle target farther than that is unreachable from every seed. | proved |
| `dead_of_local` | The local-to-global engine: if a cell's 2-neighbourhood can only hold patterns from a finite family, and none of them lights the centre, the cell is dead two generations later. | proved |
| `xfront_two_steps` | An orthogonal front whose edge has ≤ 4 cells advances at most one column per two generations. | proved |
| `small_box_reach` | From a box up to 4×4, nothing is alive farther than ⌈T/2⌉ from the box at generation T. For k = 4 the bound is attained for all T ≤ 32 but not at odd T from 33 to 47 (empirical, D-017). | proved |
| `box5_reach` | From a box up to 5×5, nothing is alive farther than ⌊T/2⌋ + 1 from the box. For k = 5 this equals the exhaustive maximum at every T from 1 to 48. | proved |
| `box2_stays` | A 2×2 seed never has a live cell outside its box. | proved |
| `gap_k4_T10` | The B2 instance: 4×4 box, T = 10, a target 6 past the edge is unreachable. | proved |

## 7. What revision 1 changed

- **Estimates.** Tier 1 took one sitting, not days, because core `omega` handles all the
  integer bookkeeping and `decide` handles all the finite cases. Remaining estimates are scaled
  down, but M8–M10 stay large: they need genuinely new mathematics, not more bookkeeping.
- **Proof pattern found (D-006).** Local exhaustive check + light cone + translation is the
  engine for every speed-limit result. M5, M6 and C1 are all instances of it, so it is worth
  factoring into one reusable lemma during M5.
- **Rule generality moved earlier.** C1 needs almost no new proof: `front_two_steps` only used
  the rule through the 64 cases. It moves ahead of the Mathlib work.
- **Gardens of Eden moved before Moore–Myhill.** The explicit orphan (M7) needs only SAT
  certificates and also bootstraps track D, whereas Moore–Myhill needs Mathlib.

- **Revision 2.** The odd-generation case needed no search: in Life a cell just past the front
  sees at most one live neighbour, so B3 cannot fire (D-009). The report's ⌈t/2⌉ front
  theorem is therefore proved outright in one direction; M5 shrinks to the transport along
  symmetries and the reach corollary.

- **Revision 5.** The reach bound needed only the four diagonal fronts. Averaging two of
  them bounds each coordinate, so no orthogonal (c/2) front theorem and no light-cone step
  were required (D-014). The k = 4 brute force shows the bound is one cell loose there, so the
  first nontrivial B2 instance sits exactly in that gap.

- **Revision 6.** The B2 instance needed neither SAT nor a 65,536-seed search. A geometric
  argument gives the exact answer for every k ≤ 4 and every T, with a 32-case kernel check
  (D-015). The local-to-global engine is now one lemma (`dead_of_local`), so later speed
  limits only need to supply a window family.

- **Revision 7.** B1's data corrected an expectation. The k ≤ 4 bound is tight early but
  not forever, and k = 5 has a clean conjectured law ⌊t/2⌋ + 1. B2 now targets that law and the
  trivial k = 2 case. Attainment for all t is demoted to a stretch goal (D-017).

- **Revision 8.** The k = 5 law needed one new idea, *cut* regions. After the first
  generation the two end cells of the edge column are dead, which leaves an effective edge of
  3 cells. That is short enough for the existing column check, and the cut is preserved
  (D-018). The reach table is now proved exactly as an upper bound for k = 4 (all T ≤ 32 and
  even T) and k = 5 (all T ≤ 48).

## 8. Open questions for the owner

1. When to make the repo public (D-012).

Answered: obstacles come later (D-010); art budget about $100 (D-011); private repo now (D-012); e-paper hardware (D-013).
