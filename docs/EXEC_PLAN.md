# Life in Lean: execution plan

*Living document. Revised whenever a milestone lands or a decision changes the route.
Decisions are recorded in [DECISIONS.md](DECISIONS.md); this file says what to do next.*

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
| A · Lean core | M0–M4, M5a | M5b four fronts and reach theorem | nothing |
| B · Puzzle | browser prototype (artifact) | B1 fast solver, B2 Lean impossibility certificates | M5 |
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

Build time for the whole library: about 8 s.

### Next

**M5b · Four fronts and the puzzle reach theorem.** *(medium)*
- Transport `front_ceil` along the reflections in `dihedral` to get all four diagonal fronts
  (x+y, x−y, −x+y, −x−y). Needs: `DeadBeyond (m.pull b)` rewritten as a half-plane
  condition on `b` for each of the 4 relevant matrices, by `omega`.
- **Reach theorem.** For a seed inside the box `[0,k−1]²` and a dead background: if the target
  `c` is alive at generation `T`, then `c` lies inside the octagon cut out by the four fronts
  and the light cone. Derive the report's bound `d ≤ ⌈T/2⌉ + ⌊(k−1)/2⌋` as a corollary.
*Acceptance:* `reach_bound` stated over `Board`, no hypotheses beyond the seed's location.
*Risk:* the report's bound uses Chebyshev distance from the box, and the octagon has to be
converted to that. Do the conversion as pure `omega` arithmetic in its own lemma.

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
| B1 | Bit-parallel C solver: exhaustive *k* = 5 (2²⁵ seeds) up to T = 16, and the reach table for *k* ≤ 5 | table matches the k ≤ 4 values already in the report; runs in < 10 min |
| B2 | Lean-certified impossibility: for a given (n, k, c, T), "no seed works" proved by `reach_bound` when it applies, else by SAT/LRAT on the light-cone-trimmed encoding | one nontrivial impossible instance (not ruled out by `reach_bound` alone) proved in Lean |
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

## 8. Open questions for the owner

1. When to make the repo public (D-012).

Answered: obstacles come later (D-010); art budget about $100 (D-011); private repo now (D-012); e-paper hardware (D-013).
