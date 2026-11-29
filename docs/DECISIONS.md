# Decision log

One entry per decision, newest last. Each says what was decided, why, what was
rejected, and what would make us revisit it. Entries are never edited after the
fact except to add a "Superseded by" line.

---

## D-001 · Project home and toolchain
**Date:** 2026-11-18 · **Status:** accepted

- Repo lives at `~/code/life-lean`, beside the other Lean work in `~/code`.
- Pinned to `leanprover/lean4:v4.36.0`, the newest stable toolchain already installed.

**Why.** No download needed; the scratch file `Life.lean` was already checked on 4.36.0.

**Revisit if** Mathlib is added (D-002) and its current release wants a different toolchain.

---

## D-002 · Core Lean only, no Mathlib, for the first tiers
**Date:** 2026-11-18 · **Status:** accepted

Tiers 1–2 (the rule, the finite simulator, locality, the front lemma, the reach
bound) use only Lean core: `Int`, `List`, `decide`, `omega`, `simp`.

**Why.**
- None of these proofs needs analysis or algebra beyond linear integer arithmetic, which `omega` decides.
- Fast builds (seconds, not a multi-GB cache) keep the build-check loop tight.
- `decide` on concrete patterns runs in the kernel, so finite facts are trusted without `native_decide`.

**Rejected.** Mathlib from day one. It is attractive for `Finset`, `Set`, `ℤ²` metrics, and
`Turing.TM0`, but would slow the loop and pin the toolchain to Mathlib's.

**Revisit at** Tier 3 (simulating Mathlib's `Turing` machines). That is the first place
Mathlib is needed, and the plan treats adding it as its own milestone.

---

## D-003 · Two layers: a specification and a computable simulator
**Date:** 2026-11-18 · **Status:** accepted

- **Spec layer.** A board is `Int × Int → Bool`, and one step of a Life-like rule is a
  function on boards. Theorems are stated here.
- **Finite layer.** A pattern is a `List (Int × Int)` of live cells, and `stepF` computes
  the next pattern. Concrete facts (the glider moves) are checked here by `decide`.
- **Bridge.** One theorem, `toBoard (stepF R s) = step R (toBoard s)`, connects the two.
  It needs the hypothesis that the rule has no birth on 0 neighbours (no B0); see D-004.

**Why.** Statements about all of ℤ² must quantify over arbitrary (infinite) boards. The
kernel can only *compute* with finite data. The bridge lets each fact live in the layer where
it is easiest and still be usable in the other.

**Rejected.**
- A single `Finset`-based board (needs Mathlib, and can't express the infinite configurations in the Garden-of-Eden material).
- A torus. That changes the dynamics, and the puzzle uses a dead boundary.

---

## D-004 · Rules are general Life-like rules; B0 is excluded where it matters
**Date:** 2026-11-18 · **Status:** accepted

`Rule` holds a birth predicate and a survival predicate on neighbour counts, so every
B/S rule is expressible. Locality and translation invariance are proved for *all* rules.
Results about finite patterns carry a hypothesis `R.birth 0 = false`.

**Why.** Rule-variant work (rule space, Eppstein's classes) wants statements quantified over
rules. B0 rules turn a finite pattern into an infinite one in one step, so finite-layer
results are false for them, not merely unproved.

---

## D-005 · Kernel `decide` only; `native_decide` needs its own decision
**Date:** 2026-11-18 · **Status:** accepted

Finite facts are proved by `decide`, which the kernel evaluates. `native_decide` is not
used, because it adds the axiom `Lean.ofReduceBool` and trusts the compiler.
`scripts/Axioms.lean` prints the axioms of every headline theorem; the allowed set is
`propext`, `Classical.choice`, `Quot.sound`.

**Why.** The project's selling point is that its facts are kernel-checked. So far every
finite check runs in under 6 s with `decide` (the 64-case front check included).

**Revisit when** a check is too slow for the kernel (likely candidates: the Gosper gun in M6,
SAT-sized orphans in M7). The first alternative to try is `bv_decide`, whose LRAT certificate
is checked by kernel-verified code; `native_decide` is the last resort, and each use
would be listed in the axiom audit.

---

## D-006 · Speed limits are proved local-to-global
**Date:** 2026-11-18 · **Status:** accepted

Pattern used for `front_two_steps`, to be reused for every speed-limit result:
1. State the global property as "dead beyond a half-plane" (`DeadBeyond`).
2. Fix a cell `p` beyond the claimed new front. By the light cone, its value after `t`
   steps depends only on the `(2t+1)²` window around `p`.
3. Replace the board by the finite pattern of its live cells in that window
   (`filter` over a fixed list), translated to the origin. `filter_mem_subsets` shows
   it is one of finitely many cases.
4. Check all cases with `decide` on the finite simulator and transport back with the
   bridge theorem.

**Rejected.** A hand proof of the front lemma by case analysis on neighbour counts. It is
longer, harder to generalise to other rules, and the computational proof says exactly
what is being checked.

**Consequence.** The rule only enters through step 4, so the same proof gives the lemma for
every rule whose finite check passes (milestone C1).

---

## D-007 · Plan revision 1: rule generality and explicit orphans move earlier
**Date:** 2026-11-18 · **Status:** accepted

After tiers 0–1 and the core of tier 2 landed in one session, the plan was reordered
(`EXEC_PLAN.md` §7):
- **C1 (front lemma for all qualifying rules) moved ahead of the Mathlib work.** Per D-006 it
  costs one generalisation plus a computation.
- **M7 (an explicit Garden-of-Eden pattern via a SAT certificate) moved ahead of M8
  (Moore–Myhill).** It needs no Mathlib, and its certificate pipeline is the first step of
  track D (Life checking a proof).

**Revisit if** the LRAT route in M7 turns out to be awkward in core Lean; then M8 and the
Mathlib switch come first.

---

## D-008 · Coordinates: y grows downward; anti-diagonal index is x + y
**Date:** 2026-11-18 · **Status:** accepted

Matches Golly and RLE files, so patterns can be pasted in without flipping. The glider
used in `Patterns.lean` moves toward +x, +y, which is the direction in which
`front_two_steps` is tight.

---

## D-009 · Odd generations by a one-step argument, not a 3-generation search
**Date:** 2026-11-18 · **Status:** accepted · **Amends** EXEC_PLAN revision 1, M5 first bullet

Revision 1 planned to brute-force whether Σ(F^{2m+1} b) ≤ Σ(b)+m+1. A short argument
settles it instead. If all live cells have x+y ≤ S, a cell with x+y > S+1 has only one
neighbour that can be live, (−1,−1) from it. Life's B3 needs three, so the cell
stays dead, and Σ(F b) ≤ Σ(b)+1 (`front_one_step`). Combined with the two-step lemma, this
gives Σ(Fᵗ b) ≤ Σ(b)+⌈t/2⌉ (`front_ceil`).

**Note for C1.** The one-step bound holds for every rule without B0 or B1, by the same
argument. The two-step bound is the part that genuinely depends on the rule.

---

## D-010 · Puzzle: obstacles later, open board first
**Date:** 2026-11-18 · **Status:** accepted (owner)

The puzzle will eventually have fixed obstacles (fixed live cells, and possibly fixed dead
"walls"), but the first versions are an open board with a dead boundary.

**Consequences.**
- B1–B3 (solver, impossibility certificates, level generator) are built for the open board.
- Every data structure takes an obstacle set from day one, empty for now. That way adding
  obstacles changes levels, not code.
- B4 (obstacles and hardness) stays last in track B. Before it lands, any NP-hardness claim
  stays labelled as inference.

---

## D-011 · Art budget: about $100
**Date:** 2026-11-18 · **Status:** budget accepted (owner); hardware choice proposed, pending owner

**Resolved by D-013** (owner chose option A, e-paper).

Commercial flip-dot panels cost far more than $100, so the design has to be either
small and mechanical, or a bistable display with a flip-card look. Prices below are rough
and are to be confirmed in E2.

| Option | Roughly | Cells | Notes |
|---|---|---|---|
| **A. E-paper panel + microcontroller** (proposed) | $60–90 | hundreds × hundreds | Bistable like flip cards: the image stays with no power, and refreshes are slow and visible, which suits stroboscopic sampling. Can draw cells as cards. |
| B. Servo-flipped cards, 8×8 | ~$100+ | 64 | Truly mechanical. Servos are about $1.5–2 each, plus drivers and power. At the limit of the budget; a 64-cell window is very small. |
| C. Hand-wound magnet flip discs | variable | small | Most authentic look, lots of labour, uncertain cost per cell. |

**Proposal.** Build A first. It fits the budget with margin and shows a meaningful window.
Keep B as a later physical companion piece if the budget grows.

**Revisit when** the owner chooses, or E2's price check moves A above budget.

---

## D-012 · Hosting: private GitHub repo first
**Date:** 2026-11-18 · **Status:** accepted (owner)

The repo lives at `github.com/elanroth/life-lean`, private. Going public is a later,
separate decision. When it comes, check the docs for anything not meant to be public and
add a licence.

---

## D-013 · Art hardware: e-paper panel
**Date:** 2026-11-18 · **Status:** accepted (owner) · **Resolves** D-011

The art piece is a black/white e-paper panel driven by a small microcontroller, about
$100 in total, drawing each Life cell as a card.

**Why.** Of the options in D-011 it is the only one that fits the budget with room to spare
while showing a meaningful window. Its bistability (the image stays with no power) and
slow, visible refresh match the stroboscopic design: one frame per metapixel period.

**Consequences for track E.**
- E1 renders frames at the panel's resolution, not just as a video.
- E2 picks the panel size and controller. Criteria, in order:
  1. Total cost within about $100.
  2. Full-refresh time and rated refresh count, which set the sustainable frame rate.
  3. Cells shown at a size that still reads as cards from a few feet away.
- A servo-grid companion piece (D-011, option B) stays a possible later addition, not planned work.

---

## D-014 · Reach bound from the four diagonal fronts alone
**Date:** 2026-11-19 · **Status:** accepted

Revision 1 planned to intersect the four diagonal fronts with the light cone and then
convert to Chebyshev distance. That turned out unnecessary: adding two diagonal
inequalities bounds a coordinate directly. For example, x+y ≤ 2K+h and x−y ≤ K+h give
2x ≤ 3K+2h, so x ≤ K + ⌊K/2⌋ + h. `omega` does the whole conversion.

- Statements use named definitions `halfUp T = ⌈T/2⌉` and `reachR k T = ⌊(k−1)/2⌋ + ⌈T/2⌉`
  rather than `let` in the theorem type. A `let` there did not parse in the statement, and
  `omega` could not see through it.
- The four directions come from one proved direction by the diagonal reflections
  diag(±1, ±1), which are among the matrices already shown to permute the neighbourhood (M4).

**Consequence.** The orthogonal speed limit (c/2) is not needed for the puzzle. It stays
in track C (C2) as theory only.

---

## D-015 · B2 by a theorem for all small boxes, not a single certified instance
**Date:** 2026-11-19 · **Status:** accepted

The plan for B2 was to certify one impossible instance (k = 4, T = 10, distance 6) by brute
force over 2¹⁶ seeds or by a SAT certificate. Both are too heavy for kernel `decide`, and
both would need an exception to D-005.

Instead, the region {x ≤ X, x+y ≤ S, x−y ≤ D} has a flat right edge of length
L = S + D − 2X + 1. That length is invariant as all three bounds advance together, and it
equals k for a k×k box. With L ≤ 4, at most four consecutive cells of the edge column are
inside the 2-step light cone of a cell two columns out. A 32-case `decide` shows such a
column never lights that cell (`column_local_cases`). This gives an orthogonal front of
speed c/2 for short edges, and with symmetry `small_box_reach`: reach ≤ ⌈T/2⌉ for
k ≤ 4. The gap instance is a two-line corollary.

**Why this is better.** It proves the whole k ≤ 4 row of the brute-force table at once,
for every T rather than T ≤ 16. It also explains why k = 5 differs: the 5-cell column is
exactly the case the local check excludes.

**Also decided.** The local-to-global pattern of D-006 is now a single lemma,
`dead_of_local W hW b p hreg`. New speed limits supply the window family `W` and its
`decide` check. `front_two_steps` predates it and is left as is.

**Open.** Attainment (that some seed actually reaches ⌈T/2⌉) is still only empirical. It
would be a constructive witness per T, presumably a ship launched from the box.

---

## D-016 · Reach solver design (B1)
**Date:** 2026-11-19 · **Status:** accepted

- **Rows as 64-bit words**, with a bit-sliced neighbour adder (a saturating "≥ 4" flag makes
  counts 2 and 3 exact). Seeds are spread over all cores with `dispatch_apply`.
- **Finite window, justified by Lean.** A 64×64 window with a dead outside is exact because
  `reach_bound` rules out live cells beyond R. The program asserts at run time that the
  margin stays dead, so a bug in either the solver or the theorem's statement would show up.
- **Validation** by a built-in naive simulator (`--check`) over every per-cell count, and by
  the k = 4 counts from the independent earlier brute force.
- **Data kept in git:** text tables to T = 48 for all k ≤ 5, and per-cell JSON only to T = 24
  (≈ 1 MB total). Larger outputs are regenerated, not committed.
- First version used 32-bit rows (T ≤ 20 for k = 5). It was widened the same day when the
  k = 4 data showed a regime change past T = 32.

## D-017 · Revised picture of the puzzle's reach (from B1 data)
**Date:** 2026-11-19 · **Status:** accepted · **Amends** D-015 "Open" note and the report's claim

- `small_box_reach` (⌈t/2⌉ for k ≤ 4) is **not attained for all t**. For k = 4 the maximum drops
  to ⌊t/2⌋ at odd t from 33 on (t ≤ 48 checked). The earlier statement "attained for every
  T ≤ 16" is still true. So B2's "attainment" item becomes a statement for bounded t only, or
  is dropped.
- k = 2 never leaves its box. This is a cheap theorem (every 2×2 seed dies or becomes a block)
  and is added to B2.
- k = 5's reach ⌊t/2⌋ + 1 holds through t = 48, with seed 80287 sustaining it to t = 200. The
  upper bound now to prove is ⌊t/2⌋ + 1 (B2'), and a lower bound for all t via that seed's
  spaceship is a separate, harder goal (needs non-interaction of ship and debris).

---

## D-018 · k = 5 via cut-corner regions
**Date:** 2026-11-19 · **Status:** accepted

The 5-cell edge of a 5×5 box defeats `xfront_two_steps`. The fix is a refined invariant:
a *cut region* is a region whose edge column has both end cells dead.

- **Created in one generation** from any region (`cut_one`). An end cell of the new edge
  column touches only two cells of the old region, and a birth needs three.
- **Preserved every two generations** when the edge length is ≤ 5 (`cut_two`). Its edge
  has ≤ 3 possibly-live cells, so the 4-cell column check applies, and two 6-cell windows
  (64 cases each) show the new end cells stay dead.
- **Result.** The edge sprints one column at t = 1, then moves at c/2: reach ≤ ⌊T/2⌋ + 1
  for k ≤ 5 (`box5_reach`), exactly the exhaustive maximum for k = 5 at all T ∈ [1, 48].
- **Process.** All four local claims were checked by a 10-line Python brute force before
  writing Lean (D-006 pattern). This is now standard practice: brute-force the local
  claim first, then prove.
- `dead_of_local` was generalised to any number of generations (`dead_of_local_t`); the
  2-generation version stays for existing proofs.

**Note.** For k ≤ 4 `box5_reach` is weaker than `small_box_reach` at even T. Both are kept.

---

## D-019 · Attribution after the prior-art check
**Date:** 2026-11-29 · **Status:** accepted

`docs/PRIOR_ART.md` (copied from `~/reports/Game of Life prior art check.md`) classifies
every result. The consequences for how the project describes itself:

- **The diagonal front lemma is Conway's (1970).** `front_two_steps`, `front_one_step`,
  `front_ceil` and `front_ceil_dir` are described as the first machine-checked proof of
  Conway's c/4 lemma, never as a new lemma. The earlier report's "new two-step diagonal
  front lemma" is withdrawn. `Life/Front.lean` now says so in its header.
- **`reach_bound` is a corollary** of Conway's wedge argument, with the constant made explicit.
- **Claims safe to call new** (not found in any readable source; LifeWiki, the ConwayLife
  forums, the Johnston–Greene book and *Winning Ways* could not be checked):
  - `xfront_two_steps`, the short-edge orthogonal front
  - the cut-corner regions
  - `small_box_reach` and `box5_reach`
  - the exhaustive reach dataset and per-cell counts
- **Before saying "new" in public,** do the browser checks listed at the end of `PRIOR_ART.md`,
  starting with the ConwayLife forum thread "Two Forbidden Directions".
- **Risk to the plan.** Myreen and Carneiro name "Life simulates Turing machines" as future
  work, so M10 is the milestone most likely to be done elsewhere first.
