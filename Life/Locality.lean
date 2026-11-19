import Life.Basic

/-!
# Locality and translation invariance

* **Light cone.** If two boards agree on the `(r+t)`-ball around `p` (Chebyshev metric),
  then after `t` generations they agree on the `r`-ball around `p`. Information moves
  at most one cell per generation.
* **Translation invariance.** `step` commutes with every shift of the plane.

Both hold for every Life-like rule.
-/

namespace Life

/-- `b₁` and `b₂` agree on every cell within Chebyshev distance `r` of `p`. -/
def AgreeNear (b₁ b₂ : Board) (p : Cell) (r : Nat) : Prop :=
  ∀ q : Cell, (q.1 - p.1).natAbs ≤ r → (q.2 - p.2).natAbs ≤ r → b₁ q = b₂ q

theorem nbrCount_congr {b₁ b₂ : Board} {p : Cell}
    (h : ∀ d ∈ offsets, b₁ (p.1 + d.1, p.2 + d.2) = b₂ (p.1 + d.1, p.2 + d.2)) :
    nbrCount b₁ p = nbrCount b₂ p := by
  unfold nbrCount
  rw [List.filter_congr h]

/-- One step shrinks the region of agreement by at most one cell. -/
theorem step_local (R : Rule) {b₁ b₂ : Board} {p : Cell} {r : Nat}
    (h : AgreeNear b₁ b₂ p (r + 1)) : AgreeNear (step R b₁) (step R b₂) p r := by
  intro q h1 h2
  have hq : b₁ q = b₂ q := h q (by omega) (by omega)
  have hn : nbrCount b₁ q = nbrCount b₂ q := by
    apply nbrCount_congr
    intro d hd
    have := offsets_bound d hd
    exact h _ (by dsimp only; omega) (by dsimp only; omega)
  simp only [step, hq, hn]

/-- **Light-cone lemma.** -/
theorem evolve_local (R : Rule) {b₁ b₂ : Board} {p : Cell} :
    ∀ (t r : Nat), AgreeNear b₁ b₂ p (r + t) →
      AgreeNear (evolve R t b₁) (evolve R t b₂) p r := by
  intro t
  induction t with
  | zero => intro r h; exact h
  | succ t ih =>
    intro r h
    exact step_local R (ih (r + 1) (by rw [show r + 1 + t = r + (t + 1) by omega]; exact h))

/-- The value of a cell after `t` generations depends only on its `t`-ball now. -/
theorem evolve_eq_of_agree (R : Rule) {b₁ b₂ : Board} {p : Cell} (t : Nat)
    (h : AgreeNear b₁ b₂ p t) : evolve R t b₁ p = evolve R t b₂ p := by
  have := evolve_local R t 0 (by rw [Nat.zero_add]; exact h)
  exact this p (by simp) (by simp)

/-! ## Translation invariance -/

/-- Translate a board by `v`: the cell at `q` moves to `q + v`. -/
def shift (v : Cell) (b : Board) : Board := fun q => b (q.1 - v.1, q.2 - v.2)

theorem nbrCount_shift (v : Cell) (b : Board) (q : Cell) :
    nbrCount (shift v b) q = nbrCount b (q.1 - v.1, q.2 - v.2) := by
  unfold nbrCount
  congr 1
  apply List.filter_congr
  intro d _
  simp only [shift]
  rw [show q.1 + d.1 - v.1 = q.1 - v.1 + d.1 by omega,
      show q.2 + d.2 - v.2 = q.2 - v.2 + d.2 by omega]

theorem step_shift (R : Rule) (v : Cell) (b : Board) :
    step R (shift v b) = shift v (step R b) := by
  funext q
  simp only [step, nbrCount_shift]
  rfl

theorem evolve_shift (R : Rule) (v : Cell) (b : Board) (t : Nat) :
    evolve R t (shift v b) = shift v (evolve R t b) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, step_shift]

end Life
