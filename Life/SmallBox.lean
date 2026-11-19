import Life.Reach

/-!
# Exact reach for small boxes (k ≤ 4)

`reach_bound` allows a seed in a `k × k` box to reach distance `⌊(k-1)/2⌋ + ⌈T/2⌉`.
For `k ≤ 4` the true reach is `⌈T/2⌉`, one less when `k ∈ {3, 4}`. The earlier exhaustive
search found that this value is attained for every `T ≤ 16` (empirical; not proved here).

**Why.** Intersect the right-hand side of the box with its two diagonal fronts. The result is
a region with a flat right edge of length `S + D − 2X + 1`, which is `k` for the box. That
length never changes as the fronts advance. If at most 4 cells of the edge column can be
live, two generations cannot push the edge forward twice (`xfront_two_steps`). A 5-cell
column can (the report's vertical 5-line), which is why `k = 5` behaves differently.

The proof uses the local-to-global pattern of D-006, factored here as `dead_of_local`.
-/

namespace Life

/-! ## The local-to-global lemma -/

/-- If every live cell within distance 2 of `p` lies (relative to `p`) in `W`, and no subset
of `W` lights the origin within two generations, then `p` is dead two generations later. -/
theorem dead_of_local (W : List Cell)
    (hW : ∀ s ∈ subsets W, (evolveF conway 2 s).contains (0, 0) = false)
    (b : Board) (p : Cell)
    (hreg : ∀ q : Cell, b q = true → (q.1 - p.1).natAbs ≤ 2 → (q.2 - p.2).natAbs ≤ 2 →
      (q.1 - p.1, q.2 - p.2) ∈ W) :
    evolve conway 2 b p = false := by
  let s := W.filter fun d => b (p.1 + d.1, p.2 + d.2)
  have hagree : AgreeNear b (shift p (toBoard s)) p 2 := by
    intro q hq1 hq2
    simp only [shift]
    have hq : (p.1 + (q.1 - p.1), p.2 + (q.2 - p.2)) = q := by
      ext <;> dsimp only <;> omega
    apply Bool.eq_iff_iff.mpr
    rw [toBoard_iff, List.mem_filter, hq]
    exact ⟨fun hb => ⟨hreg q hb hq1 hq2, hb⟩, fun h' => h'.2⟩
  rw [evolve_eq_of_agree conway 2 hagree, evolve_shift, shift,
    ← toBoard_evolveF conway conway_birth_zero]
  have := hW s (filter_mem_subsets _ W)
  rw [show (p.1 - p.1, p.2 - p.2) = ((0 : Int), (0 : Int)) by ext <;> dsimp only <;> omega]
  exact this

/-! ## The orthogonal front with a short edge -/

/-- Four consecutive cells of the column two to the left of the origin. -/
def colA : List Cell := [(-2,-2), (-2,-1), (-2,0), (-2,1)]
/-- The same, shifted down by one. -/
def colB : List Cell := [(-2,-1), (-2,0), (-2,1), (-2,2)]

/-- **The local cases:** no subset of four consecutive cells of a column lights the cell two
columns to its right, two generations later. (2 × 16 cases, checked by the kernel.) -/
theorem column_local_cases :
    (∀ s ∈ subsets colA, (evolveF conway 2 s).contains (0, 0) = false) ∧
    (∀ s ∈ subsets colB, (evolveF conway 2 s).contains (0, 0) = false) := by
  decide

theorem mem_colA (d : Cell) (h1 : d.1 = -2) (h2 : -2 ≤ d.2) (h3 : d.2 ≤ 1) : d ∈ colA := by
  obtain ⟨x, y⟩ := d
  dsimp only at h1 h2 h3
  subst h1
  have : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem mem_colB (d : Cell) (h1 : d.1 = -2) (h2 : -1 ≤ d.2) (h3 : d.2 ≤ 2) : d ∈ colB := by
  obtain ⟨x, y⟩ := d
  dsimp only at h1 h2 h3
  subst h1
  have : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Live cells lie in `x ≤ X`, `x + y ≤ S`, `x − y ≤ D`. -/
def Region (b : Board) (X S D : Int) : Prop :=
  DeadBeyondDir b 1 0 X ∧ DeadBeyondDir b 1 1 S ∧ DeadBeyondDir b 1 (-1) D

theorem region_of_bounds {b : Board} {X S D : Int}
    (H : ∀ q : Cell, b q = true → q.1 ≤ X ∧ q.1 + q.2 ≤ S ∧ q.1 - q.2 ≤ D) :
    Region b X S D := by
  refine ⟨?_, ?_, ?_⟩ <;> intro q hq <;> cases hbq : b q
  all_goals first | rfl | (exfalso; have := H q hbq; omega)

theorem Region.mono {b : Board} {X S D X' S' D' : Int} (h : Region b X S D)
    (hX : X ≤ X') (hS : S ≤ S') (hD : D ≤ D') : Region b X' S' D' :=
  ⟨fun q hq => h.1 q (by omega), fun q hq => h.2.1 q (by omega), fun q hq => h.2.2 q (by omega)⟩

/-- A live cell next to the right edge of the region. -/
private theorem live_near_edge {b : Board} {X S D : Int} (h : Region b X S D) {p q : Cell}
    (hp : X + 2 ≤ p.1) (hq : b q = true) (h1 : (q.1 - p.1).natAbs ≤ 2) :
    q.1 - p.1 = -2 ∧ X - D ≤ q.2 ∧ q.2 ≤ S - X ∧ q.1 = X := by
  have a : ¬ X < 1 * q.1 + 0 * q.2 := fun hlt => by rw [h.1 q hlt] at hq; exact Bool.false_ne_true hq
  have c : ¬ S < 1 * q.1 + 1 * q.2 := fun hlt => by rw [h.2.1 q hlt] at hq; exact Bool.false_ne_true hq
  have e : ¬ D < 1 * q.1 + -1 * q.2 := fun hlt => by rw [h.2.2 q hlt] at hq; exact Bool.false_ne_true hq
  omega

/-- **Short-edge front lemma.** If the region's right edge has at most 4 cells,
two generations move it right by at most one column. -/
theorem xfront_two_steps {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 4)
    (h : Region b X S D) : DeadBeyondDir (evolve conway 2 b) 1 0 (X + 1) := by
  intro p hp
  have hp' : X + 2 ≤ p.1 := by omega
  by_cases hc : -1 ≤ X - D - p.2
  · apply dead_of_local colB column_local_cases.2 b p
    intro q hq h1 h2
    have := live_near_edge h hp' hq h1
    exact mem_colB _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · apply dead_of_local colA column_local_cases.1 b p
    intro q hq h1 h2
    have := live_near_edge h hp' hq h1
    exact mem_colA _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

/-- One generation moves any orthogonal front by at most one column (no-B0). -/
theorem xfront_one_step {b : Board} {X : Int} (hx : DeadBeyondDir b 1 0 X) :
    DeadBeyondDir (step conway b) 1 0 (X + 1) := by
  intro q hq
  have hdead : b q = false := hx q (by omega)
  have hcount : nbrCount b q = 0 := by
    unfold nbrCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd hlive
    have := offsets_bound d hd
    rw [hx _ (by dsimp only; omega)] at hlive
    exact Bool.false_ne_true hlive
  simp [step, hdead, hcount, conway_birth_zero]

theorem diag_one {u v : Int} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    {b : Board} {S : Int} (h : DeadBeyondDir b u v S) :
    DeadBeyondDir (step conway b) u v (S + 1) := by
  have := front_ceil_dir hu hv h 1
  intro q hq
  exact this q (by have e : (((1 + 1) / 2 : Nat) : Int) = 1 := rfl; rw [e]; omega)

theorem diag_two {u v : Int} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    {b : Board} {S : Int} (h : DeadBeyondDir b u v S) :
    DeadBeyondDir (evolve conway 2 b) u v (S + 1) := by
  have := front_ceil_dir hu hv h 2
  intro q hq
  exact this q (by have e : (((2 + 1) / 2 : Nat) : Int) = 1 := rfl; rw [e]; omega)

theorem region_one {b : Board} {X S D : Int} (h : Region b X S D) :
    Region (step conway b) (X + 1) (S + 1) (D + 1) :=
  ⟨xfront_one_step h.1, diag_one (.inl rfl) (.inl rfl) h.2.1, diag_one (.inl rfl) (.inr rfl) h.2.2⟩

theorem region_two {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 4) (h : Region b X S D) :
    Region (evolve conway 2 b) (X + 1) (S + 1) (D + 1) :=
  ⟨xfront_two_steps hL h, diag_two (.inl rfl) (.inl rfl) h.2.1, diag_two (.inl rfl) (.inr rfl) h.2.2⟩

theorem region_evolve {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 4)
    (h : Region b X S D) (m : Nat) :
    Region (evolve conway (2 * m) b) (X + m) (S + m) (D + m) := by
  induction m with
  | zero => exact h.mono (by omega) (by omega) (by omega)
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, evolve_add]
    exact (region_two (by omega) ih).mono (by omega) (by omega) (by omega)

theorem region_ceil {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 4)
    (h : Region b X S D) (T : Nat) :
    Region (evolve conway T b) (X + halfUp T) (S + halfUp T) (D + halfUp T) := by
  unfold halfUp
  rcases Nat.mod_two_eq_zero_or_one T with hT | hT
  · have := region_evolve hL h (T / 2)
    rw [show 2 * (T / 2) = T by omega] at this
    exact this.mono (by omega) (by omega) (by omega)
  · have := region_one (region_evolve hL h (T / 2))
    rw [← evolve_succ, show 2 * (T / 2) + 1 = T by omega] at this
    exact this.mono (by omega) (by omega) (by omega)

theorem xreach {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 4) (h : Region b X S D)
    {T : Nat} {c : Cell} (hc : evolve conway T b c = true) : c.1 ≤ X + halfUp T := by
  have := (region_ceil hL h T).1 c
  rw [hc] at this
  exact Int.not_lt.mp fun hn => absurd (this (by omega)) (by decide)

/-! ## The theorem -/

/-- **Exact small-box reach.** For `k ≤ 4`, a cell alive at generation `T` lies within
`⌈T/2⌉` of the box `[0, k-1]²` in each coordinate. -/
theorem small_box_reach {k : Nat} (hk : k ≤ 4) {b : Board} (hb : InBox k b) (T : Nat)
    {c : Cell} (hc : evolve conway T b c = true) :
    -halfUp T ≤ c.1 ∧ c.1 ≤ ((k : Int) - 1) + halfUp T ∧
      -halfUp T ≤ c.2 ∧ c.2 ≤ ((k : Int) - 1) + halfUp T := by
  -- Right: the box itself.
  have r1 : c.1 ≤ ((k : Int) - 1) + halfUp T := by
    refine xreach (S := 2 * ((k : Int) - 1)) (D := (k : Int) - 1) (by omega) ?_ hc
    exact region_of_bounds fun q hq => by have := hb q hq; omega
  -- Left: reflect x ↦ -x.
  have r2 : -c.1 ≤ halfUp T := by
    have hm : (⟨-1, 0, 0, 1⟩ : Mat) ∈ dihedral := by decide
    have := xreach (b := (⟨-1, 0, 0, 1⟩ : Mat).pull b) (X := 0) (S := (k : Int) - 1) (D := 0)
      (by omega)
      (region_of_bounds fun q hq => by
        simp only [Mat.pull, Mat.apply] at hq; have := hb _ hq; dsimp only at this; omega)
      (c := (-c.1, c.2)) (by
        rw [evolve_dihedral conway hm]; simp only [Mat.pull, Mat.apply]
        rw [show (-1 * -c.1 + 0 * c.2, 0 * -c.1 + 1 * c.2) = c by ext <;> dsimp only <;> omega]
        exact hc)
    simpa using this
  -- Down: swap x and y.
  have r3 : c.2 ≤ ((k : Int) - 1) + halfUp T := by
    have hm : (⟨0, 1, 1, 0⟩ : Mat) ∈ dihedral := by decide
    have := xreach (b := (⟨0, 1, 1, 0⟩ : Mat).pull b) (X := (k : Int) - 1)
      (S := 2 * ((k : Int) - 1)) (D := (k : Int) - 1) (by omega)
      (region_of_bounds fun q hq => by
        simp only [Mat.pull, Mat.apply] at hq; have := hb _ hq; dsimp only at this; omega)
      (c := (c.2, c.1)) (by
        rw [evolve_dihedral conway hm]; simp only [Mat.pull, Mat.apply]
        rw [show (0 * c.2 + 1 * c.1, 1 * c.2 + 0 * c.1) = c by ext <;> dsimp only <;> omega]
        exact hc)
    simpa using this
  -- Up: rotate.
  have r4 : -c.2 ≤ halfUp T := by
    have hm : (⟨0, 1, -1, 0⟩ : Mat) ∈ dihedral := by decide
    have := xreach (b := (⟨0, 1, -1, 0⟩ : Mat).pull b) (X := 0) (S := (k : Int) - 1) (D := 0)
      (by omega)
      (region_of_bounds fun q hq => by
        simp only [Mat.pull, Mat.apply] at hq; have := hb _ hq; dsimp only at this; omega)
      (c := (-c.2, c.1)) (by
        rw [evolve_dihedral conway hm]; simp only [Mat.pull, Mat.apply]
        rw [show (0 * -c.2 + 1 * c.1, -1 * -c.2 + 0 * c.1) = c by ext <;> dsimp only <;> omega]
        exact hc)
    simpa using this
  exact ⟨by omega, r1, by omega, r3⟩

/-- **The gap instance.** From a 4×4 box, no seed lights any cell 6 columns past the box's
right edge at generation 10, although `reach_bound` alone allows distance 6 there. -/
theorem gap_k4_T10 (b : Board) (hb : InBox 4 b) (c : Cell) (hc : c.1 = 3 + 6) :
    evolve conway 10 b c = false := by
  cases h : evolve conway 10 b c
  · rfl
  · have := (small_box_reach (by decide) hb 10 h).2.1
    unfold halfUp at this
    omega

end Life
