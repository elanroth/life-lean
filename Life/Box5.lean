import Life.SmallBox

/-!
# Reach for boxes up to 5×5: `⌊T/2⌋ + 1`

For a 5×5 box the right edge of the region `{x ≤ X, x+y ≤ S, x−y ≤ D}` has 5 cells, too many
for `xfront_two_steps`. The data (`data/README.md`) shows the true reach is `⌊T/2⌋ + 1`.

**Argument.** After one generation, the two end cells of the new edge column are dead: a
birth there would need three live neighbours, but only two cells of the old region touch it
(`cut_one`). Call such a region *cut*. A cut region's edge has at most 3 possibly-live cells,
so two more generations move it at most one column, and the two new end cells stay dead
(`cut_two`; 2 × 64 corner cases and the 3-cell column, all by `decide`). So the edge sprints
one column in the first generation and then moves at c/2.

We also prove that a 2×2 box never leaves its box (`box2_stays`).
-/

namespace Life

/-- `dead_of_local` for any number of generations `t`. -/
theorem dead_of_local_t (t : Nat) (W : List Cell)
    (hW : ∀ s ∈ subsets W, (evolveF conway t s).contains (0, 0) = false)
    (b : Board) (p : Cell)
    (hreg : ∀ q : Cell, b q = true → (q.1 - p.1).natAbs ≤ t → (q.2 - p.2).natAbs ≤ t →
      (q.1 - p.1, q.2 - p.2) ∈ W) :
    evolve conway t b p = false := by
  let s := W.filter fun d => b (p.1 + d.1, p.2 + d.2)
  have hagree : AgreeNear b (shift p (toBoard s)) p t := by
    intro q hq1 hq2
    simp only [shift]
    have hq : (p.1 + (q.1 - p.1), p.2 + (q.2 - p.2)) = q := by
      ext <;> dsimp only <;> omega
    apply Bool.eq_iff_iff.mpr
    rw [toBoard_iff, List.mem_filter, hq]
    exact ⟨fun hb => ⟨hreg q hb hq1 hq2, hb⟩, fun h' => h'.2⟩
  rw [evolve_eq_of_agree conway t hagree, evolve_shift, shift,
    ← toBoard_evolveF conway conway_birth_zero]
  have := hW s (filter_mem_subsets _ W)
  rw [show (p.1 - p.1, p.2 - p.2) = ((0 : Int), (0 : Int)) by ext <;> dsimp only <;> omega]
  exact this

/-! ## Local windows -/

/-- Generation 1, lower end of the edge: only these two cells of the old region touch it. -/
def wLo1 : List Cell := [(-1, 0), (-1, 1)]
/-- Generation 1, upper end. -/
def wHi1 : List Cell := [(-1, -1), (-1, 0)]
/-- Two generations, lower end of a cut region's edge. -/
def wLo2 : List Cell := [(-2, 2), (-2, 1), (-2, 0), (-2, -1), (-1, 2), (-1, 1)]
/-- Two generations, upper end. -/
def wHi2 : List Cell := [(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1)]

theorem cut_local_cases :
    (∀ s ∈ subsets wLo1, (evolveF conway 1 s).contains (0, 0) = false) ∧
    (∀ s ∈ subsets wHi1, (evolveF conway 1 s).contains (0, 0) = false) ∧
    (∀ s ∈ subsets wLo2, (evolveF conway 2 s).contains (0, 0) = false) ∧
    (∀ s ∈ subsets wHi2, (evolveF conway 2 s).contains (0, 0) = false) := by
  decide

/-! ## Cut regions -/

/-- A region whose edge column `x = X` has both end cells dead. -/
def CutRegion (b : Board) (X S D : Int) : Prop :=
  Region b X S D ∧ b (X, X - D) = false ∧ b (X, S - X) = false

theorem CutRegion.congr {b : Board} {X S D X' S' D' : Int} (h : CutRegion b X S D)
    (hX : X = X') (hS : S = S') (hD : D = D') : CutRegion b X' S' D' := by
  subst hX hS hD; exact h

/-- What a live cell of a region satisfies. -/
private theorem live_facts {b : Board} {X S D : Int} (h : Region b X S D) {q : Cell}
    (hq : b q = true) : q.1 ≤ X ∧ q.1 + q.2 ≤ S ∧ q.1 - q.2 ≤ D := by
  have a : ¬ X < 1 * q.1 + 0 * q.2 := fun hlt => by rw [h.1 q hlt] at hq; exact Bool.false_ne_true hq
  have c : ¬ S < 1 * q.1 + 1 * q.2 := fun hlt => by rw [h.2.1 q hlt] at hq; exact Bool.false_ne_true hq
  have e : ¬ D < 1 * q.1 + -1 * q.2 := fun hlt => by rw [h.2.2 q hlt] at hq; exact Bool.false_ne_true hq
  omega

/-- In a cut region, a live cell on the edge column is strictly between the end cells. -/
private theorem live_cut {b : Board} {X S D : Int} (h : CutRegion b X S D) {q : Cell}
    (hq : b q = true) (hx : q.1 = X) : X - D < q.2 ∧ q.2 < S - X := by
  have := live_facts h.1 hq
  have n1 : q.2 ≠ X - D := fun he => by
    have : q = (X, X - D) := by ext <;> dsimp only <;> omega
    rw [this, h.2.1] at hq; exact Bool.false_ne_true hq
  have n2 : q.2 ≠ S - X := fun he => by
    have : q = (X, S - X) := by ext <;> dsimp only <;> omega
    rw [this, h.2.2] at hq; exact Bool.false_ne_true hq
  omega

/-- One generation turns any region into a cut region, one step further out. -/
theorem cut_one {b : Board} {X S D : Int} (h : Region b X S D) :
    CutRegion (step conway b) (X + 1) (S + 1) (D + 1) := by
  refine ⟨region_one h, ?_, ?_⟩
  · apply dead_of_local_t 1 wLo1 cut_local_cases.1 b
    intro q hq h1 h2
    have := live_facts h hq
    dsimp only at h1 h2
    have hx : q.1 - (X + 1) = -1 := by omega
    have : q.2 - (X + 1 - (D + 1)) = 0 ∨ q.2 - (X + 1 - (D + 1)) = 1 := by omega
    rcases this with hy | hy <;> rw [hx, hy] <;> decide
  · apply dead_of_local_t 1 wHi1 cut_local_cases.2.1 b
    intro q hq h1 h2
    have := live_facts h hq
    dsimp only at h1 h2
    have hx : q.1 - (X + 1) = -1 := by omega
    have : q.2 - (S + 1 - (X + 1)) = -1 ∨ q.2 - (S + 1 - (X + 1)) = 0 := by omega
    rcases this with hy | hy <;> rw [hx, hy] <;> decide

/-- **Two generations of a cut region** with edge length ≤ 5: the edge moves at most one
column and the region stays cut. -/
theorem cut_two {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 5)
    (h : CutRegion b X S D) : CutRegion (evolve conway 2 b) (X + 1) (S + 1) (D + 1) := by
  refine ⟨⟨?_, diag_two (.inl rfl) (.inl rfl) h.1.2.1, diag_two (.inl rfl) (.inr rfl) h.1.2.2⟩,
    ?_, ?_⟩
  · -- The edge: at most 3 live cells in the column, so `colA`/`colB` cover them.
    intro p hp
    have hp' : X + 2 ≤ p.1 := by omega
    by_cases hc : -1 ≤ X - D + 1 - p.2
    · apply dead_of_local colB column_local_cases.2 b p
      intro q hq h1 h2
      have f := live_facts h.1 hq
      have hx : q.1 = X := by omega
      have := live_cut h hq hx
      exact mem_colB _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · apply dead_of_local colA column_local_cases.1 b p
      intro q hq h1 h2
      have f := live_facts h.1 hq
      have hx : q.1 = X := by omega
      have := live_cut h hq hx
      exact mem_colA _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · -- Lower end cell.
    apply dead_of_local wLo2 cut_local_cases.2.2.1 b
    intro q hq h1 h2
    have f := live_facts h.1 hq
    have hne : ¬ (q.1 = X ∧ q.2 = X - D) := fun ⟨hx, hy⟩ => by
      have := (live_cut h hq hx).1; omega
    dsimp only at h1 h2 ⊢
    have : (q.1 - (X + 1) = -2 ∧ (q.2 - (X + 1 - (D + 1)) = 2 ∨ q.2 - (X + 1 - (D + 1)) = 1 ∨
        q.2 - (X + 1 - (D + 1)) = 0 ∨ q.2 - (X + 1 - (D + 1)) = -1)) ∨
        (q.1 - (X + 1) = -1 ∧ (q.2 - (X + 1 - (D + 1)) = 2 ∨ q.2 - (X + 1 - (D + 1)) = 1)) := by
      omega
    rcases this with ⟨hx, hy | hy | hy | hy⟩ | ⟨hx, hy | hy⟩ <;> rw [hx, hy] <;> decide
  · -- Upper end cell.
    apply dead_of_local wHi2 cut_local_cases.2.2.2 b
    intro q hq h1 h2
    have f := live_facts h.1 hq
    have hne : ¬ (q.1 = X ∧ q.2 = S - X) := fun ⟨hx, hy⟩ => by
      have := (live_cut h hq hx).2; omega
    dsimp only at h1 h2 ⊢
    have : (q.1 - (X + 1) = -2 ∧ (q.2 - (S + 1 - (X + 1)) = -2 ∨ q.2 - (S + 1 - (X + 1)) = -1 ∨
        q.2 - (S + 1 - (X + 1)) = 0 ∨ q.2 - (S + 1 - (X + 1)) = 1)) ∨
        (q.1 - (X + 1) = -1 ∧ (q.2 - (S + 1 - (X + 1)) = -2 ∨ q.2 - (S + 1 - (X + 1)) = -1)) := by
      omega
    rcases this with ⟨hx, hy | hy | hy | hy⟩ | ⟨hx, hy | hy⟩ <;> rw [hx, hy] <;> decide

theorem cut_evolve {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 5)
    (h : CutRegion b X S D) (m : Nat) :
    CutRegion (evolve conway (2 * m) b) (X + m) (S + m) (D + m) := by
  induction m with
  | zero => exact h.congr (by omega) (by omega) (by omega)
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, evolve_add]
    exact (cut_two (by omega) ih).congr (by omega) (by omega) (by omega)

/-- **Edge bound for edges up to 5 cells.** -/
theorem xreach5 {b : Board} {X S D : Int} (hL : S + D - 2 * X + 1 ≤ 5) (h : Region b X S D)
    {T : Nat} {c : Cell} (hc : evolve conway T b c = true) :
    c.1 ≤ X + ((T / 2 : Nat) : Int) + 1 := by
  have dead : ∀ {b' : Board} {X' : Int}, DeadBeyondDir b' 1 0 X' → b' c = true → c.1 ≤ X' :=
    fun h' hb' => Int.not_lt.mp fun hn => by
      rw [h' c (by omega)] at hb'; exact Bool.false_ne_true hb'
  match T with
  | 0 => have := dead h.1 hc; omega
  | n + 1 =>
    rw [show n + 1 = 1 + n by omega, evolve_add] at hc
    have h1 := cut_one h
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have := cut_evolve (by omega) h1 (n / 2)
      rw [show 2 * (n / 2) = n by omega] at this
      have := dead this.1.1 hc
      omega
    · have := region_one (cut_evolve (by omega) h1 (n / 2)).1
      rw [← evolve_succ, show 2 * (n / 2) + 1 = n by omega] at this
      have := dead this.1 hc
      omega

/-- **Reach for boxes up to 5×5.** A cell alive at generation `T` lies within `⌊T/2⌋ + 1` of the
box in each coordinate. For `k = 5` this is exact for every `T` from 1 to 48 (data). -/
theorem box5_reach {k : Nat} (hk : k ≤ 5) {b : Board} (hb : InBox k b) (T : Nat)
    {c : Cell} (hc : evolve conway T b c = true) :
    -(((T / 2 : Nat) : Int) + 1) ≤ c.1 ∧ c.1 ≤ ((k : Int) - 1) + ((T / 2 : Nat) : Int) + 1 ∧
      -(((T / 2 : Nat) : Int) + 1) ≤ c.2 ∧ c.2 ≤ ((k : Int) - 1) + ((T / 2 : Nat) : Int) + 1 := by
  have r1 : c.1 ≤ ((k : Int) - 1) + ((T / 2 : Nat) : Int) + 1 := by
    refine xreach5 (S := 2 * ((k : Int) - 1)) (D := (k : Int) - 1) (by omega) ?_ hc
    exact region_of_bounds fun q hq => by have := hb q hq; omega
  have r2 : -c.1 ≤ ((T / 2 : Nat) : Int) + 1 := by
    have hm : (⟨-1, 0, 0, 1⟩ : Mat) ∈ dihedral := by decide
    have := xreach5 (b := (⟨-1, 0, 0, 1⟩ : Mat).pull b) (X := 0) (S := (k : Int) - 1) (D := 0)
      (by omega)
      (region_of_bounds fun q hq => by
        simp only [Mat.pull, Mat.apply] at hq; have := hb _ hq; dsimp only at this; omega)
      (c := (-c.1, c.2)) (by
        rw [evolve_dihedral conway hm]; simp only [Mat.pull, Mat.apply]
        rw [show (-1 * -c.1 + 0 * c.2, 0 * -c.1 + 1 * c.2) = c by ext <;> dsimp only <;> omega]
        exact hc)
    simp only at this; omega
  have r3 : c.2 ≤ ((k : Int) - 1) + ((T / 2 : Nat) : Int) + 1 := by
    have hm : (⟨0, 1, 1, 0⟩ : Mat) ∈ dihedral := by decide
    have := xreach5 (b := (⟨0, 1, 1, 0⟩ : Mat).pull b) (X := (k : Int) - 1)
      (S := 2 * ((k : Int) - 1)) (D := (k : Int) - 1) (by omega)
      (region_of_bounds fun q hq => by
        simp only [Mat.pull, Mat.apply] at hq; have := hb _ hq; dsimp only at this; omega)
      (c := (c.2, c.1)) (by
        rw [evolve_dihedral conway hm]; simp only [Mat.pull, Mat.apply]
        rw [show (0 * c.2 + 1 * c.1, 1 * c.2 + 0 * c.1) = c by ext <;> dsimp only <;> omega]
        exact hc)
    simp only at this; omega
  have r4 : -c.2 ≤ ((T / 2 : Nat) : Int) + 1 := by
    have hm : (⟨0, 1, -1, 0⟩ : Mat) ∈ dihedral := by decide
    have := xreach5 (b := (⟨0, 1, -1, 0⟩ : Mat).pull b) (X := 0) (S := (k : Int) - 1) (D := 0)
      (by omega)
      (region_of_bounds fun q hq => by
        simp only [Mat.pull, Mat.apply] at hq; have := hb _ hq; dsimp only at this; omega)
      (c := (-c.2, c.1)) (by
        rw [evolve_dihedral conway hm]; simp only [Mat.pull, Mat.apply]
        rw [show (0 * -c.2 + 1 * c.1, -1 * -c.2 + 0 * c.1) = c by ext <;> dsimp only <;> omega]
        exact hc)
    simp only at this; omega
  exact ⟨by omega, r1, by omega, r3⟩

/-! ## A 2×2 box never leaves its box -/

def box2 : List Cell := [(0, 0), (1, 0), (0, 1), (1, 1)]

theorem box2_closed : ∀ s ∈ subsets box2, ∀ q ∈ stepF conway s, q ∈ box2 := by
  decide

theorem mem_box2 (q : Cell) (h : 0 ≤ q.1 ∧ q.1 < 2 ∧ 0 ≤ q.2 ∧ q.2 < 2) : q ∈ box2 := by
  obtain ⟨x, y⟩ := q
  dsimp only at h
  have : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by omega
  rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

/-- **A 2×2 seed never leaves its box**, at any generation. -/
theorem box2_stays {b : Board} (hb : InBox 2 b) (T : Nat) : InBox 2 (evolve conway T b) := by
  induction T with
  | zero => exact hb
  | succ T ih =>
    -- The board equals the finite pattern of its live cells in the box.
    let s := box2.filter (evolve conway T b)
    have hs : evolve conway T b = toBoard s := by
      funext q
      apply Bool.eq_iff_iff.mpr
      rw [toBoard_iff, List.mem_filter]
      exact ⟨fun h => ⟨mem_box2 q (by have := ih q h; omega), h⟩, fun h => h.2⟩
    intro q hq
    rw [evolve_succ, hs, ← toBoard_stepF conway conway_birth_zero, toBoard_iff] at hq
    have := box2_closed s (filter_mem_subsets _ box2) q hq
    simp only [box2, List.mem_cons, List.mem_nil_iff, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> decide

end Life
