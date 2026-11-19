import Life.Front
import Life.Symmetry

/-!
# Four fronts and the puzzle reach theorem

* `front_ceil_dir`: the front theorem `front_ceil` in each of the four diagonal directions,
  obtained from the one proved direction by reflecting the board (`evolve_dihedral`).
* `reach_octagon`: a seed inside the box `[0, k-1]²` can only light cells inside an octagon
  that grows by ⌈T/2⌉ anti-diagonals per side.
* `reach_bound`: hence every cell alive at generation `T` lies within distance
  `⌊(k-1)/2⌋ + ⌈T/2⌉` of the box, in each coordinate.
* `puzzle_impossible`: a target outside that region is unreachable from *every* seed.
-/

namespace Life

/-- No live cell has `u x + v y` above `S`. -/
def DeadBeyondDir (b : Board) (u v S : Int) : Prop :=
  ∀ q : Cell, S < u * q.1 + v * q.2 → b q = false

/-- **Front theorem in all four diagonal directions** `(u, v) ∈ {±1}²`. -/
theorem front_ceil_dir {u v : Int} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    {b : Board} {S : Int} (h : DeadBeyondDir b u v S) (t : Nat) :
    DeadBeyondDir (evolve conway t b) u v (S + ((t + 1) / 2 : Nat)) := by
  have hm : (⟨u, 0, 0, v⟩ : Mat) ∈ dihedral := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  -- Reflect so that the direction becomes `x + y`.
  have h1 : DeadBeyond ((⟨u, 0, 0, v⟩ : Mat).pull b) S := by
    intro q hq
    simp only [Mat.pull, Mat.apply]
    apply h
    dsimp only
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  have h2 := front_ceil h1 t
  rw [evolve_dihedral conway hm] at h2
  intro q hq
  have := h2 (u * q.1, v * q.2) (by
    dsimp only
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega)
  simp only [Mat.pull, Mat.apply] at this
  rwa [show (u * (u * q.1) + 0 * (v * q.2), 0 * (u * q.1) + v * (v * q.2)) = q by
    ext <;> dsimp only <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega] at this

/-- `⌈T/2⌉`, as an integer. -/
def halfUp (T : Nat) : Int := ((T + 1) / 2 : Nat)

/-- The reach radius `⌊(k-1)/2⌋ + ⌈T/2⌉`. -/
def reachR (k T : Nat) : Int := ((k : Int) - 1) / 2 + halfUp T

/-- The seed lies in the `k × k` box with corner at the origin. -/
def InBox (k : Nat) (b : Board) : Prop :=
  ∀ q : Cell, b q = true → 0 ≤ q.1 ∧ q.1 < k ∧ 0 ≤ q.2 ∧ q.2 < k

/-- **Reach octagon.** With `K = k - 1` and `h = ⌈T/2⌉`, a cell alive at generation `T`
satisfies `-h ≤ x + y ≤ 2K + h` and `|x - y| ≤ K + h`. -/
theorem reach_octagon {k : Nat} {b : Board} (hb : InBox k b) (T : Nat) {c : Cell}
    (hc : evolve conway T b c = true) :
    -halfUp T ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ 2 * ((k : Int) - 1) + halfUp T ∧
      c.1 - c.2 ≤ ((k : Int) - 1) + halfUp T ∧ c.2 - c.1 ≤ ((k : Int) - 1) + halfUp T := by
  unfold halfUp
  -- The four half-planes containing the box at generation 0.
  have d1 : DeadBeyondDir b 1 1 (2 * ((k : Int) - 1)) := by
    intro q hq; cases hbq : b q
    · rfl
    · exfalso; have := hb q hbq; omega
  have d2 : DeadBeyondDir b (-1) (-1) 0 := by
    intro q hq; cases hbq : b q
    · rfl
    · exfalso; have := hb q hbq; omega
  have d3 : DeadBeyondDir b 1 (-1) ((k : Int) - 1) := by
    intro q hq; cases hbq : b q
    · rfl
    · exfalso; have := hb q hbq; omega
  have d4 : DeadBeyondDir b (-1) 1 ((k : Int) - 1) := by
    intro q hq; cases hbq : b q
    · rfl
    · exfalso; have := hb q hbq; omega
  have e1 := front_ceil_dir (.inl rfl) (.inl rfl) d1 T c
  have e2 := front_ceil_dir (.inr rfl) (.inr rfl) d2 T c
  have e3 := front_ceil_dir (.inl rfl) (.inr rfl) d3 T c
  have e4 := front_ceil_dir (.inr rfl) (.inl rfl) d4 T c
  rw [hc] at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Int.not_lt.mp fun hn => absurd (e2 (by omega)) (by decide)
  · exact Int.not_lt.mp fun hn => absurd (e1 (by omega)) (by decide)
  · exact Int.not_lt.mp fun hn => absurd (e3 (by omega)) (by decide)
  · exact Int.not_lt.mp fun hn => absurd (e4 (by omega)) (by decide)

/-- **Reach bound.** Every cell alive at generation `T` lies within
`r = ⌊(k-1)/2⌋ + ⌈T/2⌉` of the box `[0, k-1]²` in each coordinate. -/
theorem reach_bound {k : Nat} {b : Board} (hb : InBox k b) (T : Nat) {c : Cell}
    (hc : evolve conway T b c = true) :
    -reachR k T ≤ c.1 ∧ c.1 ≤ ((k : Int) - 1) + reachR k T ∧
      -reachR k T ≤ c.2 ∧ c.2 ≤ ((k : Int) - 1) + reachR k T := by
  have := reach_octagon hb T hc
  unfold reachR
  omega

/-- **Puzzle impossibility.** If the target is farther than `⌊(k-1)/2⌋ + ⌈T/2⌉` from the
control box in some coordinate, no seed in the box lights it at generation `T`. -/
theorem puzzle_impossible {k : Nat} (T : Nat) {c : Cell}
    (hfar : c.1 < -reachR k T ∨ ((k : Int) - 1) + reachR k T < c.1 ∨
      c.2 < -reachR k T ∨ ((k : Int) - 1) + reachR k T < c.2) :
    ∀ b : Board, InBox k b → evolve conway T b c = false := by
  intro b hb
  cases hc : evolve conway T b c
  · rfl
  · have := reach_bound hb T hc
    omega

end Life
