import Life.Finite

/-!
# Named patterns, as theorems about the specification

Each fact is computed on lists by `decide` (kernel evaluation, no `native_decide`)
and then transported to boards by the bridge theorem.
-/

namespace Life

def block : List Cell := [(0,0), (1,0), (0,1), (1,1)]
def blinker : List Cell := [(0,0), (1,0), (2,0)]
def glider : List Cell := [(1,0), (2,1), (0,2), (1,2), (2,2)]

/-- A finite fact checked by computation becomes a fact about boards. -/
theorem evolve_toBoard_of_sameSet (t : Nat) {s s' : List Cell}
    (h : sameSet (evolveF conway t s) s' = true) :
    evolve conway t (toBoard s) = toBoard s' := by
  rw [← toBoard_evolveF conway conway_birth_zero, toBoard_eq_of_sameSet h]

/-- The block is a still life. -/
theorem block_still : step conway (toBoard block) = toBoard block :=
  evolve_toBoard_of_sameSet 1 (by decide)

/-- The blinker has period 2. -/
theorem blinker_period : evolve conway 2 (toBoard blinker) = toBoard blinker :=
  evolve_toBoard_of_sameSet 2 (by decide)

theorem blinker_not_still : step conway (toBoard blinker) ≠ toBoard blinker := by
  intro h
  have := congrFun h (1, -1)
  rw [← toBoard_stepF conway conway_birth_zero] at this
  revert this; decide

/-- The glider moves one cell diagonally every four generations, for ever. -/
theorem glider_moves :
    evolve conway 4 (toBoard glider) = shift (1, 1) (toBoard glider) := by
  rw [evolve_toBoard_of_sameSet 4 (s' := shiftF (1, 1) glider) (by decide), toBoard_shiftF]

theorem glider_moves_far (n : Nat) :
    evolve conway (4 * n) (toBoard glider) = shift (n, n) (toBoard glider) := by
  induction n with
  | zero =>
    funext q; simp [shift]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, evolve_add, ih, evolve_shift, glider_moves]
    funext q; simp only [shift]; congr 1; ext <;> dsimp only <;> omega

end Life
