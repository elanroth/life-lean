/-!
# Life-like cellular automata: the specification layer

A *board* is an arbitrary (possibly infinite) configuration `ℤ × ℤ → Bool`.
A *rule* is a Life-like rule `B…/S…`, given as two predicates on the number of
live neighbours in the Moore neighbourhood. Conway's Life is `B3/S23`.

Everything in this file is stated for every rule. See `docs/DECISIONS.md` (D-003, D-004).
-/

namespace Life

/-- A cell of the plane. The second coordinate grows downward, as in Golly. -/
abbrev Cell := Int × Int

/-- A configuration: which cells are alive. -/
abbrev Board := Cell → Bool

/-- The eight offsets of the Moore neighbourhood. -/
def offsets : List Cell :=
  [(-1,-1), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (1,1)]

theorem offsets_bound : ∀ d ∈ offsets, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  decide

theorem offsets_neg : ∀ d ∈ offsets, (-d.1, -d.2) ∈ offsets := by
  decide

/-- Number of live neighbours of `p`. -/
def nbrCount (b : Board) (p : Cell) : Nat :=
  (offsets.filter fun d => b (p.1 + d.1, p.2 + d.2)).length

theorem nbrCount_le (b : Board) (p : Cell) : nbrCount b p ≤ 8 := by
  unfold nbrCount
  exact Nat.le_trans (List.length_filter_le _ _) (by decide)

/-- A Life-like rule: born on these counts, survive on these counts. -/
structure Rule where
  birth : Nat → Bool
  survive : Nat → Bool

/-- Conway's Game of Life, `B3/S23`. -/
def conway : Rule := ⟨(· == 3), fun n => n == 2 || n == 3⟩

/-- One generation of rule `R`, the global map `F_R`. -/
def step (R : Rule) (b : Board) : Board := fun p =>
  if b p then R.survive (nbrCount b p) else R.birth (nbrCount b p)

/-- `evolve R t b` is the board after `t` generations: `F_R^t b`. -/
def evolve (R : Rule) : Nat → Board → Board
  | 0, b => b
  | t + 1, b => step R (evolve R t b)

@[simp] theorem evolve_zero (R : Rule) (b : Board) : evolve R 0 b = b := rfl

@[simp] theorem evolve_succ (R : Rule) (t : Nat) (b : Board) :
    evolve R (t + 1) b = step R (evolve R t b) := rfl

theorem evolve_add (R : Rule) (s t : Nat) (b : Board) :
    evolve R (s + t) b = evolve R t (evolve R s b) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [← Nat.add_assoc, ih]

/-- The board with no live cells. -/
def empty : Board := fun _ => false

end Life
