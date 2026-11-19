import Life.Locality

/-!
# The finite layer: a computable simulator, proved correct

A finite pattern is a list of live cells. `stepF` computes the next generation by
checking only cells that are live or next to a live cell.

**Bridge theorem** (`toBoard_stepF`). For any rule without birth on 0 neighbours,
`toBoard (stepF R s) = step R (toBoard s)`. Facts computed by `decide` on lists are
therefore facts about the specification.
-/

namespace Life

/-- The board whose live cells are exactly the members of `s`. -/
def toBoard (s : List Cell) : Board := fun p => s.contains p

theorem toBoard_iff {s : List Cell} {p : Cell} : toBoard s p = true ↔ p ∈ s :=
  List.contains_iff_mem

/-- `p` and its eight neighbours. -/
def closedNbhd (p : Cell) : List Cell :=
  p :: offsets.map fun d => (p.1 + d.1, p.2 + d.2)

/-- Every cell that could be alive next generation. -/
def candidates (s : List Cell) : List Cell :=
  (s.flatMap closedNbhd).eraseDups

/-- One generation on a finite pattern. -/
def stepF (R : Rule) (s : List Cell) : List Cell :=
  (candidates s).filter (step R (toBoard s))

/-- `t` generations on a finite pattern. -/
def evolveF (R : Rule) : Nat → List Cell → List Cell
  | 0, s => s
  | t + 1, s => stepF R (evolveF R t s)

/-- A cell that is not a candidate is dead with no live neighbours. -/
theorem nbrCount_eq_zero_of_not_candidate {s : List Cell} {p : Cell}
    (hp : p ∉ candidates s) : nbrCount (toBoard s) p = 0 := by
  unfold nbrCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro d hd hlive
  apply hp
  rw [candidates, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨_, toBoard_iff.mp hlive, ?_⟩
  -- `p` is a neighbour of `p + d`, via the offset `-d`.
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(-d.1, -d.2), offsets_neg d hd, ?_⟩)
  ext <;> dsimp only <;> omega

theorem not_mem_of_not_candidate {s : List Cell} {p : Cell}
    (hp : p ∉ candidates s) : p ∉ s := by
  intro hs
  apply hp
  rw [candidates, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨p, hs, List.mem_cons_self⟩

/-- **Bridge theorem.** The finite simulator computes the specification. -/
theorem toBoard_stepF (R : Rule) (h0 : R.birth 0 = false) (s : List Cell) :
    toBoard (stepF R s) = step R (toBoard s) := by
  funext p
  by_cases hp : p ∈ candidates s
  · -- Membership in the filtered list is exactly the step predicate.
    cases hstep : step R (toBoard s) p
    · rw [Bool.eq_false_iff]
      intro h
      have := (List.mem_filter.mp (toBoard_iff.mp h)).2
      rw [hstep] at this; exact Bool.false_ne_true this
    · exact toBoard_iff.mpr (List.mem_filter.mpr ⟨hp, hstep⟩)
  · have hdead : toBoard s p = false := by
      rw [Bool.eq_false_iff]; intro h; exact not_mem_of_not_candidate hp (toBoard_iff.mp h)
    have hlhs : toBoard (stepF R s) p = false := by
      rw [Bool.eq_false_iff]; intro h
      exact hp (List.mem_filter.mp (toBoard_iff.mp h)).1
    rw [hlhs, step, hdead, nbrCount_eq_zero_of_not_candidate hp, h0]
    rfl

theorem toBoard_evolveF (R : Rule) (h0 : R.birth 0 = false) (s : List Cell) (t : Nat) :
    toBoard (evolveF R t s) = evolve R t (toBoard s) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evolveF, evolve_succ, toBoard_stepF R h0, ih]

theorem conway_birth_zero : conway.birth 0 = false := rfl

/-! ## Comparing finite patterns as sets -/

/-- Same set of cells, ignoring order and repeats. Decidable, so usable with `decide`. -/
def sameSet (a b : List Cell) : Bool := a.all b.contains && b.all a.contains

theorem toBoard_eq_of_sameSet {a b : List Cell} (h : sameSet a b = true) :
    toBoard a = toBoard b := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true] at h
  funext p
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hp; exact h.1 p (toBoard_iff.mp hp)
  · intro hp; exact h.2 p (toBoard_iff.mp hp)

/-- Translate a finite pattern. Agrees with `shift` on boards. -/
def shiftF (v : Cell) (s : List Cell) : List Cell := s.map fun p => (p.1 + v.1, p.2 + v.2)

theorem toBoard_shiftF (v : Cell) (s : List Cell) : toBoard (shiftF v s) = shift v (toBoard s) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [toBoard_iff, shift, toBoard_iff, shiftF, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [show (p.1 + v.1 - v.1, p.2 + v.2 - v.2) = p by ext <;> dsimp only <;> omega]
    exact hp
  · intro h
    exact ⟨_, h, by ext <;> dsimp only <;> omega⟩

end Life
