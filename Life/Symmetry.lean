import Life.Locality

/-!
# Symmetries of the square grid

Every Life-like rule commutes with the eight symmetries of the square (rotations by
multiples of 90° and reflections), because the Moore neighbourhood is invariant under them.

A symmetry is an integer matrix `m`. A board is transformed by precomposition,
`m.pull b = b ∘ m`. The condition on `m` is only that it permutes `offsets`, which `decide`
checks for the eight concrete matrices.
-/

namespace Life

/-- An integer 2×2 matrix acting on cells: `(x, y) ↦ (a x + b y, c x + d y)`. -/
structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

namespace Mat

def apply (m : Mat) (q : Cell) : Cell := (m.a * q.1 + m.b * q.2, m.c * q.1 + m.d * q.2)

theorem apply_add (m : Mat) (p q : Cell) :
    m.apply (p.1 + q.1, p.2 + q.2) = ((m.apply p).1 + (m.apply q).1, (m.apply p).2 + (m.apply q).2) := by
  simp only [apply, Int.mul_add]
  ext <;> dsimp only <;> omega

/-- Transform a board by `m`: the new board at `q` is the old board at `m q`. -/
def pull (m : Mat) (b : Board) : Board := fun q => b (m.apply q)

/-- `m` maps the Moore neighbourhood onto itself. -/
def PermutesOffsets (m : Mat) : Prop := (offsets.map m.apply).Perm offsets

theorem nbrCount_pull (m : Mat) (hm : m.PermutesOffsets) (b : Board) (q : Cell) :
    nbrCount (m.pull b) q = nbrCount b (m.apply q) := by
  unfold nbrCount pull
  have : (offsets.filter fun d => b (m.apply (q.1 + d.1, q.2 + d.2))) =
      offsets.filter ((fun e => b ((m.apply q).1 + e.1, (m.apply q).2 + e.2)) ∘ m.apply) := by
    apply List.filter_congr
    intro d _
    simp only [Function.comp, apply_add]
  rw [this, ← List.length_map (f := m.apply), ← List.filter_map]
  exact (hm.filter _).length_eq

end Mat

/-- Every Life-like rule commutes with any matrix that permutes the neighbourhood. -/
theorem step_pull (R : Rule) (m : Mat) (hm : m.PermutesOffsets) (b : Board) :
    step R (m.pull b) = m.pull (step R b) := by
  funext q
  simp only [step, Mat.nbrCount_pull m hm]
  rfl

theorem evolve_pull (R : Rule) (m : Mat) (hm : m.PermutesOffsets) (b : Board) (t : Nat) :
    evolve R t (m.pull b) = m.pull (evolve R t b) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, step_pull R m hm]

/-- The dihedral group of the square, as matrices. -/
def dihedral : List Mat :=
  [⟨1,0,0,1⟩, ⟨0,-1,1,0⟩, ⟨-1,0,0,-1⟩, ⟨0,1,-1,0⟩,   -- rotations
   ⟨-1,0,0,1⟩, ⟨1,0,0,-1⟩, ⟨0,1,1,0⟩, ⟨0,-1,-1,0⟩]   -- reflections

theorem dihedral_permutes : ∀ m ∈ dihedral, m.PermutesOffsets := by
  unfold Mat.PermutesOffsets
  decide

/-- **Dihedral invariance.** Every Life-like rule commutes with all eight symmetries. -/
theorem evolve_dihedral (R : Rule) {m : Mat} (hm : m ∈ dihedral) (b : Board) (t : Nat) :
    evolve R t (m.pull b) = m.pull (evolve R t b) :=
  evolve_pull R m (dihedral_permutes m hm) b t

end Life
