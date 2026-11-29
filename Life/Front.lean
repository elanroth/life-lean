import Life.Patterns

/-!
# The diagonal front lemma

*Attribution.* The two-generation lemma is Conway's 1970 argument for the c/4 diagonal
speed limit (see Johnston 2009, "Spaceship speed limits in Life-like cellular automata").
What is new here is the machine-checked proof, not the mathematics. See D-019.

Let `Σ(b)` be the largest anti-diagonal index `x + y` of a live cell. For Conway's
Life,

  `Σ(F² b) ≤ Σ(b) + 1`,

so a pattern's front in a diagonal direction advances at most one anti-diagonal per two
generations (speed c/4 diagonally). A glider meets this bound with equality.
A general rule without B0 only gets `Σ(F b) ≤ Σ(b) + 2` (`front_step`).

**Proof strategy.** By the light cone, whether `p` is alive two generations later depends
only on the 5×5 window around `p`. Under the hypothesis, the only cells of that window that
can be alive are the six in `window6`. There are 2⁶ = 64 cases, all checked by `decide` on
the finite layer and transported back by the bridge theorem.
-/

namespace Life

/-- No live cell has anti-diagonal index above `S`. -/
def DeadBeyond (b : Board) (S : Int) : Prop := ∀ q : Cell, S < q.1 + q.2 → b q = false

/-- Any rule without B0: one generation moves the front at most two anti-diagonals. -/
theorem front_step (R : Rule) (h0 : R.birth 0 = false) {b : Board} {S : Int}
    (h : DeadBeyond b S) : DeadBeyond (step R b) (S + 2) := by
  intro q hq
  have hdead : b q = false := h q (by omega)
  have hcount : nbrCount b q = 0 := by
    unfold nbrCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd hlive
    have := offsets_bound d hd
    rw [h _ (by dsimp only; omega)] at hlive
    exact Bool.false_ne_true hlive
  simp [step, hdead, hcount, h0]

/-- The cells of the 5×5 window (relative to its centre) with `dx + dy ≤ -2`. -/
def window6 : List Cell := [(-2,0), (-2,-1), (-2,-2), (-1,-1), (-1,-2), (0,-2)]

theorem mem_window6 (d : Cell) (h1 : d.1.natAbs ≤ 2) (h2 : d.2.natAbs ≤ 2)
    (h3 : d.1 + d.2 ≤ -2) : d ∈ window6 := by
  obtain ⟨x, y⟩ := d
  dsimp only at h1 h2 h3
  have : (x = -2 ∧ (y = 0 ∨ y = -1 ∨ y = -2)) ∨ (x = -1 ∧ (y = -1 ∨ y = -2)) ∨
      (x = 0 ∧ y = -2) := by omega
  rcases this with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem window6_sum : ∀ d ∈ window6, d.1 + d.2 ≤ -2 := by decide

/-- All sublists of `l`, as a list of lists. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

theorem filter_mem_subsets {α : Type} (f : α → Bool) :
    ∀ l : List α, l.filter f ∈ subsets l
  | [] => List.mem_singleton.mpr rfl
  | x :: xs => by
    rw [List.filter_cons, subsets, List.mem_append]
    split
    · exact Or.inr (List.mem_map.mpr ⟨_, filter_mem_subsets f xs, rfl⟩)
    · exact Or.inl (filter_mem_subsets f xs)

/-- **The 64 local cases**, checked by kernel computation. -/
theorem front_local_cases :
    ∀ s ∈ subsets window6, (evolveF conway 2 s).contains (0, 0) = false := by
  decide

/-- **Diagonal front lemma.** `Σ(F² b) ≤ Σ(b) + 1` for Conway's Life. -/
theorem front_two_steps {b : Board} {S : Int} (h : DeadBeyond b S) :
    DeadBeyond (evolve conway 2 b) (S + 1) := by
  intro p hp
  -- The live cells of the window around `p`, in coordinates relative to `p`.
  let s := window6.filter fun d => b (p.1 + d.1, p.2 + d.2)
  have hagree : AgreeNear b (shift p (toBoard s)) p 2 := by
    intro q hq1 hq2
    simp only [shift]
    by_cases hsum : q.1 - p.1 + (q.2 - p.2) ≤ -2
    · have hw := mem_window6 (q.1 - p.1, q.2 - p.2) hq1 hq2 hsum
      have hq : (p.1 + (q.1 - p.1), p.2 + (q.2 - p.2)) = q := by
        ext <;> dsimp only <;> omega
      apply Bool.eq_iff_iff.mpr
      rw [toBoard_iff, List.mem_filter, hq]
      exact ⟨fun hb => ⟨hw, hb⟩, fun h' => h'.2⟩
    · rw [h q (by omega)]
      symm
      rw [Bool.eq_false_iff]
      intro hmem
      have := window6_sum _ (List.mem_filter.mp (toBoard_iff.mp hmem)).1
      exact hsum this
  rw [evolve_eq_of_agree conway 2 hagree, evolve_shift, shift,
    ← toBoard_evolveF conway conway_birth_zero]
  have := front_local_cases s (filter_mem_subsets _ window6)
  rw [show (p.1 - p.1, p.2 - p.2) = ((0 : Int), (0 : Int)) by ext <;> dsimp only <;> omega]
  exact this

/-- Iterated: after `2m` generations the front has advanced at most `m` anti-diagonals. -/
theorem front_evolve {b : Board} {S : Int} (h : DeadBeyond b S) (m : Nat) :
    DeadBeyond (evolve conway (2 * m) b) (S + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, evolve_add]
    have := front_two_steps ih
    intro q hq
    exact this q (by push_cast at hq; omega)

/-- In Life a cell just beyond the front has at most one live neighbour, so it is not born:
one generation advances the front by at most one anti-diagonal. -/
theorem front_one_step {b : Board} {S : Int} (h : DeadBeyond b S) :
    DeadBeyond (step conway b) (S + 1) := by
  intro q hq
  have hdead : b q = false := h q (by omega)
  have key : ∀ d ∈ offsets, d = (-1, -1) ∨ -1 ≤ d.1 + d.2 := by decide
  have hfilter : (offsets.filter fun d => b (q.1 + d.1, q.2 + d.2)) =
      offsets.filter fun d => d == (-1, -1) && b (q.1 - 1, q.2 - 1) := by
    apply List.filter_congr
    intro d hd
    rcases key d hd with rfl | hd'
    · simp only [beq_self_eq_true, Bool.true_and]
      rw [show q.1 + -1 = q.1 - 1 by omega, show q.2 + -1 = q.2 - 1 by omega]
    · have hne : (d == (-1, -1)) = false := by
        rw [beq_eq_false_iff_ne]; intro he; rw [he] at hd'; exact absurd hd' (by decide)
      rw [hne, Bool.false_and, h _ (by dsimp only; omega)]
  simp only [step, hdead, nbrCount, hfilter]
  cases b (q.1 - 1, q.2 - 1) <;> decide

/-- **Front theorem, all generations.** `Σ(Fᵗ b) ≤ Σ(b) + ⌈t/2⌉` for Conway's Life. -/
theorem front_ceil {b : Board} {S : Int} (h : DeadBeyond b S) (t : Nat) :
    DeadBeyond (evolve conway t b) (S + ((t + 1) / 2 : Nat)) := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have := front_evolve h (t / 2)
    rw [show 2 * (t / 2) = t by omega] at this
    intro q hq; exact this q (by omega)
  · have := front_one_step (front_evolve h (t / 2))
    rw [← evolve_succ, show 2 * (t / 2) + 1 = t by omega] at this
    intro q hq; exact this q (by omega)

end Life
