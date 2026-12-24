import Mathlib

/-!
# Above/below directed graph on cells of a planar line arrangement

Source: https://mathoverflow.net/questions/218543

Let `A` be an arrangement of `n` non-vertical lines `y = m_i x + b_i` in `ℝ²`. Each cell of `A`
is encoded by its sign vector `σ : Fin n → Bool` recording whether points in the cell lie above
(`true`) or below (`false`) each line `i`, and is realized when there exists `(x, y) ∈ ℝ²` with
`y > m_i x + b_i` iff `σ i = true` and `y < m_i x + b_i` iff `σ i = false`.

In the MathOverflow above/below directed graph `G`, there is a directed edge `a → b` when `a` and
`b` are realized cells differing on a single line `k` with `a k = true` and `b k = false` (so `a`
lies adjacently above `b` across line `k`).

We prove:
1. **Strict grading**: every directed edge `a → b` satisfies `level a = level b + 1`, where
   `level σ` is the number of lines below `σ`.
2. **Path-length invariance & acyclicity**: every directed path of length `L` from `a` to `b`
   satisfies `level a = level b + L`; in particular, `G` has no directed cycles of positive length.
3. **Unique top source and bottom sink**: the all-`true` cell `topCell` (level `n`) and the
   all-`false` cell `botCell` (level `0`) are always realized, `topCell` has no incoming edges,
   `botCell` has no outgoing edges, and every directed path from `topCell` to `botCell` has exact
   length `n`.
-/

namespace OMA.S_mo_218543

/-- A cell sign vector `σ : Fin n → Bool` is realized by the line arrangement `y = m i * x + b i`
if some `(x, y) ∈ ℝ²` lies strictly above line `i` when `σ i = true` and strictly below when
`σ i = false`. -/
def IsRealized {n : ℕ} (m b : Fin n → ℝ) (σ : Fin n → Bool) : Prop :=
  ∃ x y : ℝ, ∀ i : Fin n,
    (σ i = true → m i * x + b i < y) ∧ (σ i = false → y < m i * x + b i)

/-- The level (height) of a cell: the number of lines it lies above. -/
def level {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => σ i = true).card

/-- Directed edge `a → b` in the above/below graph: both cells are realized and `a` lies above `b`
across a unique line `k`. -/
def AboveEdge {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool) : Prop :=
  IsRealized m b u ∧ IsRealized m b v ∧
    ∃ k : Fin n, u k = true ∧ v k = false ∧ ∀ j : Fin n, j ≠ k → u j = v j

/-- Directed path of length `L` in the above/below graph. -/
inductive DirPath {n : ℕ} (m b : Fin n → ℝ) : (Fin n → Bool) → (Fin n → Bool) → ℕ → Prop
  | refl (u : Fin n → Bool) : DirPath m b u u 0
  | step {u v w : Fin n → Bool} {L : ℕ} :
      AboveEdge m b u v → DirPath m b v w L → DirPath m b u w (L + 1)

/-- The unique top unbounded cell lying above all `n` lines. -/
def topCell (n : ℕ) : Fin n → Bool := fun _ => true

/-- The unique bottom unbounded cell lying below all `n` lines. -/
def botCell (n : ℕ) : Fin n → Bool := fun _ => false

theorem main :
    (∀ {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool),
      AboveEdge m b u v → level u = level v + 1) ∧
    (∀ {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool) (L : ℕ),
      DirPath m b u v L → level u = level v + L) ∧
    (∀ {n : ℕ} (m b : Fin n → ℝ) (u : Fin n → Bool) (L : ℕ),
      0 < L → ¬ DirPath m b u u L) ∧
    (∀ {n : ℕ} (m b : Fin n → ℝ),
      IsRealized m b (topCell n) ∧
      IsRealized m b (botCell n) ∧
      (∀ u, ¬ AboveEdge m b u (topCell n)) ∧
      (∀ v, ¬ AboveEdge m b (botCell n) v) ∧
      (∀ L, DirPath m b (topCell n) (botCell n) L → L = n)) := by
  sorry

end OMA.S_mo_218543
