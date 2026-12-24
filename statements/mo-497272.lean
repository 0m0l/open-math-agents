import Mathlib

/-!
# Components of the equal-norm solutions of a real linear system

Source: https://mathoverflow.net/questions/497272
Formalization credit: @by14.

The question asks for a characterization of the connected components, and whether semidefinite
programming suffices. We state a component-count formula by means of a space specified directly
by the input matrix, and the failure of unrestricted Gram-matrix feasibility in general.

Rows of X are the vectors in the question. Thus A * X = 0 is the source's block equation
with coefficient matrix A ⊗ I. The common Euclidean norm is positive and can vary. The
Gram description uses unit norm and keeps signed maximal minors to retain orientation.
The size parameters n and d count vectors and coordinates and are positive.
-/

namespace OMA.S_mo_497272

/-- Solutions with their original scale and the subspace topology. -/
def solutions {k n : ℕ} (d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | A * X = 0 ∧ ∃ s : ℝ, 0 < s ∧ ∀ i, (∑ j, (X i j) ^ 2) = s}

/-- Ordinary feasibility in the semidefinite relaxation after normalizing the common norm. -/
def gramFeasible {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.PosSemidef ∧ (∀ i, G i i = 1) ∧ A * G = 0

/-- The signed determinant of every d-row selection is recorded. Repeating an index
gives a zero minor. The mixed minors of G impose their pairwise products. -/
def orientedGrams {k n : ℕ} (d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × ((Fin d → Fin n) → ℝ)) :=
  {v | gramFeasible A v.1 ∧ v.1.rank ≤ d ∧
    ∀ I J : Fin d → Fin n, v.2 I * v.2 J = (v.1.submatrix I J).det}

/-- Count the components of the original space, including both orientations wherever
they stay disconnected. The second assertion gives a failure of the rank-free SDP test. -/
theorem main :
    (∀ (k n d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ), 0 < n → 0 < d →
      Nonempty (ConnectedComponents (solutions d A) ≃
        ConnectedComponents (orientedGrams d A))) ∧
    (∃ (k n d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ), 0 < n ∧ 0 < d ∧
      (∃ G, gramFeasible A G) ∧ (solutions d A) = ∅) := by
  sorry

end OMA.S_mo_497272
