import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

/-!
# Spezia's factorial question for symmetric binary matrices

Source: OEIS A351984 (https://oeis.org/A351984 and
https://oeis.org/history?seq=A351984).

For an invertible matrix the sum of the inverse squares of its singular
values equals the squared Frobenius norm of its inverse. We use the latter
score. Boolean matrices encode the entries 0 and 1, including on the diagonal.
The count is over labelled matrices themselves, not permutation classes.
-/

open scoped BigOperators

namespace OMA.S_oeis_a351984

/-- A labelled binary square matrix of order `n`. -/
abbrev BinaryMatrix (n : ℕ) := Matrix (Fin n) (Fin n) Bool

/-- Interpret each Boolean entry as zero or one over the reals. -/
def realMatrix {n : ℕ} (A : BinaryMatrix n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if A i j then 1 else 0

/-- Symmetry and invertibility, without a restriction on the diagonal. -/
def Admissible {n : ℕ} (A : BinaryMatrix n) : Prop :=
  (∀ i j, A i j = A j i) ∧ (realMatrix A).det ≠ 0

/-- The score is only used on admissible matrices. -/
noncomputable def score {n : ℕ} (A : BinaryMatrix n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (((realMatrix A)⁻¹) i j) ^ 2

/-- An admissible matrix attains the largest score among admissible matrices. -/
def Maximizer {n : ℕ} (A : BinaryMatrix n) : Prop :=
  Admissible A ∧ ∀ B : BinaryMatrix n, Admissible B → score B ≤ score A

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card {A : BinaryMatrix n // Maximizer A} = Nat.factorial n := by
  sorry

end OMA.S_oeis_a351984
