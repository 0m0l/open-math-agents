import Mathlib

/-!
# Unbounded separation of the three ranks over a zero-divisor-free semiring

Source: https://mathoverflow.net/questions/158121.
Even over `ℝ≥0`, row rank cannot be bounded in terms of the inner rank and the
column rank: there are arbitrarily many rows, independent in the question's
stated sense, in matrices having only three columns (and hence both other ranks
at most three). Transposition gives the reverse separation.
-/
namespace OMA.S_mo_158121

open scoped BigOperators NNReal

def IndependentRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ≥0) : Prop :=
  ∀ (i : Fin m) (a : ℝ≥0) (w : Fin m → ℝ≥0), a ≠ 0 → w i = 0 →
    ¬ ∀ j : Fin n, a * M i j = ∑ k, w k * M k j

theorem main : ∀ m : ℕ, ∃ M : Matrix (Fin m) (Fin 3) ℝ≥0,
    IndependentRows M ∧
    (∃ (P : Matrix (Fin m) (Fin 3) ℝ≥0) (Q : Matrix (Fin 3) (Fin 3) ℝ≥0), M = P * Q) := by
  sorry

end OMA.S_mo_158121
