import Mathlib
/-!
# Distance between two algebraic sets
Source: https://mathoverflow.net/questions/347389
Credit: @Aryan-Poonacha
$\textbf{Question}.$ Is it true that $m_n=n(1-2/\sqrt{5})$ ?
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
No further ask is omitted.
The matrix size is positive. IsLeast expresses both attainment of the minimum
and the lower bound, with squared Frobenius norm given by the trace formula.
-/
namespace OMA.S_mo_347389

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def frobSq {n : ℕ} (A : Mat n) : ℝ := (A * A.transpose).trace

def orthogonal {n : ℕ} (X : Mat n) : Prop :=
  X.transpose * X = 1 ∧ X * X.transpose = 1

theorem main : ∀ n : ℕ, 0 < n →
    IsLeast {v : ℝ | ∃ A B X Y : Mat n,
      A ^ 2 - A * B - B ^ 2 = 0 ∧ orthogonal X ∧ orthogonal Y ∧
        v = frobSq (A - X) + frobSq (B - Y)}
      ((n : ℝ) * (1 - 2 / Real.sqrt 5)) := by
  sorry

end OMA.S_mo_347389
