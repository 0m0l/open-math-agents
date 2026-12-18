import Mathlib

/-!
# Bound on difference of log of unitary matrices
Source: https://mathoverflow.net/questions/335027

The asker's clarification asks whether a dimension-independent C bounds the
logarithm difference by Cε for all sufficiently close unitary matrices,
even when a common logarithm branch may be chosen for the pair. The answer is
no. For every C and every smallness threshold we exhibit diagonal unitaries
with the same spectrum, at distance less than ε for an ε below that threshold.

For a diagonal matrix, applying a common branch to its diagonal entries is
exactly its spectral logarithm. The counterexample works for every consistent
choice of scalar logarithms on the spectrum, in particular for every branch
whose cut avoids that finite spectrum. The norm is the Euclidean operator
norm. There is no answer on the supplied page.
-/

namespace OMA.S_mo_335027

open scoped Matrix.Norms.L2Operator

theorem main :
    ∀ C > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ (ε : ℝ) (n : ℕ) (u v : Fin n → ℂ),
        0 < ε ∧ ε < δ ∧ 1 < n ∧
        Matrix.diagonal u ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Set.range u = Set.range v ∧
        ‖Matrix.diagonal u - Matrix.diagonal v‖ < ε ∧
        ∀ L : ℂ → ℂ, (∀ z ∈ Set.range u, Complex.exp (L z) = z) →
          C * ε ≤ ‖Matrix.diagonal (fun i => L (u i)) -
            Matrix.diagonal (fun i => L (v i))‖ := by
  sorry

end OMA.S_mo_335027
