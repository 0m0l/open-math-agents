import Mathlib

/-!
# Strict positivity on the diagonal of a Schrödinger spectral kernel

Source: https://math.stackexchange.com/questions/191023
Credit: @tomduenas

For a one-dimensional Schrödinger operator H = -d²/dx² / 2 + V(x) with a bounded
continuous real potential V, the diagonal of the spectral projection kernel need not
be strictly positive everywhere. Equivalently, there exist a bounded continuous
potential V : ℝ → ℝ, an eigenvalue E : ℝ, and a point x₀ : ℝ such that the
eigenvalue equation -u''/2 + V u = E u admits a nonzero C² square-integrable
classical solution, yet every C² square-integrable classical solution vanishes at x₀.
-/

-- Credit: @tomduenas

namespace OMA.S_mse_191023

/-- A classical `C²` square-integrable solution of `-u''/2 + V u = E u`. -/
def IsL2Eigenfunction (V : ℝ → ℝ) (E : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    MeasureTheory.Integrable (fun x => (u x) ^ 2) MeasureTheory.volume ∧
    ∀ x : ℝ, -deriv (deriv u) x / 2 + V x * u x = E * u x

theorem main :
    ∃ (V : ℝ → ℝ) (E x₀ : ℝ),
      Continuous V ∧
      (∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C) ∧
      (∃ u : ℝ → ℝ, IsL2Eigenfunction V E u ∧ u ≠ 0) ∧
      (∀ u : ℝ → ℝ, IsL2Eigenfunction V E u → u x₀ = 0) := by
  sorry

end OMA.S_mse_191023
