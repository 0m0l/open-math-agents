import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Benjamini–Kalai–Schramm conjecture: every linear threshold function has W^{≤1} ≥ 2/π

Source: https://arxiv.org/abs/2608.27908
Problem: https://lefttosolve.com/cs/p/ltf-degree1-weight-bks
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_ltf_degree1_weight_bks

abbrev Bits (n : ℕ) := Fin n → Bool

noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def out {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Bits n) : ℝ :=
  if 0 ≤ b + ∑ i, w i * sign (x i) then 1 else -1

/-- Multiply the Fourier inequality by the square of the cube size. -/
theorem main : ∀ (n : ℕ) (w : Fin n → ℝ) (b : ℝ),
    (2 / Real.pi) * ((2 : ℝ)^n)^2 ≤
    (∑ x : Bits n, out w b x)^2 +
      ∑ i : Fin n, (∑ x : Bits n, out w b x * sign (x i))^2 := by
  sorry

end OMA.S_ltf_degree1_weight_bks
