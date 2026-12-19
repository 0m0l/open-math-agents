import Mathlib

/-!
# Conditional entropy for a uniform prior and Gaussian observations

Source: https://mathoverflow.net/questions/336902
Credit: @marcusbuffett

The statement is the uniform-prior version in Update 2. Since the prior is
uniform, the posterior mass of a label is its density divided by the sum
of all label densities.
-/

namespace OMA.S_mo_336902

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def obsGivenLabel {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) : ℝ :=
  (∑ g, ∫ x, -Real.log (gaussianPDFReal (m g) v x) ∂gaussianReal (m g) v) / n

noncomputable def labelGivenObs {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) : ℝ :=
  (∑ g, ∫ x,
    -Real.log (gaussianPDFReal (m g) v x / ∑ h, gaussianPDFReal (m h) v x)
      ∂gaussianReal (m g) v) / n

theorem main :
    ∀ (n : ℕ) (m : Fin n → ℝ) (v : ℝ≥0), 0 < n → Function.Injective m → 0 < v →
      0 < obsGivenLabel m v - labelGivenObs m v := by sorry

end OMA.S_mo_336902
