import Mathlib

namespace OMA.S_mo_88044

open MeasureTheory

/-- For a finite Gram-Charlier-type expansion `f(x) = (∑ k ∈ Finset.range N, c k * φ k x) * w x`
in functions `φ k` that are orthonormal with respect to the weight `w` and measure `μ`, the
coefficient `c n` equals the expectation `∫ x, φ n x * f x ∂μ` for every `n < N`. -/
theorem main :
    ∀ (μ : Measure ℝ) (N : ℕ) (w : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (f : ℝ → ℝ),
      (∀ x, f x = (∑ k ∈ Finset.range N, c k * φ k x) * w x) →
      (∀ i j, i < N → j < N → Integrable (fun x => φ i x * φ j x * w x) μ) →
      (∀ i j, i < N → j < N →
        ∫ x, φ i x * φ j x * w x ∂μ = if i = j then 1 else 0) →
      ∀ n, n < N → ∫ x, φ n x * f x ∂μ = c n := by
  sorry

end OMA.S_mo_88044
