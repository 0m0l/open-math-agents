import Mathlib

/-!
# Averaging the frequency-estimation likelihood over a Rayleigh-fading amplitude

Source: https://mathoverflow.net/questions/312372

We formalize the marginalization of the conditional likelihood
`C₀ * exp (s * (1 / (2 * σ^2)) * Z)` over a complex fading amplitude `A = R * exp (I * θ_A)`
with Rayleigh-distributed magnitude `R > 0` (scale `σ_A > 0`, density
`(R / σ_A^2) * exp (-R^2 / (2 * σ_A^2))`) and uniformly distributed phase `θ_A ∈ [0, 2π]`,
where
`Z = ∑ k, ‖r k‖^2 - 2 * Re (Y * A * exp (-I * θ_c)) + N * ‖A‖^2`.

Note on source notation: the MathOverflow post writes `e^{1(1/2σ²)Z}` (an apparent OCR typo for
`e^{-(1/2σ²)Z}` in the cited Deep Space SDR textbook Eq. 4-11). To be completely faithful and
unambiguous, we formalize:
1. The standard Gaussian likelihood case (`s = -1`, integrable for all `σ > 0, σ_A > 0`),
2. The literal positive-exponent case (`s = +1`, integrable iff `N * σ_A^2 < σ^2`, and
   non-integrable when `σ^2 ≤ N * σ_A^2` and `C₀ ≠ 0`), and
3. The underlying radial-plus-angular Rayleigh integral identity answering how to integrate out
   the magnitude `R = |A|`.
-/

namespace OMA.S_mo_312372

open MeasureTheory Set Real

/-- The quadratic exponent `Z` as a function of the data sum `S₀ = ∑ k, ‖r k‖^2`, sample count
`N`, complex correlation `Y`, reference phase `θ_c`, and complex amplitude `A`. -/
noncomputable def quadZ (S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ) (A : ℂ) : ℝ :=
  S₀ - 2 * (Y * A * Complex.exp (-Complex.I * (θ_c : ℂ))).re + (N : ℝ) * ‖A‖ ^ 2

/-- Marginalization integral over Rayleigh magnitude `R ∈ (0, ∞)` and uniform phase
`θ_A ∈ [0, 2π]` for the likelihood `C₀ * exp (sgn * (1 / (2 * σ^2)) * Z)`. -/
noncomputable def marginalLikelihood
    (sgn : ℝ) (C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ) : ℝ :=
  ∫ R in Ioi (0 : ℝ),
    (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        C₀ * Real.exp (sgn * (1 / (2 * σ ^ 2)) *
          quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))

/-- Exact evaluation of the Rayleigh-averaged likelihood for both `sgn = -1` (standard AWGN) and
`sgn = +1` (literal post exponent when `N * σ_A^2 < σ^2`, plus divergence for `σ^2 ≤ N * σ_A^2`),
together with the explicit radial magnitude integral identity. -/
theorem main :
    (∀ (C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ),
      0 < σ → 0 < σ_A →
        let C₃ := C₀ * Real.exp (-S₀ / (2 * σ ^ 2)) * (σ ^ 2 / (N * σ_A ^ 2 + σ ^ 2))
        let C₄ := σ_A ^ 2 / (N * σ_A ^ 2 + σ ^ 2)
        marginalLikelihood (-1) C₀ σ σ_A S₀ N Y θ_c =
          C₃ * Real.exp (C₄ / (2 * σ ^ 2) * ‖Y‖ ^ 2)) ∧
    (∀ (C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ),
      0 < σ → 0 < σ_A → (N : ℝ) * σ_A ^ 2 < σ ^ 2 →
        let C₃ := C₀ * Real.exp (S₀ / (2 * σ ^ 2)) * (σ ^ 2 / (σ ^ 2 - N * σ_A ^ 2))
        let C₄ := σ_A ^ 2 / (σ ^ 2 - N * σ_A ^ 2)
        marginalLikelihood 1 C₀ σ σ_A S₀ N Y θ_c =
          C₃ * Real.exp (C₄ / (2 * σ ^ 2) * ‖Y‖ ^ 2)) ∧
    (∀ (C₀ σ σ_A S₀ : ℝ) (N : ℕ) (Y : ℂ) (θ_c : ℝ),
      0 < σ → 0 < σ_A → C₀ ≠ 0 → σ ^ 2 ≤ (N : ℝ) * σ_A ^ 2 →
        ¬ IntegrableOn (fun R : ℝ =>
          (R / σ_A ^ 2) * Real.exp (-R ^ 2 / (2 * σ_A ^ 2)) *
            ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
              C₀ * Real.exp (1 * (1 / (2 * σ ^ 2)) *
                quadZ S₀ N Y θ_c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) (Ioi 0)) ∧
    (∀ (a : ℝ) (b : ℝ), 0 < a →
      (∫ R in Ioi (0 : ℝ), R * Real.exp (-a * R ^ 2) *
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.exp (b * R * Real.cos θ))) =
        (2 * a)⁻¹ * Real.exp (b ^ 2 / (4 * a))) := by
  sorry

end OMA.S_mo_312372
