import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Decay, boundedness, and expectation of the GBM time change τ_t = (1 - ρ²) ∫₀ᵗ v_s² ds

Source: https://mathoverflow.net/questions/252128

For the geometric Brownian motion `v_t = v₀ exp(-α²t/2 + α B_t)` (`α ≠ 0`) and proposed
time change `τ_t = (1 - ρ²) ∫₀ᵗ v_s² ds` (`ρ ∈ (-1, 1)`):
1. Along any continuous Brownian path satisfying the strong law `B_t / t → 0` as `t → ∞`,
   `v_t → 0` as `t → ∞` and the quadratic-variation time change `τ_t` is uniformly bounded above
   on `[0, ∞)` (hence not invertible onto `[0, ∞)`).
2. With `𝔼[e^{2α B_s}] = e^{2α² s}`, the expected time change evaluates analytically to
   `𝔼[τ_t] = (1 - ρ²) ∫₀ᵗ v₀² e^{-α² s} e^{2α² s} ds = (1 - ρ²) v₀² (e^{α² t} - 1) / α²`.

Credit: @yhay81
-/

namespace OMA.S_mo_252128

theorem main :
    ∀ (v₀ α ρ : ℝ) (B : ℝ → ℝ),
      α ≠ 0 → -1 < ρ → ρ < 1 →
      Continuous B →
      Filter.Tendsto (fun t : ℝ => B t / t) Filter.atTop (nhds 0) →
      let v : ℝ → ℝ := fun t => v₀ * Real.exp (-α ^ 2 * t / 2 + α * B t)
      let τ : ℝ → ℝ := fun t => (1 - ρ ^ 2) * ∫ s in (0 : ℝ)..t, (v s) ^ 2
      Filter.Tendsto v Filter.atTop (nhds 0) ∧
      (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → τ t ≤ M) ∧
      (∀ t : ℝ,
        (1 - ρ ^ 2) * ∫ s in (0 : ℝ)..t, v₀ ^ 2 * Real.exp (-α ^ 2 * s) * Real.exp (2 * α ^ 2 * s) =
          (1 - ρ ^ 2) * v₀ ^ 2 * (Real.exp (α ^ 2 * t) - 1) / α ^ 2) := by
  sorry

end OMA.S_mo_252128
