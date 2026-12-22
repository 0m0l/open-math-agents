import Mathlib

/-!
# A contour integral with a logarithm, as in heat-trace asymptotics
Source: https://mathoverflow.net/questions/232186

The asker wants the value of `∫_γ e^{-tμ} (-μ)^{-m} log √(-μ) dμ` for `m ≥ 1`, `t > 0`, where `γ` is the
contour `{|arg(μ+1)| = π/4}` traversed upward (principal branches).  The contour is parametrised as the
two rays `μ = -1 + s e^{±iπ/4}`, `s > 0`: it comes in along the lower ray (from `∞` down to the apex `-1`)
and leaves along the upper ray.  The claim is the closed form

`∫_γ ... dμ = π i t^{m-1} (H_{m-1} - γ - log t) / (m-1)!`,

where `H_{m-1}` is the harmonic number and `γ` the Euler-Mascheroni constant.
-/

namespace OMA.S_mo_232186

open Complex MeasureTheory

/-- The upper ray direction `e^{iπ/4}`. -/
noncomputable def dirUp : ℂ := Complex.exp (↑Real.pi / 4 * Complex.I)

/-- The lower ray direction `e^{-iπ/4}`. -/
noncomputable def dirDown : ℂ := Complex.exp (-(↑Real.pi / 4 * Complex.I))

/-- The integrand `e^{-tμ} (-μ)^{-m} log √(-μ)` with principal branches. -/
noncomputable def integrand (t : ℝ) (m : ℕ) (μ : ℂ) : ℂ :=
  Complex.exp (-(t : ℂ) * μ) * ((-μ) ^ m)⁻¹ * Complex.log ((-μ) ^ (1 / 2 : ℂ))

theorem main : ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), 0 < t →
    (∫ s in Set.Ioi (0 : ℝ), integrand t m (-1 + (s : ℂ) * dirUp) * dirUp)
      - (∫ s in Set.Ioi (0 : ℝ), integrand t m (-1 + (s : ℂ) * dirDown) * dirDown)
    = ↑Real.pi * Complex.I * (t : ℂ) ^ (m - 1)
        * (-(Real.eulerMascheroniConstant : ℂ) + ((harmonic (m - 1) : ℚ) : ℂ) - (Real.log t : ℂ))
        / ((m - 1).factorial : ℂ) := by
  sorry

end OMA.S_mo_232186
