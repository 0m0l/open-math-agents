import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Solve nonlinear, forced and damped Duffing oscillator

Source: https://mathoverflow.net/questions/382717
Credit: @yhay81

For the Van der Pol averaged forced damped Duffing oscillator system
`a' = -γ a + (f / (2 ω₀)) sin Ψ`,
`Ψ' = δ + (3 β a²) / (8 ω₀) - (f / (2 ω₀ a)) cos Ψ`
with `γ > 0`, `ω₀ > 0`, and `a > 0`, at any steady state (`a' = 0`, `Ψ' = 0`):
1. Eliminating `Ψ` yields the exact cubic amplitude-frequency response equation in `a²`:
   `(γ² + (δ + 3 β a² / (8 ω₀))²) a² = (f / (2 ω₀))²`.
2. Every steady-state amplitude satisfies the universal bound `a ≤ |f| / (2 ω₀ γ)`,
   with equality if and only if `δ = -(3 β a²) / (8 ω₀)` (the resonance backbone curve).
-/

namespace OMA.S_mo_382717

/-- Amplitude-frequency response curve, universal amplitude bound, and backbone
resonance characterization for steady states of the Van der Pol averaged forced
damped Duffing oscillator. -/
theorem main :
    ∀ (γ ω₀ δ β f a Ψ : ℝ),
      0 < γ →
      0 < ω₀ →
      0 < a →
      -γ * a + (f / (2 * ω₀)) * Real.sin Ψ = 0 →
      δ + (3 * β * a ^ 2) / (8 * ω₀) - (f / (2 * ω₀ * a)) * Real.cos Ψ = 0 →
      (γ ^ 2 + (δ + (3 * β * a ^ 2) / (8 * ω₀)) ^ 2) * a ^ 2 = (f / (2 * ω₀)) ^ 2 ∧
      a ≤ |f| / (2 * ω₀ * γ) ∧
      (a = |f| / (2 * ω₀ * γ) ↔ δ = -(3 * β * a ^ 2) / (8 * ω₀)) := by
  sorry

end OMA.S_mo_382717
