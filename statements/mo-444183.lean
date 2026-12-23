import Mathlib

/-! Source: https://mathoverflow.net/questions/444183, implication from (2) to (1). -/

namespace OMA.S_mo_444183

open Filter MeasureTheory
open scoped ContDiff

/-- Must a smooth solution at negative energy, with a decaying potential, be square-integrable? -/
theorem main : ∀ (V : ℝ → ℝ) (ψ : ℝ → ℂ) (energy : ℝ),
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ ψ →
    Tendsto V atTop (nhds 0) → Tendsto V atBot (nhds 0) →
    ψ ≠ 0 →
    (∀ x : ℝ, -deriv (deriv ψ) x + (V x : ℂ) * ψ x = (energy : ℂ) * ψ x) →
    energy < 0 → Integrable (fun x => ‖ψ x‖ ^ 2) := by sorry

end OMA.S_mo_444183
