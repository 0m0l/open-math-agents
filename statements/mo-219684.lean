import Mathlib

/-!
# Moments of the completed Riemann zeta function

Source: https://mathoverflow.net/questions/219684 (Tian An)
Credit: @samuelkahessay

For the completed Riemann zeta function singled out in the question,
we state the finite limiting moment asserted in Lucia's response
https://mathoverflow.net/questions/219684#comment541752_219684.
The vertical line and positive moment order are fixed as T grows.
Mathlib's completedRiemannZeta includes the archimedean gamma factor.
The lower endpoint 1 keeps the path away from both real poles.
-/

namespace OMA.S_mo_219684

open Filter Topology

theorem main : ∀ σ k : ℝ, 0 < k → ∃ C : ℝ,
    Tendsto (fun T : ℝ => ∫ t in (1 : ℝ)..T,
      ‖completedRiemannZeta (σ + t * Complex.I)‖ ^ (2 * k)) atTop (𝓝 C) := by
  sorry

end OMA.S_mo_219684
