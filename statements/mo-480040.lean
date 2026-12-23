import Mathlib

/-!
# A global solution of the energy-critical heat equation with infinite space-time L^10 norm
Source: https://mathoverflow.net/questions/480040

The asker studies the energy-critical semilinear heat equation in `ℝ^3`,
`∂_t u = Δu + |u|^4 u`, `u(0) = u_0 ∈ Ḣ¹(ℝ^3)`, and asks whether
`∫_t^T ∫_{ℝ^3} |u|^10 dx dt < ∞` for `0 < t < T`. After an edit, the case `T < ∞` is settled by
the smoothing estimate, and the asker writes that for a global flow (`T = +∞`) they do not know
how to extend the argument.

We show that for global flows the answer is negative in general: there is a global classical
solution, with initial datum in the energy space (gradient in `L²`, datum in `L⁶`), for which
`∫_t^∞ ∫_{ℝ^3} |u|^10 dx dt = ∞` for every `t > 0`. The solution is the stationary
Aubin-Talenti ground state `W(x) = (1 + |x|²/3)^(-1/2)`, which solves `ΔW + W^5 = 0`
(classical; Aubin 1976, Talenti 1976). Here `Laplacian.laplacian` is the Mathlib Laplacian on
the Euclidean space `ℝ^3`.
-/

open MeasureTheory

namespace OMA.S_mo_480040

theorem main : ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
    (∀ t, ContDiff ℝ 2 (u t)) ∧
    (∀ t x, HasDerivAt (fun s => u s x) (Laplacian.laplacian (u t) x + |u t x| ^ 4 * u t x) t) ∧
    Integrable (fun x => ‖fderiv ℝ (u 0) x‖ ^ 2) ∧ MemLp (u 0) 6 ∧
    ∀ t > 0, ∫⁻ s in Set.Ioi t, ∫⁻ x, ENNReal.ofReal (|u s x| ^ 10) = ⊤ := by
  sorry

end OMA.S_mo_480040
