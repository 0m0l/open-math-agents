import Mathlib

/-!
# Curvature of the boundary of the fractional-power domain

Source: https://arxiv.org/abs/2609.29723, Example ex:fractional (Márcio Batista and
Matheus B. Martins, "Morse index, topology, and ends of minimal surfaces with noncompact free
boundary").

For 0 < a ≤ 1 the map F_a(z) = (z + i)^a (principal branch, 0 < arg(z + i) < π) sends the
closed upper half-plane onto a closed planar domain whose boundary is the curve
β_a(t) = (t + i)^a, t ∈ ℝ. The example computes
β_a'(t) = a (t + i)^(a-1), β_a''(t) = a (a - 1) (t + i)^(a-2), the signed curvature
k_a(t) = Im(conj(β_a') β_a'') / |β_a'|^3 = ((1 - a)/a) (1 + t^2)^(-(a+1)/2) ≥ 0,
and the total boundary curvature ∫ k_a |β_a'| dt = ∫ (1 - a)/(1 + t^2) dt = (1 - a) π.

Here `cpow` is Mathlib's principal power; t + i lies in the slit plane since its imaginary
part is 1. The curvature is defined from the derivatives `deriv`.

Credit: @yhay81

Not stated: the paper's theorems on Morse index and ends, and the rest of the example
(convexity of the domain, the metric at the puncture).
-/

namespace OMA.S_arxiv_2609_29723

open Complex

/-- The boundary curve β_a(t) = (t + i)^a. -/
noncomputable def beta (a : ℝ) (t : ℝ) : ℂ := ((t : ℂ) + I) ^ (a : ℂ)

/-- Signed curvature Im(conj(β') β'') / |β'|^3 of β_a at t. -/
noncomputable def curv (a : ℝ) (t : ℝ) : ℝ :=
  ((starRingEnd ℂ) (deriv (beta a) t) * deriv (deriv (beta a)) t).im /
    ‖deriv (beta a) t‖ ^ 3

theorem main : ∀ a : ℝ, 0 < a → a ≤ 1 →
    (∀ t : ℝ, HasDerivAt (beta a) (a * ((t : ℂ) + I) ^ ((a : ℂ) - 1)) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => (a : ℂ) * ((s : ℂ) + I) ^ ((a : ℂ) - 1))
      (a * (a - 1) * ((t : ℂ) + I) ^ ((a : ℂ) - 2)) t) ∧
    (∀ t : ℝ, curv a t = (1 - a) / a * (1 + t ^ 2) ^ (-(a + 1) / 2) ∧ 0 ≤ curv a t) ∧
    ∫ t : ℝ, curv a t * ‖deriv (beta a) t‖ = (1 - a) * Real.pi := by sorry

end OMA.S_arxiv_2609_29723
