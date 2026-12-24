import Mathlib

/-!
Source: https://mathoverflow.net/questions/206497
Credit: @Kay0k1

Single simply supported mode with constant coefficient: exact pointwise energy balance with dissipation and monotonicity of energy for zero load. Not Sobolev well-posedness.
-/

namespace OMA.S_mo_206497

theorem main :
  ∀ (q v : ℝ → ℝ) (m k c : ℝ) (a : ℝ → ℝ),
    (∀ t, HasDerivAt q (v t) t) → (∀ t, HasDerivAt v (a t) t) →
    0 ≤ c → (∀ t, m*a t+c*v t+k*q t=0) →
    Antitone (fun t => m*(v t)^2+k*(q t)^2) := by
  sorry

end OMA.S_mo_206497
