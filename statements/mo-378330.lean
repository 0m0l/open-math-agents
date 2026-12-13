import Mathlib
/-! # How to constrain the integral of the control function to a fixed value?
Source: https://mathoverflow.net/questions/378330
For continuous controls, the fixed budget is exactly a terminal condition on an
additional accumulator. The original SIR state and its objective are untouched.
-/
namespace OMA.S_mo_378330
 theorem main : ∀ (a b C : ℝ) (u : ℝ → ℝ), Continuous u →
 ((∫ t in a..b, u t) = C ↔
 ∃ z : ℝ → ℝ, z a = 0 ∧ z b = C ∧ ∀ t : ℝ, HasDerivAt z (u t) t) := by sorry
end OMA.S_mo_378330
