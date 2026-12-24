import Mathlib

open scoped ContDiff

namespace OMA.S_mo_401977

/-- Title: What are the "local degrees of freedom" in the space of smooth functions?
Source: https://mathoverflow.net/questions/401977

Local steering: after fixing the entire jet at an anchor, one can still insert
any smooth germ at any other point, by a modification confined to an arbitrarily
small open neighborhood of that point. -/
theorem main : ∀ (f h : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    ∀ (a b : ℝ) (U : Set ℝ), IsOpen U → b ∈ U → b ≠ a →
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[nhds b] h ∧ Set.EqOn g f Uᶜ ∧
      (∀ n : ℕ, iteratedDeriv n g a = iteratedDeriv n f a) := by
  sorry

end OMA.S_mo_401977
