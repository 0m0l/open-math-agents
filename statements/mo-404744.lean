import Mathlib

/-!
Source: https://mathoverflow.net/questions/404744
Credit: @Kay0k1

Finite image case under a fixed complex realization of algebraic traces. All prime traces have a uniform archimedean bound, hence cannot grow exponentially. No infinite image claim.
-/

namespace OMA.S_mo_404744

theorem main :
  ∀ (G : Type) [Finite G] (tr : G → ℂ) (frob : ℕ → G),
    ∃ B : ℝ, ∀ p q : ℕ, ‖tr (frob p)‖ ≤ B ∧
      |‖tr (frob p)‖ - ‖tr (frob q)‖| ≤ B := by
  sorry

end OMA.S_mo_404744
