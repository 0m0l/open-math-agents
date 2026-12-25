import Mathlib

/-!
Source: https://mathoverflow.net/questions/479458
Credit: @Kay0k1

Conditional ternary Goldbach circle-method bound on a finite minor-arc quadrature: a sup bound B and weighted second moment X give error at most BX, hence power saving whenever B is sublinear by a power. No prime exponential sum or major-arc estimates.
-/

namespace OMA.S_mo_479458

theorem main :
  ∀ (ι : Type) [Fintype ι] (S phase : ι → ℂ) (w : ι → ℝ) (B X : ℝ),
    0 ≤ B → (∀ i, 0 ≤ w i) → (∀ i, ‖phase i‖ = 1) → (∀ i, ‖S i‖ ≤ B) →
    (∑ i, w i * ‖S i‖^2) ≤ X →
    ‖∑ i, (w i : ℂ) * S i ^ 3 * phase i‖ ≤ B * X := by
  sorry

end OMA.S_mo_479458
