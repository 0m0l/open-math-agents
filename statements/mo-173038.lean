import Mathlib

/-!
Source: https://mathoverflow.net/questions/173038
Credit: @Kay0k1

Field-spectrum interpretation only: any multiplicative seminorm dominated by a fixed multiplicative absolute value on a field equals it, and the fixed value itself is a point. Applies if a real-valued norm is chosen; does not construct a transseries completion or surreal embedding.
-/

namespace OMA.S_mo_173038

theorem main :
  ∀ (K : Type) [Field K] (v : K → ℝ),
    v 0 = 0 → v 1 = 1 → (∀ x, 0 ≤ v x) → (∀ x y, v (x*y) = v x*v y) →
    (∀ x y, v (x+y) ≤ max (v x) (v y)) →
    ∃! w : K → ℝ, w 0 = 0 ∧ w 1 = 1 ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x y, w (x*y) = w x*w y) ∧ (∀ x y, w (x+y) ≤ max (w x) (w y)) ∧
      ∀ x, w x ≤ v x := by
  sorry

end OMA.S_mo_173038
