import Mathlib

/-!
Source: https://mathoverflow.net/questions/439466
Credit: @Kay0k1

Rank-two integral intersection forms: the hyperbolic and odd split forms cannot be identified even up to sign by any surjective coordinate change. This parity test is an obstruction, not a general diffeomorphism algorithm.
-/

namespace OMA.S_mo_439466

theorem main :
  ∀ (F : ℤ × ℤ → ℤ × ℤ), Function.Surjective F →
    ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    ¬ ∀ v, 2 * v.1 * v.2 = ε * ((F v).1 ^ 2 - (F v).2 ^ 2) := by
  sorry

end OMA.S_mo_439466
