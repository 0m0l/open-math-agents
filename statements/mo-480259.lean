import Mathlib
/-
Source: https://mathoverflow.net/questions/480259
Credit: @Kay0k1
Degree zero coefficient model over the integers: every compatible tower of finite coefficient lists has a unique integral formal power series lift. No spectrum level multiplication or coherence.
-/

namespace OMA.S_mo_480259

theorem main :
  ∀ a : (n : ℕ) → Fin n → ℤ,
    (∀ n m (i : Fin n) (j : Fin m), i.val = j.val → a n i = a m j) →
    ∃! f : PowerSeries ℤ, ∀ n (i : Fin n), PowerSeries.coeff i.val f = a n i := by
  sorry

end OMA.S_mo_480259
