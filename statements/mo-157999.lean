import Mathlib

/-!
Source: https://mathoverflow.net/questions/157999
Credit: @Kay0k1

Exact finite-height average in the structured case of Selmer groups modeled by F3 vector spaces of dimensions at most two. Formula uses rank-one and rank-two counts only; no arithmetic distribution or asymptotic asserted.
-/

namespace OMA.S_mo_157999

theorem main :
  ∀ (I : Type) [Fintype I] [Nonempty I] (r : I → ℕ) (hr : ∀ i, r i ≤ 2),
    (∑ i, (Fintype.card (Fin (r i) → Fin 3) : ℚ)) / Fintype.card I =
    1 + (2 * (∑ i, if r i = 1 then (1 : ℚ) else 0) +
      8 * (∑ i, if r i = 2 then (1 : ℚ) else 0)) / Fintype.card I := by
  sorry

end OMA.S_mo_157999
