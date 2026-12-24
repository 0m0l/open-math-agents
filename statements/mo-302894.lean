import Mathlib

/-!
Source: https://mathoverflow.net/questions/302894
Credit: @Kay0k1

Two-periodic q-difference matrix case. The trace of the two-step monodromy is invariant under arbitrary two-periodic matrix gauge changes. No moduli correspondence or hierarchy is constructed.
-/

namespace OMA.S_mo_302894

theorem main :
  ∀ (A B U V : Matrix (Fin 2) (Fin 2) ℂ), U * V = 1 → V * U = 1 →
    ∀ (P Q : Matrix (Fin 2) (Fin 2) ℂ), Q * P = 1 →
    ((U * B * Q) * (P * A * V)).trace = (B * A).trace := by
  sorry

end OMA.S_mo_302894
