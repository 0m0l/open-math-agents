import Mathlib

/-!
Source: https://mathoverflow.net/questions/406871
Credit: @Kay0k1

Rank-one free coefficient case of the genus comparison, including the point: for any commutative coefficient algebra the tensor comparison is an equivalence with explicit inverse. Ungraded algebra only, not a theorem on arbitrary spaces.
-/

namespace OMA.S_mo_406871

theorem main :
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
    ∃ e : TensorProduct R R S ≃ₗ[R] S,
      (∀ r s, e (TensorProduct.tmul R r s) = algebraMap R S r * s) ∧
      ∀ s, e.symm s = TensorProduct.tmul R 1 s := by
  sorry

end OMA.S_mo_406871
