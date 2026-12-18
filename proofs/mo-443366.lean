import OMAStatements.S_mo_443366
import Mathlib

namespace OMA.MO443366

open OMA.S_mo_443366

open OMA.S_mo_443366

open scoped Polynomial

theorem main' : 
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (t : k),
      (∀ a : k, a ^ p ≠ t) →
      Irreducible (Polynomial.X ^ p - Polynomial.C t : k[X])
    := by
  intro p hp k _ _ t ht
  exact X_pow_sub_C_irreducible_of_prime hp.out ht

end OMA.MO443366

theorem OMA.solution : type_of% @OMA.S_mo_443366.main := by
  exact OMA.MO443366.main'
