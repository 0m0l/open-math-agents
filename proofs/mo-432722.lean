import OMAStatements.S_mo_432722
import Mathlib

namespace OMA.MO432722

open OMA.S_mo_432722

open OMA.S_mo_432722

theorem main' : 
    doubleTransposition ≠ 1 ∧
    doubleTransposition * doubleTransposition = 1 ∧
    orderOf doubleTransposition = 2 ∧
    Equiv.Perm.sign doubleTransposition = 1 ∧
    Nat.card (Subgroup.zpowers doubleTransposition) = 2
    := by
  have h1 : doubleTransposition ≠ 1 := by
    unfold doubleTransposition
    decide
  have h2 : doubleTransposition * doubleTransposition = 1 := by
    unfold doubleTransposition
    decide
  have h3 : orderOf doubleTransposition = 2 := by
    refine orderOf_eq_prime ?_ h1
    rw [pow_two]
    exact h2
  have hs1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs2 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 := Equiv.Perm.sign_swap (by decide)
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold doubleTransposition
    rw [map_mul, hs1, hs2]
    exact (neg_mul_neg (1 : ℤˣ) 1).trans (one_mul 1)
  · rw [Nat.card_zpowers, h3]

end OMA.MO432722

theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  exact OMA.MO432722.main'
