import OMAStatements.S_mo_432722
import Mathlib.Data.ZMod.QuotientGroup

open OMA.S_mo_432722

theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  have h1 : doubleTransposition ≠ 1 := by decide
  have h2 : doubleTransposition * doubleTransposition = 1 := by decide
  have h3 : orderOf doubleTransposition = 2 :=
    orderOf_eq_prime (by rw [sq]; exact h2) h1
  have h4 : Equiv.Perm.sign doubleTransposition = 1 := by
    simp [doubleTransposition, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [Nat.card_zpowers, h3]
