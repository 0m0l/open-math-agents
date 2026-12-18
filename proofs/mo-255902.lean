import OMAStatements.S_mo_255902
import Mathlib

namespace OMA.S_mo_255902.Aux

abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def Q : Subgroup G where
  carrier := {g | g ^ 4 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    revert ha hb
    revert a b
    decide
  inv_mem' := by
    intro a ha
    revert ha
    revert a
    decide

lemma comm_le : commutator G ≤ Q := by
  rw [commutator_eq_closure]
  apply (Subgroup.closure_le Q).mpr
  rintro _ ⟨a, b, rfl⟩
  show (a * b * a⁻¹ * b⁻¹) ^ 4 = 1
  revert a b
  decide

def g0 : G := ⟨!![1,1;0,1], by decide⟩

lemma not_top : commutator G ≠ ⊤ := by
  intro h
  have : (⊤ : Subgroup G) ≤ Q := h ▸ comm_le
  have h1 : g0 ∈ Q := this trivial
  have h2 : g0 ^ 4 = 1 := h1
  revert h2
  decide

end OMA.S_mo_255902.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro h
  exact OMA.S_mo_255902.Aux.not_top (h 3 1 Nat.prime_three (by decide) le_rfl)
