import OMAStatements.S_mo_36260
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  intro p n m _ Q
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  push_cast
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ZMod.card,
    nsmul_eq_mul, Fintype.card_subtype]
  field_simp
