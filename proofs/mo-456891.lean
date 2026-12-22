import OMAStatements.S_mo_456891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have h : ∀ x : G, (∑ y : G, f (x + y)) = ∑ z : G, f z :=
    fun x => Equiv.sum_comp (Equiv.addLeft x) f
  simp [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
