import OMAStatements.S_mo_477949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold OMA.S_mo_477949.cost
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  field_simp
