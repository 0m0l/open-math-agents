import OMAStatements.S_mo_424284

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have h (m : ZMod 3) : (∑ n : ZMod 3, f (m + n)) = ∑ n : ZMod 3, f n :=
    Equiv.sum_comp (Equiv.addLeft m) f
  simp_rw [← Finset.mul_sum, h, ← Finset.sum_mul, pow_two]
