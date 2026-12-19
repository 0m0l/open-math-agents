import OMAStatements.S_mo_364876

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω instFintype instDecidableEq p X t hp hX _ht
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : t ≤ X i
  · rw [if_pos hi, mul_comm t (p i)]
    exact mul_le_mul_of_nonneg_left hi (hp i)
  · rw [if_neg hi]
    exact mul_nonneg (hp i) (hX i)
