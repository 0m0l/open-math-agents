import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have h1 : y - x ≤ |t - x| + |t - y| := by
      calc y - x ≤ |y - x| := le_abs_self _
      _ ≤ |y - t| + |t - x| := abs_sub_le y t x
      _ = |t - x| + |t - y| := by rw [abs_sub_comm y t]; ring
    have hmn : 0 ≤ min w v := le_min hw hv
    nlinarith [mul_le_mul_of_nonneg_left h1 hmn,
      mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg (t - x)),
      mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg (t - y))]
  · rw [sub_self, abs_zero, abs_of_nonpos (by linarith), min_eq_right h]
    ring
  · rw [sub_self, abs_zero, abs_of_nonneg (by linarith), min_eq_left h]
    ring
