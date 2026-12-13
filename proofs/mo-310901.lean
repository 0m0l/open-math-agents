import OMAStatements.S_mo_310901

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  refine ⟨?_, fun z => ?_⟩
  · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (two_ne_zero' ℤ)), Int.card_Icc]
    omega
  · rw [Finset.mem_Icc, abs_le]
    omega
