import OMAReductions.R_oeis_a224487_R1

/-! For `n = 2, …, 6` take `b = 2, 4, 4, 6, 10` (the OEIS values). -/

open OMA.S_oeis_a224487 in
theorem OMA.solution : OMA.R_oeis_a224487_R1.H1 := by
  intro n _ _
  interval_cases n <;> first
    | exact ⟨2, by decide, by decide, by norm_num [S, Finset.sum_Icc_succ_top]⟩
    | exact ⟨4, by decide, by decide, by norm_num [S, Finset.sum_Icc_succ_top]⟩
    | exact ⟨6, by decide, by decide, by norm_num [S, Finset.sum_Icc_succ_top]⟩
    | exact ⟨10, by decide, by decide, by norm_num [S, Finset.sum_Icc_succ_top]⟩
