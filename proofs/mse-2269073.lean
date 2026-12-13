import OMAStatements.S_mse_2269073

/- Kourbatov tabulates this gap in section 7.4 of https://arxiv.org/abs/1610.03340.
The gap has 79 steps in the progression 801 modulo 4010, leaving 78 intervening terms. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2269073.main) := by
  intro h
  specialize h 4010 801 726611 1043401
  norm_num [show Nat.totient 4010 = 1600 by decide +kernel] at h
  have gap := h (fun x lo hi res => by
    obtain ⟨i, rfl⟩ : ∃ i, x = 4010 * i + 801 := ⟨x / 4010, by omega⟩
    have : 182 ≤ i := by omega
    have : i ≤ 259 := by omega
    interval_cases i <;> norm_num)
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 1043401)
    (by norm_num : (1043401 : ℝ) < 2 ^ 20)
  rw [Real.log_pow] at hlog
  have bound : Real.log 1043401 < 14 := by
    push_cast at hlog
    linarith [Real.log_two_lt_d9]
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1043401)]
