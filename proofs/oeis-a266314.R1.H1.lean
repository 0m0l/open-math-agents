import OMAReductions.R_oeis_a266314_R1

theorem OMA.solution : OMA.R_oeis_a266314_R1.H1 := by
  intro m
  have hm : m % 2 = 1 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨ m % 16 = 0 ∨ m % 16 = 8 := by omega
  rcases hm with h | h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, m = 2*t - 1 := ⟨(m+1)/2, by omega⟩
    refine ⟨t^2+3, |t^3+4*t-1|, t^2+t+5, by positivity, abs_pos.mpr ?_,
      by nlinarith [sq_nonneg (2*t+1)], by rw [sq_abs]; ring⟩
    rcases le_or_gt t 0 with h | h
    · exact ne_of_lt (by nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)])
    · exact ne_of_gt (by nlinarith [pow_pos h 3])
  · by_cases hm2 : m = -2
    · subst hm2
      exact ⟨3, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = 4*t+2 := ⟨(m-2)/4, by omega⟩
    have ht' : t + 1 ≠ 0 := by omega
    refine ⟨2*t^2+2*t+3, |2*t^3+2*t^2+3*t-2|, |2*t^3+4*t^2+7*t+5|,
      by nlinarith [sq_nonneg (2*t+1)], abs_pos.mpr ?_, abs_pos.mpr ?_,
      by rw [sq_abs, sq_abs]; ring⟩
    · rcases (by omega : t ≤ -1 ∨ t = 0 ∨ 1 ≤ t) with h | h | h
      · exact ne_of_lt (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (show t+1 ≤ 0 by omega) (sq_nonneg t)])
      · subst h; norm_num
      · exact ne_of_gt (by nlinarith [pow_pos (show (0:ℤ) < t by omega) 3, sq_nonneg t])
    · have e : 2*t^3+4*t^2+7*t+5 = (t+1)*(2*t^2+2*t+5) := by ring
      rw [e]
      exact mul_ne_zero ht' (ne_of_gt (by nlinarith [sq_nonneg (2*t+1)]))
  · by_cases hm4 : m = -4
    · subst hm4
      exact ⟨6, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = 8*t+4 := ⟨(m-4)/8, by omega⟩
    have ht' : t + 1 ≠ 0 := by omega
    refine ⟨t^2+1, |t^3+t+2|, |t^2-2*t-1|, by positivity, abs_pos.mpr ?_, abs_pos.mpr ?_,
      by rw [sq_abs, sq_abs]; ring⟩
    · have e : t^3+t+2 = (t+1)*(t^2-t+2) := by ring
      rw [e]
      exact mul_ne_zero ht' (ne_of_gt (by nlinarith [sq_nonneg (2*t-1)]))
    · rcases (by omega : t ≤ -1 ∨ (0 ≤ t ∧ t ≤ 2) ∨ 3 ≤ t) with h | ⟨h1, h2⟩ | h
      · exact ne_of_gt (by nlinarith [sq_nonneg t])
      · exact ne_of_lt (by nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 (show t - 2 ≤ 0 by omega)])
      · exact ne_of_gt (by nlinarith [mul_nonneg (show (0:ℤ) ≤ t - 3 by omega) (show (0:ℤ) ≤ t - 2 by omega)])
  · obtain ⟨t, rfl⟩ : ∃ t, m = 16*t := ⟨m/16, by omega⟩
    refine ⟨t^2+5, |t^3+7*t-2|, t^2+2*t+11, by positivity, abs_pos.mpr ?_,
      by nlinarith [sq_nonneg (t+1)], by rw [sq_abs]; ring⟩
    rcases le_or_gt t 0 with h | h
    · exact ne_of_lt (by nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)])
    · exact ne_of_gt (by nlinarith [pow_pos h 3])
  · obtain ⟨t, rfl⟩ : ∃ t, m = 16*t - 8 := ⟨(m+8)/16, by omega⟩
    refine ⟨2*t^2+6, |2*(t^3-t^2+3*t-6)|, |2*(t^3+t^2+5*t+4)|, by positivity,
      abs_pos.mpr ?_, abs_pos.mpr ?_, by rw [sq_abs, sq_abs]; ring⟩
    · rcases le_or_gt t 1 with h | h
      · have h1 : t - 1 ≤ 0 := by linarith
        exact ne_of_lt (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h1])
      · have h2 : (0:ℤ) ≤ t - 2 := by omega
        exact ne_of_gt (by nlinarith [mul_nonneg (sq_nonneg t) h2, mul_nonneg h2 h2])
    · rcases le_or_gt t (-1) with h | h
      · have h1 : t + 1 ≤ 0 := by linarith
        exact ne_of_lt (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h1])
      · have h0 : (0:ℤ) ≤ t := by omega
        exact ne_of_gt (by nlinarith [mul_nonneg (sq_nonneg t) h0, sq_nonneg t])
