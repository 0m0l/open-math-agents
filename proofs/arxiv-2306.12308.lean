import OMAStatements.S_arxiv_2306_12308

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht htM
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    simp
    nlinarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 hpos
  set s := Real.sqrt t with hsdef
  have hts : t = s ^ 2 := by rw [hsdef, Real.sq_sqrt ht]
  have hlog : Real.log t = 2 * Real.log s := by
    rw [hts, Real.log_pow]; norm_num
  have hlt : Real.log t ≤ 8 * M ^ 2 := (Real.log_le_iff_le_exp hpos).2 htM
  have hl1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs
  have hl4 : Real.log s ≤ 4 * M ^ 2 := by linarith
  rw [hlog, hts]
  rcases le_or_gt s 4 with h4 | h4
  · have h1 : s ^ 2 * Real.log s ≤ s ^ 2 * (s - 1) :=
      mul_le_mul_of_nonneg_left hl1 (sq_nonneg s)
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.2 hM2), sq_nonneg (s - 1),
      mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.2 h4)]
  · have hE := Real.exp_one_gt_d9
    have hE0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.log (s / Real.exp 1) ≤ s / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hs.ne' hE0.ne', Real.log_exp] at h2
    have h3 : Real.log s * Real.exp 1 ≤ s := by
      have : Real.log s ≤ s / Real.exp 1 := by linarith
      rwa [le_div_iff₀ hE0] at this
    have hlp : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    have h5 : Real.log s * 2.7 ≤ s := by nlinarith
    have h6 : Real.log s * (2 * s - 1) ≤ s ^ 2 - s := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.2 hM2),
      mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.2 hl4)]
