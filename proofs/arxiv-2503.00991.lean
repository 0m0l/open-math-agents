import OMAStatements.S_arxiv_2503_00991

open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    apply Prod.ext <;>
    · simp only [advect, rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      ring
  · intro α β ux uy v
    apply Prod.ext <;>
    · simp only [divergence, rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      ring
  · intro α z d dp vz hd hdp
    have hlin : verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z =
        Real.cos α * verticalVelocity d z - Real.sin α * verticalVelocity dp z := by
      unfold verticalVelocity
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hlin]
    apply Prod.ext <;>
    · simp only [rotate, perpendicular, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.cos_neg, Real.sin_neg]
      ring
