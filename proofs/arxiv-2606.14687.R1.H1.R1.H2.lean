import OMAReductions.R_arxiv_2606_14687_R1_H1_R1

-- Step arxiv-2606.14687.R1.H1.R1.H2: the characteristic integral of a centred real Gaussian
-- at t = 1, from Mathlib's charFun_gaussianReal.

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : OMA.R_arxiv_2606_14687_R1_H1_R1.H2 := by
  intro v
  have h := charFun_gaussianReal (μ := 0) (v := v) 1
  rw [charFun_apply_real] at h
  simp only [Complex.ofReal_one, one_mul, mul_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    one_pow] at h
  simp_rw [mul_comm Complex.I]
  rw [h]
  congr 1
  push_cast
  ring
