import OMAStatements.S_arxiv_2503_00991
import Mathlib
open OMA.S_arxiv_2503_00991 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    ext <;> simp [advect, rotate, perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub,
      Real.sin_sub] <;> ring
  · intro α β ux uy v
    ext <;> simp [divergence, rotate, perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub,
      Real.sin_sub] <;> ring
  · intro α z d dp vz hd hdp
    have e : verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z =
        Real.cos α * verticalVelocity d z - Real.sin α * verticalVelocity dp z := by
      unfold verticalVelocity
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [e]
    ext <;> simp [rotate, perpendicular, Real.cos_neg, Real.sin_neg] <;> ring
