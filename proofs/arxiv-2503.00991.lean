import OMAStatements.S_arxiv_2503_00991
import Mathlib

open OMA.S_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    apply Prod.ext <;>
      simp [advect, rotate, perpendicular, Real.cos_add, Real.sin_add,
        Real.cos_sub, Real.sin_sub, smul_eq_mul] <;> ring
  · intro α β ux uy v
    apply Prod.ext <;>
      simp [divergence, rotate, perpendicular, Real.cos_add, Real.sin_add,
        Real.cos_sub, Real.sin_sub, smul_eq_mul] <;> ring
  · intro α z d dp vz hd hdp
    unfold verticalVelocity
    rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    apply Prod.ext <;>
      simp [rotate, perpendicular, Real.cos_neg, Real.sin_neg, smul_eq_mul] <;> ring
