import OMAStatements.S_mo_406510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  haveI := hμ
  have key : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Matrix.star_apply] at h00
    have h2 := congrArg norm h00
    rw [norm_mul, RCLike.norm_conj, norm_one] at h2
    rw [Matrix.trace_fin_one]
    nlinarith [norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)]
  simp only [key]
  simp
