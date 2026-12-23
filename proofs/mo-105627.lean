import OMAStatements.S_mo_105627

open OMA.S_mo_105627
open scoped Matrix ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_105627.main := by
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  have hs : spectrum ℂ a = {1} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_not, Matrix.det_fin_two]
    norm_num [a, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, mul_eq_zero, sub_eq_zero]
  have hr : spectralRadius ℂ a = 1 := by
    rw [spectralRadius, hs, iSup_singleton]
    simp
  refine ⟨a, 1, 1, by rw [hr]; exact zero_lt_one, ?_, ?_, ?_⟩
  · ext z
    simp [psp, hs, hr]
    intro hz
    subst z
    simp
  · unfold IsRiesz
    simp [← spectrum.mem_iff, hs]
  · simp only [sub_self, mul_zero, one_smul, zero_add]
    intro h
    have he := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h
    norm_num [a, Matrix.one_apply] at he
