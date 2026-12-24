import OMAStatements.S_mo_278779
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  refine ⟨fun E _ _ x y a h => h a, fun a ha => ?_⟩
  refine ⟨((1:ℝ), (0:ℝ)), (1/a, 2/a), ?_, ?_⟩
  · simp only [Prod.norm_def, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, smul_eq_mul, Real.norm_eq_abs]
    rw [show a * (1/a) = 1 by field_simp, show a * (2/a) = 2 by field_simp]
    norm_num [abs_of_pos]
  · intro h
    have := h (a/10)
    simp only [Prod.norm_def, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, smul_eq_mul, Real.norm_eq_abs] at this
    rw [show a / 10 * (1/a) = 1/10 by field_simp, show a/10 * (2/a) = 1/5 by field_simp; ring] at this
    norm_num [abs_of_pos] at this
