import OMAStatements.S_mo_334058
import Mathlib

open OMA.S_mo_334058


theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨fun x => by simp, (MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)).mpr (Or.inl rfl), ?_⟩
  rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)]; simp
