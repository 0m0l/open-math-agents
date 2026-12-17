import OMAStatements.S_mo_376132
import Mathlib

/-!
Take u = up = un = 0. All the equations hold trivially, while the positivity set
of u is empty and Ioo (-1) 1 is not.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_zero_fun, HasCompactSupport.zero,
    fun _ => ⟨le_rfl, le_rfl, by simp⟩, fun _ _ => by simp, fun _ _ => by simp,
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num), ?_⟩
  intro h
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  rw [h] at h0
  simp at h0
