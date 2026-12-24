import OMAStatements.S_mo_491712
import Mathlib
open OMA.S_mo_491712

theorem OMA.solution : type_of% @OMA.S_mo_491712.main := by
  refine ⟨by ext <;> norm_num [gen], fun ⟨x, y⟩ => ⟨(x+y)/2, (x-y)/2, by ext <;> simp [gen] <;> ring⟩, fun ⟨x, y⟩ h => by simpa [Prod.ext_iff] using h, by ext i j; fin_cases i <;> fin_cases j <;> rfl, by norm_num [gram, Matrix.det_fin_two], by simp [action, gen], fun X a => by simp [action], fun ⟨f, h⟩ => ?_⟩
  have hh := congrArg f (show !![(0:ℝ),0;0,1] * !![1,0;0,0] = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [map_mul, map_zero, h !![1,0;0,0] _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [gram, Matrix.mul_apply, Fin.sum_univ_two])] at hh
  have := f.injective ((Matrix.conjTranspose_mul_self_eq_zero.1 (by rwa [Matrix.conjTranspose_eq_transpose_of_trivial])).trans (map_zero f).symm)
  simpa using congrFun₂ this 0 0
