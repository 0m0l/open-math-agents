import OMAStatements.S_mo_441973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  have h := (hasDerivAt_id (0 : ℝ)).pow 2
  have h₂ : HasDerivAt (fun x : ℝ => x^2) 0 0 := by aesop
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · simpa using (h₂.mul ((hasDerivAt_id (0 : ℝ)).sub_const 1)).const_sub (0 : ℝ)
  · simpa using h₂
