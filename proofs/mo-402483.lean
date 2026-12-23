import OMAStatements.S_mo_402483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hpos hf hg
  have hne : f x ≠ 0 := ne_of_gt hpos
  refine ⟨?_, ?_, ?_⟩
  · exact hf.inv hne
  · have h := (hg.neg).div (hf.pow 2) (pow_ne_zero 2 hne)
    refine HasDerivAt.congr_deriv h ?_
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp
    ring
  · have h3 : 0 < (f x) ^ 3 := by positivity
    rw [le_div_iff₀ h3, zero_mul, sub_nonneg]
