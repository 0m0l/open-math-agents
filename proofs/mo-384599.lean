import OMAStatements.S_mo_384599
import Mathlib
open InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_384599.main := by
  intro H _ _ _ F
  refine ⟨fun V _ => V.starProjection ((toDual ℝ H).symm F), fun V _ => ⟨by simp, fun v hv => ?_, fun w hw hh => (V.eq_starProjection_of_mem_of_inner_eq_zero hw fun v hv => by simp [inner_sub_left, hh v hv]).symm⟩, fun V W _ _ => by simpa using (V.starProjection - W.starProjection).le_opNorm ((toDual ℝ H).symm F)⟩
  rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.2 hv, toDual_symm_apply]
