import OMAStatements.S_mo_508331
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open OMA.S_mo_508331

theorem OMA.solution : type_of% @OMA.S_mo_508331.main := by
  intro H _ _ _ V hV
  letI : CompleteSpace V := completeSpace_coe_iff_isComplete.mpr hV.isComplete
  refine ⟨V.orthogonalProjectionOnto, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact sub_eq_zero.mp (by
      simpa only [inner_sub_left, Submodule.coe_orthogonalProjectionOnto_apply] using V.starProjection_inner_eq_zero u v v.property) |>.symm
  · intro Q hQ
    funext u
    apply Subtype.ext
    change (Q u : H) = V.starProjection u
    symm
    apply V.eq_starProjection_of_mem_of_inner_eq_zero (Q u).property
    intro w hw
    rw [inner_sub_left, hQ u ⟨w, hw⟩, sub_self]
  · intro u
    exact V.orthogonalProjectionOnto_mem_subspace_eq_self (V.orthogonalProjectionOnto u)
  · exact V.norm_starProjection_apply_le
  · exact V.inner_starProjection_left_eq_right
