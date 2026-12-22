import OMAStatements.S_mo_407696
import Mathlib

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_407696.main := by
  refine ⟨{
    toFun := fun x => ⟨Real.arctan x, Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    invFun := fun y => Real.tan y.1
    left_inv := fun x => Real.tan_arctan x
    right_inv := fun y => Subtype.ext (Real.arctan_tan y.2.1 y.2.2)
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }⟩
  · intro x
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (Real.contDiff_arctan.contMDiff) x
  · intro y
    show ContMDiffAt _ _ _ (fun y : (OMA.S_mo_407696.interval : TopologicalSpace.Opens ℝ) => Real.tan y.1) y
    rw [contMDiffAt_subtype_iff]
    apply ContDiffAt.contMDiffAt
    rw [Real.contDiffAt_tan]
    exact (Real.cos_pos_of_mem_Ioo y.2).ne'
