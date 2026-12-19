-- Upstream: statements/mo-455658.lean (declaration OMA.S_mo_455658.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_455658
import Mathlib

open OMA.S_mo_455658

theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have hg : Function.Injective (TensorProduct.mk R K M 1) := by
    have : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R K M 1) :=
      (isLocalizedModule_iff_isBaseChange (nonZeroDivisors R) K _).mpr (TensorProduct.isBaseChange R M K)
    exact (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors R) _).mpr
      fun c => Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr (nonZeroDivisors.coe_ne_zero c))
  have hinj : Function.Injective f := by
    intro x y hxy
    apply hg
    apply hf
    simp [hxy]
  exact ⟨hinj, LinearMap.ker_eq_bot.mpr hinj⟩
