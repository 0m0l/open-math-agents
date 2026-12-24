import OMAStatements.S_mo_199774
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open OMA.S_mo_199774

theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply PiTensorProduct.ext
    ext v
    simp [diagAction]
  · intro g₁ g₂
    apply PiTensorProduct.ext
    ext v
    simp [diagAction, PiTensorProduct.map_tprod]
  · apply PiTensorProduct.ext
    ext v
    simp [permAction]
    rfl
  · intro σ τ
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, permAction,
      LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
    rfl
  · intro g σ
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, diagAction, permAction,
      LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
