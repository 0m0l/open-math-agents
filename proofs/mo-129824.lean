import OMAStatements.S_mo_129824
import Mathlib

open CategoryTheory Abelian

theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  simp only [Ext.precomp, Ext.postcomp, Ext.bilinearComp_apply_apply, AddMonoidHom.flip_apply]
  exact Ext.comp_assoc _ _ _ _ h₁' (by omega)
