import OMAStatements.S_mo_360814
import Mathlib

namespace OMA.P360814

/-- An embedding of a normal field `L` into the algebraic closure, as an automorphism of `L`. -/
noncomputable def tau (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ L]
    (x : L →ₐ[ℚ] AlgebraicClosure ℚ) : L ≃ₐ[ℚ] L :=
  x.restrictNormal' L

theorem tau_apply (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ L]
    (x : L →ₐ[ℚ] AlgebraicClosure ℚ) (l : L) : ((tau L x l : L) : AlgebraicClosure ℚ) = x l := by
  exact AlgHom.restrictNormal_commutes x L l

theorem tau_comp (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ L]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    tau L (g.symm.toAlgHom.comp x) = g.symm.restrictNormal L * tau L x := by
  ext l
  rw [tau_apply, AlgEquiv.mul_apply]
  have := AlgEquiv.restrictNormal_commutes g.symm L (tau L x l)
  simp only [IntermediateField.algebraMap_apply] at this
  rw [this, tau_apply]
  rfl

end OMA.P360814

open OMA.P360814 in
theorem OMA.solution : type_of% @OMA.S_mo_360814.main := by
  intro p _ L _ _ η r χ hχ
  haveI : Normal ℚ L := IsGalois.to_normal
  refine ⟨fun x => ((η (tau L x))⁻¹ : ℚ_[p]ˣ), ?_, ?_⟩
  · intro h
    have := congrFun h L.val
    exact Units.ne_zero _ this
  · intro g x
    dsimp only
    rw [hχ g, tau_comp]
    have hs : g.symm.restrictNormal L = (g.restrictNormal L)⁻¹ :=
      map_inv (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := AlgebraicClosure ℚ) L) g
    rw [hs, map_mul, map_inv, mul_inv, inv_inv, Units.val_mul, Units.val_mul]
    ring
