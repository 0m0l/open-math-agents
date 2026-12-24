import OMAStatements.S_mo_422214
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_422214.main := by
  refine ⟨⟨inferInstance, inferInstance⟩, ?_, ?_, ?_⟩
  · intro I _ R s hs
    exact ⟨isLimitOfPreserves Scheme.Spec.{0} hs.op⟩
  · intro I _ D haff
    have hhas : HasLimit D := by
      let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec.{0} :=
        D.whiskerLeft ΓSpec.adjunction.unit
      have (i : I) : IsIso (α.app i) := IsAffine.affine
      have : IsIso α := NatIso.isIso_of_isIso_app α
      have : HasLimit ((D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec.{0}) :=
        ⟨⟨⟨_, isLimitOfPreserves Scheme.Spec.{0} (limit.isLimit (D ⋙ Scheme.Γ.rightOp))⟩⟩⟩
      exact hasLimit_of_iso (asIso α).symm
    refine ⟨hhas, fun c hc => Scheme.isAffine_of_isLimit c hc⟩
  · intro I _ _ D _ _ _ c hc
    exact ⟨fun i => isAffineHom_π_app D c hc i, nonempty_isColimit_Γ_mapCocone D c hc⟩
