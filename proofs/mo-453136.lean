import OMAStatements.S_mo_453136
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_453136.main := by
  intro X Y Z f g _ _ _ _ hg U hU
  letI := (f.app U).hom.toAlgebra
  letI := (g.app (f ⁻¹ᵁ U)).hom.toAlgebra
  letI := ((g.app (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  haveI : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(Z, g ⁻¹ᵁ (f ⁻¹ᵁ U)) := .of_algebraMap_eq fun _ => rfl
  haveI := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(Y, U) Γ(Z, g ⁻¹ᵁ (f ⁻¹ᵁ U)) := IsFinite.finite_app (g ≫ f) U hU
  have := Module.Finite.of_injective (IsScalarTower.toAlgHom Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(Z, g ⁻¹ᵁ (f ⁻¹ᵁ U))).toLinearMap (hg _)
  exact Module.Finite.finiteType (R := Γ(Y, U)) (A := Γ(X, f ⁻¹ᵁ U))
