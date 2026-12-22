import OMAStatements.S_mo_311391

open AlgebraicGeometry CategoryTheory Opposite Pretriangulated
open CategoryTheory.Pretriangulated.Opposite
open OMA.S_mo_311391

namespace OMA.P_mo_311391

universe u

noncomputable local instance (C : Scheme.{u}) : HasDerivedCategory C.Modules :=
  HasDerivedCategory.standard C.Modules

/-- Negative-degree Ext between sheaves placed in degree zero vanishes. -/
lemma negativeHom_eq_zero {C : Scheme.{u}} (A B : C.Modules)
    (g : (DerivedCategory.singleFunctor C.Modules 0).obj A ⟶
      ((DerivedCategory.singleFunctor C.Modules 0).obj B)⟦(-1 : ℤ)⟧) : g = 0 := by
  have hB : (((DerivedCategory.singleFunctor C.Modules 0).obj B)⟦(-1 : ℤ)⟧).IsGE 1 :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 (-1) 1 (by omega)
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g 0 1 (by omega) inferInstance hB

end OMA.P_mo_311391

open OMA.P_mo_311391

theorem OMA.solution : type_of% @OMA.S_mo_311391.main := by
  intro C Y f omegaY omegaCD d
  letI := HasDerivedCategory.standard C.Modules
  let T := coneTriangle d
  let U := (triangleOpEquivalence _).functor.obj (op T)
  let F := extToStructureSheaf C
  have hT : T ∈ distTriang _ :=
    DerivedCategory.mappingCone_triangle_distinguished _
  have hU : U ∈ distTriang _ := op_distinguished T hT
  refine ⟨hT, ?_, fun n => F.homologySequenceComposableArrows₅_exact U hU n (n + 1) rfl⟩
  apply (F.homologySequence_mono_shift_map_mor₁_iff U hU (-1) 0 (by omega)).2
  apply AddCommGrpCat.ext
  intro x
  have hx : x = 0 :=
    negativeHom_eq_zero ((Scheme.Modules.pullback f).obj omegaY)
      (SheafOfModules.unit C.ringCatSheaf) x
  simp [hx]
