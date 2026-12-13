import OMAStatements.S_mo_119513
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_119513.main := by
  intro C _ _ _ _ X₁ X₁' X₂ X₂' e₁ e₂ f
  let φ := CochainComplex.mappingCone.trianglehMapOfHomotopy (OMA.S_mo_119513.squareHomotopy e₁ e₂ f)
  have h1 : IsIso φ.hom₁ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₁).hom
    infer_instance
  have h2 : IsIso φ.hom₂ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₂).hom
    infer_instance
  have h3 : IsIso φ.hom₃ := Pretriangulated.isIso₃_of_isIso₁₂ φ
    (HomotopyCategory.mappingCone_triangleh_distinguished _)
    (HomotopyCategory.mappingCone_triangleh_distinguished _) h1 h2
  have h4 : (MorphismProperty.isomorphisms _).inverseImage
      (HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (CochainComplex.mappingCone.mapOfHomotopy (OMA.S_mo_119513.squareHomotopy e₁ e₂ f)) := h3
  rw [HomotopyCategory.inverseImage_quotient_isomorphisms] at h4
  exact h4
