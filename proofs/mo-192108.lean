import OMAStatements.S_mo_192108
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  set R := ↥(Subring.center A)
  rcases Module.exists_finite_presentation R A with ⟨P, _, _, _, _, f, surjf⟩
  let S := f.shortComplexKer
  have hS := LinearMap.shortExact_shortComplexKer surjf
  have proj := ModuleCat.projective_of_categoryTheory_projective S.X₂
  have hfree : Module.Free R (LinearMap.ker f) := inferInstance
  have hK : Projective S.X₁ := by
    change Projective (ModuleCat.of R (LinearMap.ker f))
    exact (IsProjective.iff_projective _).mp inferInstance
  have h1 : HasProjectiveDimensionLT S.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp hK
  have h3 : HasProjectiveDimensionLT S.X₃ 2 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, hS.hasProjectiveDimensionLT_X₃_iff 0 proj]
    exact h1
  have : HasProjectiveDimensionLE (ModuleCat.of R A) 1 := h3
  exact (projectiveDimension_le_iff _ 1).mpr this
