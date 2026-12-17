import OMAStatements.S_mo_90655
import Mathlib
open CategoryTheory Rep in
theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  haveI : Fintype H := Fintype.ofFinite H
  haveI : S.FiniteIndex := Subgroup.finiteIndex_of_finite
  refine ⟨⟨Rep.indResAdjunction k S.subtype⟩, ⟨Rep.resIndAdjunction k S⟩,
    ⟨Rep.indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have hco : FiniteDimensional k (coind S.subtype A).V := by
    show FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨?_, hco⟩
  let e : (ind S.subtype A).V ≃ₗ[k] (coind S.subtype A).V := LinearEquiv.ofLinear (Rep.indToCoind A) (Rep.coindToInd A)
    (Rep.coindToInd_indToCoind A) (Rep.indToCoind_coindToInd A)
  exact LinearEquiv.finiteDimensional e.symm
