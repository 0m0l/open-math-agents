import OMAStatements.S_mo_90655
import Mathlib

open CategoryTheory Rep

universe u

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  have : Fintype H := Fintype.ofFinite H
  refine ⟨⟨indResAdjunction k S.subtype⟩, ⟨resIndAdjunction k S⟩, ⟨indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have hc : FiniteDimensional k (coind S.subtype A).V := by
    show FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨?_, hc⟩
  exact LinearEquiv.finiteDimensional ((forget₂ (Rep k H) (ModuleCat k)).mapIso (indCoindIso A)).toLinearEquiv.symm
