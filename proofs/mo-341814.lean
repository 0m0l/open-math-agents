import OMAStatements.S_mo_341814
import Mathlib

theorem OMA.W3011.mo341814.real (L : OMA.S_mo_341814.LineBundleData ℂ) :
    OMA.S_mo_341814.HasRealStructure L := by
  refine ⟨{ aWeight := L.aWeight, bWeight := L.bWeight, transition := 1,
            aPower := L.aPower, bPower := L.bPower, equivariant := L.equivariant }, ?_⟩
  refine ⟨L.transition, 1, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_341814.complexify]
  · simp [OMA.S_mo_341814.complexify]
  · simp [OMA.S_mo_341814.complexify]
  · simp [OMA.S_mo_341814.complexify]
  · simp [OMA.S_mo_341814.complexify]

theorem OMA.solution : type_of% @OMA.S_mo_341814.main :=
  ⟨OMA.W3011.mo341814.real, OMA.W3011.mo341814.real _⟩
