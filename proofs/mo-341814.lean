import OMAStatements.S_mo_341814

open OMA.S_mo_341814

namespace OMA.P_mo_341814

theorem hasRealStructure (L : LineBundleData ℂ) : HasRealStructure L := by
  have hWeight := L.equivariant
  refine ⟨characterLine ℝ (L.aWeight + 4 * L.aPower), ?_⟩
  refine ⟨1, L.transition⁻¹, L.aPower, -L.bPower, rfl, ?_, ?_, ?_, ?_⟩
  · change L.aWeight + 4 * L.aPower = L.bWeight + 6 * (-L.bPower)
    omega
  · exact zero_add _
  · change 0 = L.bPower + -L.bPower
    simp
  · simp [complexify, characterLine]

end OMA.P_mo_341814

theorem OMA.solution : type_of% @OMA.S_mo_341814.main :=
  ⟨OMA.P_mo_341814.hasRealStructure, OMA.P_mo_341814.hasRealStructure hodgeLine⟩
