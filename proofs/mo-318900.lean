import OMAStatements.S_mo_318900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318900.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b₁ b₃ h10 h20 h30 c1c2 c1cube hb1 hb3 hhrr hmy h1 h3
    have hh10 : h10 = 0 := by omega
    have hh30 : h30 ≤ 1 := by omega
    have hc12 : 0 ≤ c1c2 := by omega
    have hc13 : 0 ≤ c1cube := by omega
    exact ⟨hc12, hc13, by omega⟩
  · exact ⟨0, 4, 0, 0, 2, -24, -1, rfl, rfl, by omega, by omega, by norm_num, by norm_num, by norm_num⟩
  · intro c1c2 c1cube
    exact ⟨by ring, fun h1 h2 ↦ by omega, fun h ↦ by omega⟩
  · intro c1c2 c1cube h1 h2
    omega
