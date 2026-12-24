import OMAStatements.S_mo_318900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318900.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b1 b3 h10 h20 h30 x y h1 h3 hr my hb hb3
    have a : h10 = 0 := by omega
    have b : h30 ≤ 1 := by omega
    subst a
    omega
  · exact ⟨0, 4, 0, 0, 2, -24, -1, by norm_num⟩
  · intro x y
    exact ⟨by ring, fun h1 h2 => by omega, fun h => by omega⟩
  · intro x y h1 h2
    omega
