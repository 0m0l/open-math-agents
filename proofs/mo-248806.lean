import OMAStatements.S_mo_248806
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  dsimp
  constructor
  · intro k hk h
    rcases h with ⟨hc, hb⟩
    by_cases hke : k = 1
    · subst k
      simp at hc
    · have hlt : 1 < k := by omega
      have hbad := hb 1 (by omega)
      simp [hke] at hbad
  · constructor
    · simp
    · simp
      grind
