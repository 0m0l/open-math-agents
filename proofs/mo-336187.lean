import OMAStatements.S_mo_336187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M B bracket
  constructor
  · rintro ⟨hsym, hinv⟩
    have a := hinv ![1,0] ![0,1] ![0,1]
    have b := hinv ![1,0] ![0,1] ![1,0]
    have c := hsym ![1,0] ![0,1]
    simp [B, bracket] at a b c
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2 : ℂ) * b + (1/2 : ℂ) * c
    · linear_combination (1/2 : ℂ) * b - (1/2 : ℂ) * c
    · linear_combination a
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩
    · simp only [B, h1, h2, h3]; ring
    · simp [B, bracket, h1, h2, h3]
