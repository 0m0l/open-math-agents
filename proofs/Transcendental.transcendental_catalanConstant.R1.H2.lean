import OMAReductions.R_Transcendental_transcendental_catalanConstant_R1

/-!
If Catalan's constant and π are algebraically independent over ℚ, then
Catalan's constant is transcendental over ℚ: any member of an algebraically
independent family is transcendental (`AlgebraicIndependent.transcendental`),
applied to index 0 of the family `![catalanConstant, π]`.
-/

theorem OMA.solution : OMA.R_Transcendental_transcendental_catalanConstant_R1.H2 := by
  intro h
  simpa using h.transcendental 0
