import OMAStatements.S_mo_255022

open OMA.S_mo_255022

theorem D7Scalar.whole : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h₁ h₂
  constructor
  · have hm : q * y * x = q * x * y := by ring
    dsimp [S]
    simp only [hm]
    field_simp [h₁, h₂] <;> ring
  · ring

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := D7Scalar.whole
