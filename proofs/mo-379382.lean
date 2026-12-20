import OMAStatements.S_mo_379382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h, hd⟩
    linear_combination (b + 2*a*r)*hd - 4*a*h
  · intro h
    refine ⟨-b / (2*a), ?_, ?_⟩
    · field_simp [ha]
      grind
    · field_simp [ha]
      <;> ring
