import OMAStatements.S_mo_379382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (-4*a) * h1 + (2*a*r + b) * h2
  · intro h
    refine ⟨-b/(2*a), ?_, ?_⟩
    · have key : a*(-b/(2*a))^2+b*(-b/(2*a))+c = -(b^2-4*a*c)/(4*a) := by
        field_simp
        ring
      rw [key, h]
      simp
    · field_simp
      ring
