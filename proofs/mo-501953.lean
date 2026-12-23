import OMAStatements.S_mo_501953
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_501953.main := by
  intro C _
  refine ⟨(Σ X Y : C, X ⟶ Y), Equiv.refl _, {p | p.1.1 = p.2}, {p | p.1.2.1 = p.2},
    {p | p.2 = ⟨p.1, p.1, 𝟙 p.1⟩},
    {p | ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), p.1 = ⟨X,Y,f⟩ ∧ p.2.1 = ⟨Y,Z,g⟩ ∧ p.2.2 = ⟨X,Z,f ≫ g⟩},
    fun a X => Iff.rfl, fun a Y => Iff.rfl, fun X a => Iff.rfl, fun a b c => Iff.rfl, fun X Y Z f g h => ?_⟩
  constructor
  · rintro ⟨X', Y', Z', f', g', h1, h2, h3⟩
    simp only [Equiv.refl_apply] at h1 h2 h3
    cases h1
    cases h2
    cases h3
    rfl
  · rintro rfl
    exact ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩
