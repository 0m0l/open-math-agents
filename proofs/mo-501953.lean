import OMAStatements.S_mo_501953
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_501953.main := by
  intro C _
  refine ⟨_, Equiv.refl _, {p | p.1.1 = p.2}, {p | p.1.2.1 = p.2}, {p | p.2 = ⟨p.1, p.1, 𝟙 p.1⟩},
    {p | ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), p.1 = ⟨X,Y,f⟩ ∧ p.2.1 = ⟨Y,Z,g⟩ ∧ p.2.2 = ⟨X,Z,f ≫ g⟩},
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, ?_⟩
  intro X Y Z f g h
  simp only [Equiv.refl_apply, Set.mem_setOf_eq]
  constructor
  · rintro ⟨X', Y', Z', f', g', h1, h2, h3⟩
    simp only [Sigma.mk.inj_iff] at h1 h2 h3
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    obtain ⟨-, h3⟩ := h3
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact (eq_of_heq h3.2).symm
  · rintro rfl
    exact ⟨X, Y, Z, f, g, rfl, rfl, rfl⟩
