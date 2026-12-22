import OMAStatements.S_mo_173222
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_173222.main := by
  intro C _ R S L F η _ _ adj
  have key : ∀ {A B X : C} (s : A ⟶ B),
      (fun g : F.obj B ⟶ X => F.map s ≫ g) =
        (adj.homEquiv A X).symm ∘ (fun k : B ⟶ L.obj X => s ≫ k) ∘ (adj.homEquiv B X) := by
    intro A B X s
    funext g
    simp [Adjunction.homEquiv_naturality_left_symm]
  constructor
  · intro h A B s hs X hX
    rw [key s, Equiv.comp_bijective, Equiv.bijective_comp]
    exact h X hX s hs
  · intro h X hX A B s hs
    have hb := h s hs X hX
    rw [key s, Equiv.comp_bijective, Equiv.bijective_comp] at hb
    exact hb
