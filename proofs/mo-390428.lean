import OMAStatements.S_mo_390428
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  intro C _ _ X Y f ⟨i, hi⟩ a h
  have e : i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom = a ≫ i ≫ f := by
    rw [rightUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, rightUnitor_naturality, ← unitors_equal, ← unitors_inv_equal,
      leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  have key : a ≫ (i ≫ f) = 𝟙 _ ≫ (i ≫ f) := by
    rw [← e, h, Category.id_comp]
  exact (cancel_mono _).1 key
