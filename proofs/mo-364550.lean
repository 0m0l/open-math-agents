import OMAStatements.S_mo_364550
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_364550.main := by
  intro C _ U A a f ha h
  have h2 : f ≫ a = 𝟙 A := by
    rw [← cancel_epi a, ← Category.assoc, h, Category.id_comp, Category.comp_id]
  exact ⟨⟨f, h, h2⟩, h2⟩
