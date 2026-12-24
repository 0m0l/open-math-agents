import OMAStatements.S_mo_475111
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_475111.main := by
  intro C _ _ M μ η₁ η₂ h₁ h₂
  rw [← cancel_epi (ρ_ (𝟙_ C)).hom, ← rightUnitor_naturality,
    ← h₂, ← Category.assoc, ← whisker_exchange, Category.assoc, h₁,
    leftUnitor_naturality, unitors_equal]
