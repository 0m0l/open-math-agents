import OMAStatements.S_mo_416950
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_416950.main := by
  refine ⟨fun C _ x u y f => ⟨⟨Over.mk (f ≫ u.hom), Over.homMk f, rfl, by simp⟩, trivial, ?_⟩,
    fun C _ x => ⟨yoneda.obj x, fun _ => .refl _, fun _ _ => rfl⟩,
    fun G _ => ⟨Groupoid.invEquivalence G, fun _ => rfl, fun f => (Category.id_comp _).trans (Category.comp_id _)⟩⟩
  rintro ⟨⟨a, ⟨⟩, b⟩, φ, h, hφ⟩ -
  obtain rfl : a = y := h
  have e : φ.left = f := by simpa using hφ
  obtain rfl : b = f ≫ u.hom := by rw [← e]; exact (Over.w φ).symm
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Over.OverMorphism.ext e)))
