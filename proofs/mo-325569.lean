import OMAStatements.S_mo_325569
import Mathlib
-- Credit: @pankajarm
universe u
open CategoryTheory Bicategory

theorem OMA.cells325 {C : Type u} [Bicategory.{u,u} C] (h3 : ∀ (a b : C) (f g : a ⟶ b),
      ∃ (z : C) (q : b ⟶ z), Nonempty (f ≫ q ≅ g ≫ q))
    (h4 : ∀ (a b : C) (f g : a ⟶ b) (α β : f ⟶ g), ∃ (z : C) (q : b ⟶ z), α ▷ q = β ▷ q)
    {a b : C} {f g : a ⟶ b} (α β : f ⟶ g) :
    ∃ (z : C) (q : b ⟶ z), IsIso (α ▷ q) ∧ α ▷ q = β ▷ q := by
  obtain ⟨z1, q1, ⟨φ⟩⟩ := h3 a b f g
  obtain ⟨z2, q2, hq2⟩ := h4 a z1 (f ≫ q1) (f ≫ q1) (α ▷ q1 ≫ φ.inv) (𝟙 _)
  have hiso2 : IsIso ((α ▷ q1) ▷ q2) := by
    have : (α ▷ q1) ▷ q2 = φ.hom ▷ q2 := by
      have e : α ▷ q1 = (α ▷ q1 ≫ φ.inv) ≫ φ.hom := by simp
      rw [e, comp_whiskerRight, hq2, id_whiskerRight, Category.id_comp]
    rw [this]; infer_instance
  have hiso12 : IsIso (α ▷ (q1 ≫ q2)) := by
    rw [whiskerRight_comp]; infer_instance
  obtain ⟨z3, q3, hq3⟩ := h4 a z2 (f ≫ (q1 ≫ q2)) (g ≫ (q1 ≫ q2)) (α ▷ (q1 ≫ q2)) (β ▷ (q1 ≫ q2))
  refine ⟨z3, (q1 ≫ q2) ≫ q3, ?_, ?_⟩
  · rw [whiskerRight_comp]; infer_instance
  · rw [whiskerRight_comp (η := α), whiskerRight_comp (η := β), hq3]

theorem OMA.sol325 (C : Type u) [Bicategory.{u,u} C] [Bicategory.Strict C] :
    OMA.S_mo_325569.TwoFiltered C ↔
      ∀ s : OMA.S_mo_325569.Shape, Function.Surjective (OMA.S_mo_325569.restrict C s) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ s
    cases s with
    | empty => intro d; exact ⟨⟨d, h1.some⟩, rfl⟩
    | objects =>
      rintro ⟨a, b⟩
      obtain ⟨z, ⟨pq⟩⟩ := h2 a b
      exact ⟨⟨⟨a, b⟩, ⟨z, pq⟩⟩, rfl⟩
    | arrows =>
      rintro ⟨a, b, f, g⟩
      obtain ⟨z, q, ⟨φ⟩⟩ := h3 a b f g
      exact ⟨⟨⟨a, b, f, g⟩, ⟨z, g ≫ q, q, φ, Iso.refl _⟩⟩, rfl⟩
    | cells =>
      rintro ⟨a, b, f, g, α, β⟩
      obtain ⟨z, q, hiso, heq⟩ := OMA.cells325 h3 h4 α β
      exact ⟨⟨⟨a, b, f, g, α, β⟩, ⟨z, g ≫ q, q, asIso (α ▷ q), Iso.refl _,
        ⟨by simp, by simp [heq]⟩⟩⟩, rfl⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨_, c⟩, _⟩ := h .empty PUnit.unit
      exact ⟨c⟩
    · intro a b
      obtain ⟨⟨_, ⟨z, pq⟩⟩, hd⟩ := h .objects ⟨a, b⟩
      cases hd
      exact ⟨z, ⟨pq⟩⟩
    · intro a b f g
      obtain ⟨⟨_, ⟨z, p, q, i, j⟩⟩, hd⟩ := h .arrows ⟨a, b, f, g⟩
      cases hd
      exact ⟨z, q, ⟨i ≪≫ j.symm⟩⟩
    · intro a b f g α β
      obtain ⟨⟨_, ⟨z, p, q, i, j, ⟨e1, e2⟩⟩⟩, hd⟩ := h .cells ⟨a, b, f, g, α, β⟩
      cases hd
      refine ⟨z, q, ?_⟩
      rw [← cancel_mono j.hom, e1, e2]

theorem OMA.solution : type_of% @OMA.S_mo_325569.main := fun C _ _ => OMA.sol325 C
