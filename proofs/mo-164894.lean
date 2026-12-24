import OMAStatements.S_mo_164894
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.lift_aux {C : Type*} [Category C] [Preadditive C] {A B X Y : C}
    (i : A ⟶ B) (p : X ⟶ Y) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) (a : A ⟶ X) (b : B ⟶ Y) (h : a ≫ p = i ≫ b) :
    ∃ d : B ⟶ X, i ≫ d = a ∧ d ≫ p = b := by
  refine ⟨r ≫ a + (b - r ≫ a ≫ p) ≫ s, ?_, ?_⟩
  · simp only [Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub,
      ← Category.assoc, hr, Category.id_comp]
    rw [h]
    simp
  · simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, hs,
      Category.comp_id]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_164894.main := by
  intro C _ _ _ _
  open ZeroObject in
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    exact ⟨X ⊞ Y, biprod.lift (𝟙 X) f, biprod.snd, ⟨biprod.fst, by simp⟩,
      ⟨biprod.inr, by simp⟩, by simp⟩
  · intro A B i
    constructor
    · rintro ⟨r, hr⟩ X Y p ⟨s, hs⟩ a b h
      exact OMA.lift_aux i p r hr s hs a b h
    · intro H
      obtain ⟨d, hd, -⟩ := H A 0 (0 : A ⟶ 0) ⟨0, (isZero_zero C).eq_of_tgt _ _⟩
        (𝟙 A) 0 ((isZero_zero C).eq_of_tgt _ _)
      exact ⟨d, hd⟩
  · intro X Y p
    constructor
    · rintro ⟨s, hs⟩ A B i ⟨r, hr⟩ a b h
      exact OMA.lift_aux i p r hr s hs a b h
    · intro H
      obtain ⟨d, -, hd⟩ := H 0 Y (0 : 0 ⟶ Y) ⟨0, (isZero_zero C).eq_of_src _ _⟩
        0 (𝟙 Y) ((isZero_zero C).eq_of_src _ _)
      exact ⟨d, hd⟩
