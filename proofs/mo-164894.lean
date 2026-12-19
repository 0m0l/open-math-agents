import OMAStatements.S_mo_164894
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem Ylift {C : Type*} [Category C] [Preadditive C] {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : OMA.S_mo_164894.SM i) (hp : OMA.S_mo_164894.SE p) : OMA.S_mo_164894.Lifts i p := by
  obtain ⟨r, hr⟩ := hi
  obtain ⟨s, hs⟩ := hp
  intro a b hab
  refine ⟨r ≫ a + (b - r ≫ a ≫ p) ≫ s, ?_, ?_⟩
  · simp only [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc, hr,
      Category.id_comp]
    rw [← hab, sub_self, Limits.zero_comp, add_zero]
  · simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, hs, Category.comp_id]
    abel

open CategoryTheory CategoryTheory.Limits ZeroObject in
theorem OMA.solution : type_of% @OMA.S_mo_164894.main := by
  intro C _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    refine ⟨X ⊞ Y, biprod.lift (𝟙 X) f, biprod.snd, ⟨biprod.fst, by simp⟩,
      ⟨biprod.inr, by simp⟩, by simp⟩
  · intro A B i
    refine ⟨fun hi X Y p hp => Ylift i p hi hp, fun h => ?_⟩
    have hp : OMA.S_mo_164894.SE (0 : A ⟶ 0) := ⟨0, (isZero_zero C).eq_of_tgt _ _⟩
    obtain ⟨d, hd, -⟩ := h A 0 (0 : A ⟶ 0) hp (𝟙 A) 0 ((isZero_zero C).eq_of_tgt _ _)
    exact ⟨d, hd⟩
  · intro X Y p
    refine ⟨fun hp A B i hi => Ylift i p hi hp, fun h => ?_⟩
    have hi : OMA.S_mo_164894.SM (0 : 0 ⟶ Y) := ⟨0, (isZero_zero C).eq_of_src _ _⟩
    obtain ⟨d, -, hd⟩ := h 0 Y (0 : 0 ⟶ Y) hi 0 (𝟙 Y) ((isZero_zero C).eq_of_src _ _)
    exact ⟨d, hd⟩
