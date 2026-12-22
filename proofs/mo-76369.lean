import OMAStatements.S_mo_76369
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem OMA.solution : type_of% @OMA.S_mo_76369.main := by
  intro C D A B A' B' X Y i j k l _ _ _ _ a b a' b' P Q u v s t hs ht he
  obtain ⟨f,hf⟩ := he (v.symm ≪≫ u)
  let w := t ≪≫ f
  have hw : j ≫ w.hom = u.hom ≫ l := by
    dsimp [w]
    rw [← Category.assoc, ht, Category.assoc, hf]
    simp
  have h : i ≫ s.hom ≫ a' = j ≫ w.hom ≫ b' := by
    rw [← Category.assoc, hs, Category.assoc, Q.w, ← Category.assoc, ← hw, Category.assoc]
  have si : k ≫ s.inv = u.inv ≫ i := by
    rw [← cancel_epi u.hom, ← Category.assoc, ← hs]
    simp
  have wi : l ≫ w.inv = u.inv ≫ j := by
    rw [← cancel_epi u.hom, ← Category.assoc, ← hw]
    simp
  have h' : k ≫ s.inv ≫ a = l ≫ w.inv ≫ b := by
    rw [← Category.assoc, si, Category.assoc, P.w, ← Category.assoc, ← wi, Category.assoc]
  refine ⟨⟨P.desc _ _ h, Q.desc _ _ h', ?_, ?_⟩⟩
  · apply P.hom_ext <;> simp
  · apply Q.hom_ext <;> simp
