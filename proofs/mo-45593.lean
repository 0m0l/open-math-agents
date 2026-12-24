import OMAStatements.S_mo_45593
import Mathlib

namespace OMA_H_O
open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_45593

theorem pp {C : Type} [Category.{0} C] (D : Cᵒᵖ ⥤ C) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (q : Z ⟶ D.obj (op Z)) :
    pull D f (pull D g q) = pull D (f ≫ g) q := by
  simp [pull]

theorem pid {C : Type} [Category.{0} C] (D : Cᵒᵖ ⥤ C) {X : C}
    (q : X ⟶ D.obj (op X)) : pull D (𝟙 X) q = q := by
  simp [pull]

end OMA_H_O

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_45593 in
theorem OMA.solution : type_of% @OMA.S_mo_45593.main := by
  intro C _ _ _ S a b hab hS h1 h3 D P hP hP0 u v hu hv
  have ia : IsIso (S a).f := (hS a).isIso_f_iff.2 (h3 a hab)
  have ib : IsIso (S b).g := (hS b).isIso_g_iff.2 (h1 b hab.symm)
  have hz : ∀ i, i ≠ a → i ≠ b → IsZero (S i).X₂ := by
    intro i ha hb
    have : IsIso (S i).f := (hS i).isIso_f_iff.2 (h3 i hb)
    exact (h1 i ha).of_iso (asIso (S i).f).symm
  refine ⟨Function.update (Function.update (fun i => 0) b (pull (D b) (S b).g v)) a
    (pull (D a) (inv (S a).f) u), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases ha : i = a
    · subst ha
      rw [Function.update_self]
      exact hP _ _ _ _ _ hu
    · rw [Function.update_of_ne ha]
      by_cases hb : i = b
      · subst hb
        rw [Function.update_self]
        exact hP _ _ _ _ _ hv
      · exact hP0 _ _ (hz i ha hb) _
  · rw [Function.update_self, OMA_H_O.pp, IsIso.hom_inv_id, OMA_H_O.pid]
  · rw [Function.update_of_ne hab.symm, Function.update_self]
  · rintro w ⟨-, h, h'⟩
    funext i
    by_cases ha : i = a
    · subst ha
      rw [Function.update_self, ← h, OMA_H_O.pp, IsIso.inv_hom_id, OMA_H_O.pid]
    · rw [Function.update_of_ne ha]
      by_cases hb : i = b
      · subst hb
        rw [Function.update_self, h']
      · exact (hz i ha hb).eq_of_src _ _
