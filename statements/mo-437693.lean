import Mathlib
/-! # Kleisli is initial, a coherence issue
https://mathoverflow.net/questions/437693
-/
namespace OMA.S_mo_437693
open CategoryTheory
universe u v w z
structure Arrow {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
    (T : CategoryTheory.Monad C) (F : C ⥤ D) where
  H : Kleisli T ⥤ D
  γ : Kleisli.Adjunction.toKleisli T ⋙ H ≅ F

-- Counterexample to uniqueness up to compatible isomorphism for the displayed record.
theorem main : ∃ (C : Type 1) (c : Category.{0} C) (T : CategoryTheory.Monad C)
    (D : Type 1) (d : Category.{0} D) (L : C ⥤ D) (R : D ⥤ C) (a : L ⊣ R),
    Nonempty (T ≅ a.toMonad) ∧ ∃ p q : Arrow T L, ¬ ∃ i : p.H ≅ q.H,
      ∀ X, i.hom.app ((Kleisli.Adjunction.toKleisli T).obj X) ≫ q.γ.hom.app X = p.γ.hom.app X := by sorry
end OMA.S_mo_437693
