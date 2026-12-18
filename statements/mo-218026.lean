import Mathlib
/-! # Cancellation property of groupoidal cartesian fibrations
https://mathoverflow.net/questions/218026

The proposed cancellation implication in the 2-category of small categories. -/
namespace OMA.S_mo_218026
open CategoryTheory
universe u

def GCF {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) : Prop :=
  ∀ (X : Type u) [SmallCategory X] (e : X ⥤ E) (b : X ⥤ B) (α : b ⟶ e ⋙ p),
    ∃ (s : X ⥤ E) (h : s ⋙ p = b) (χ : s ⟶ e),
      Functor.whiskerRight χ p = eqToHom h ≫ α ∧
      ∀ (t : X ⥤ E) (k : t ⋙ p = b) (ψ : t ⟶ e),
        Functor.whiskerRight ψ p = eqToHom k ≫ α →
        ∃ i : s ≅ t, i.hom ≫ ψ = χ ∧ Functor.whiskerRight i.hom p = eqToHom (h.trans k.symm)

theorem main : ∀ (D E B : Type u) [SmallCategory D] [SmallCategory E] [SmallCategory B]
    (q : D ⥤ E) (p : E ⥤ B), GCF p → GCF (q ⋙ p) → GCF q := by sorry
end OMA.S_mo_218026
