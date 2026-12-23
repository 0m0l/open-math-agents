import Mathlib
/-! # Defining Inertia Stack
Source: https://mathoverflow.net/questions/224658

The assignment is contravariant, not covariant. For an arrow over u : S → T,
write R = u* for the pullback functor between the fibers and e : f ≅ R(g)
for its Cartesian factorization. Restriction sends an automorphism of g to
its pullback conjugated by e. The following statement, valid for arbitrary
fiber categories, characterizes restriction uniquely and proves that it
preserves identity and composition. No map Aut(f) → Aut(g) is required.
-/
namespace OMA.S_mo_224658
open CategoryTheory
universe v₁ v₂ u₁ u₂
theorem main :
    ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
      (R : D ⥤ C) (f : C) (g : D) (e : f ≅ R.obj g),
    ∃ r : Aut g → Aut f,
      (∀ a, (r a).hom ≫ e.hom = e.hom ≫ R.map a.hom ∧
        ∀ b : Aut f, b.hom ≫ e.hom = e.hom ≫ R.map a.hom → b = r a) ∧
      r (Iso.refl g) = Iso.refl f ∧
      ∀ a b, r (a.trans b) = (r a).trans (r b) := by sorry
end OMA.S_mo_224658
