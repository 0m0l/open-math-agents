import Mathlib

/-!
# The Serre functor of an admissible graded singularity category (MO 287591)

Answer under the extra hypothesis in the question: an admissible Orlov
embedding I of C = D_sg^gr(A) in D = D^b(Coh X) for smooth projective X.
Write L and R for its left and right adjoints. Take S = (- ⊗ ω_X)[dim X],
T = (- ⊗ ω_X⁻¹)[-dim X]. Serre duality on D is the input, not duality on C.

The answer on C is R S I with inverse L T I. We use the two-sided
representability formulation of Serre duality for Hom-finite linear
categories: the dual Hom bifunctor is represented on the right and the left,
naturally in both variables. The two representations determine the functor
and its inverse by biduality and Yoneda. The result works for every such
embedding, including proper semiorthogonal components.
-/

namespace OMA.S_mo_287591

open CategoryTheory

def SerrePair {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C]
    [Linear k C] (S T : C ⥤ C) : Prop :=
  ∃ (r : ∀ X Y : C, (Y ⟶ S.obj X) ≃ₗ[k] Module.Dual k (X ⟶ Y))
    (l : ∀ X Y : C, (T.obj Y ⟶ X) ≃ₗ[k] Module.Dual k (X ⟶ Y)),
    (∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y' ⟶ Y)
      (t : Y ⟶ S.obj X) (h : X' ⟶ Y'),
      r X' Y' (g ≫ t ≫ S.map f) h = r X Y t (f ≫ h ≫ g)) ∧
    (∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y' ⟶ Y)
      (t : T.obj Y ⟶ X) (h : X' ⟶ Y'),
      l X' Y' (T.map g ≫ t ≫ f) h = l X Y t (f ≫ h ≫ g))

theorem main : ∀ (k : Type) [Field k] (C D : Type 1)
    [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D]
    (I : C ⥤ D) (L R : D ⥤ C) (S T : D ⥤ D)
    (e : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] (I.obj X ⟶ I.obj Y))
    (a : ∀ (Y : C) (Z : D), (Y ⟶ R.obj Z) ≃ₗ[k] (I.obj Y ⟶ Z))
    (b : ∀ (Z : D) (X : C), (L.obj Z ⟶ X) ≃ₗ[k] (Z ⟶ I.obj X)),
    (∀ {X Y : C} (f : X ⟶ Y), e X Y f = I.map f) →
    (∀ {Y Y' : C} {Z Z' : D} (g : Y' ⟶ Y) (t : Y ⟶ R.obj Z) (v : Z ⟶ Z'),
      a Y' Z' (g ≫ t ≫ R.map v) = I.map g ≫ a Y Z t ≫ v) →
    (∀ {Z Z' : D} {X X' : C} (v : Z' ⟶ Z) (t : L.obj Z ⟶ X) (f : X ⟶ X'),
      b Z' X' (L.map v ≫ t ≫ f) = v ≫ b Z X t ≫ I.map f) →
    SerrePair (k := k) S T → SerrePair (k := k) (I ⋙ S ⋙ R) (I ⋙ T ⋙ L) := by
  sorry

end OMA.S_mo_287591
