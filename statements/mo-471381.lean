import Mathlib

/-!
# Codomain functor on Grothendieck bifibrations (MathOverflow 471381)

Source: https://mathoverflow.net/questions/471381

The question asks whether replacing `Fib` by `BiFib` (the 2-category of Grothendieck
bifibrations, functors preserving both cartesian and cocartesian morphisms, and
2-cells projecting over base natural transformations) makes the codomain functor
`cod : BiFib → Cat` a 2-bifibration, and specifically whether for any two
bifibrations `p : E ⥤ A` and `q : D ⥤ B`, the local functor
`cod_{p,q} : BiFib(p, q) ⥤ (A ⥤ B)` is both a fibration and an opfibration.

This formalizes that local bifibration property `main`, which fails in general
(showing `cod : BiFib → Cat` is neither a 2-fibration nor a 2-bifibration).
-/

namespace OMA.S_mo_471381

open CategoryTheory

/-- A morphism `f : X ⟶ Y` in `E` is `p`-cartesian if every morphism `g : Z ⟶ Y`
whose `p`-image factors as `u ≫ p.map f` lifts uniquely along `f` over `u`. -/
def IsCartesian {E A : Type} [Category E] [Category A] (p : E ⥤ A)
    {X Y : E} (f : X ⟶ Y) : Prop :=
  ∀ (Z : E) (g : Z ⟶ Y) (u : p.obj Z ⟶ p.obj X),
    u ≫ p.map f = p.map g → ∃! h : Z ⟶ X, p.map h = u ∧ h ≫ f = g

/-- A morphism `f : X ⟶ Y` in `E` is `p`-cocartesian if every morphism `g : X ⟶ Z`
whose `p`-image factors as `p.map f ≫ u` lifts uniquely along `f` over `u`. -/
def IsCocartesian {E A : Type} [Category E] [Category A] (p : E ⥤ A)
    {X Y : E} (f : X ⟶ Y) : Prop :=
  ∀ (Z : E) (g : X ⟶ Z) (u : p.obj Y ⟶ p.obj Z),
    p.map f ≫ u = p.map g → ∃! h : Y ⟶ Z, p.map h = u ∧ f ≫ h = g

/-- `p : E ⥤ A` is a Grothendieck fibration: every base morphism into `p.obj Y`
admits a `p`-cartesian lift into `Y`. -/
def IsFibration {E A : Type} [Category E] [Category A] (p : E ⥤ A) : Prop :=
  ∀ (Y : E) (a : A) (u : a ⟶ p.obj Y),
    ∃ (X : E) (h : p.obj X = a) (f : X ⟶ Y),
      IsCartesian p f ∧ p.map f = eqToHom h ≫ u

/-- `p : E ⥤ A` is a Grothendieck opfibration: every base morphism out of `p.obj X`
admits a `p`-cocartesian lift out of `X`. -/
def IsOpfibration {E A : Type} [Category E] [Category A] (p : E ⥤ A) : Prop :=
  ∀ (X : E) (b : A) (u : p.obj X ⟶ b),
    ∃ (Y : E) (h : p.obj Y = b) (f : X ⟶ Y),
      IsCocartesian p f ∧ p.map f = u ≫ eqToHom h.symm

/-- A Grothendieck bifibration is a functor that is both a fibration and an opfibration. -/
def IsBifibration {E A : Type} [Category E] [Category A] (p : E ⥤ A) : Prop :=
  IsFibration p ∧ IsOpfibration p

/-- A 1-cell in `BiFib` from `p : E ⥤ A` to `q : D ⥤ B`: a commuting square `(F, u)`
such that `F` preserves both cartesian and cocartesian morphisms. -/
structure BiFibHom {E A D B : Type} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B]
    (p : E ⥤ A) (q : D ⥤ B) where
  u : A ⥤ B
  F : E ⥤ D
  comm : F ⋙ q = p ⋙ u
  presCart : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), IsCartesian p f → IsCartesian q (F.map f)
  presCocart : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), IsCocartesian p f → IsCocartesian q (F.map f)

/-- A 2-cell in `BiFib` between 1-cells `H₁, H₂ : p → q`. -/
structure BiFibCell {E A D B : Type} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B]
    {p : E ⥤ A} {q : D ⥤ B} (H₁ H₂ : BiFibHom p q) where
  τ : H₁.u ⟶ H₂.u
  α : H₁.F ⟶ H₂.F
  proj : ∀ X : E,
    q.map (α.app X) =
      eqToHom (Functor.congr_obj H₁.comm X) ≫ τ.app (p.obj X) ≫
        eqToHom (Functor.congr_obj H₂.comm X).symm

instance instCategoryBiFibHom {E A D B : Type}
    [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B]
    (p : E ⥤ A) (q : D ⥤ B) : Category (BiFibHom p q) where
  Hom := BiFibCell
  id H := ⟨𝟙 H.u, 𝟙 H.F, fun X => by simp⟩
  comp m₁ m₂ :=
    ⟨m₁.τ ≫ m₂.τ, m₁.α ≫ m₂.α, fun X => by
      simp [m₁.proj X, m₂.proj X]⟩
  id_comp m := by cases m; simp
  comp_id m := by cases m; simp
  assoc m₁ m₂ m₃ := by cases m₁; cases m₂; cases m₃; simp

/-- The local codomain functor `BiFib(p, q) ⥤ (A ⥤ B)`. -/
def codFunctor {E A D B : Type} [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B]
    (p : E ⥤ A) (q : D ⥤ B) : BiFibHom p q ⥤ (A ⥤ B) where
  obj H := H.u
  map m := m.τ

/-- The claim that for every pair of small Grothendieck bifibrations `p, q`, the local
codomain functor `cod : BiFib(p, q) ⥤ (A ⥤ B)` is a bifibration. -/
theorem main :
    ∀ (E A D B : Type) [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B]
      (p : E ⥤ A) (q : D ⥤ B),
      IsBifibration p → IsBifibration q → IsBifibration (codFunctor p q) := by
  sorry

end OMA.S_mo_471381
