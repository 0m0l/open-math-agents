import Mathlib

/-!
# Push-out and non-reduced schemes

Source: https://mathoverflow.net/questions/140363 (Chen, 2013-08-25; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a non-reduced scheme with smooth reduction $X_\mathrm{red}$, let $Z$ be reduced, and let $f:X_\mathrm{red} \to Z$ be proper. The question asks: In other words does there exist a scheme $W$ along with morphisms from $X, Z$ to $W$ such that $$\begin{array}{lcr} X_\mathrm{red}&\to&X\\ \downarrow & \square &\downarrow\\ Z &\to &W\end{array}$$is a Cartesian diagram and $W$ satisfies the universal property of push-out?

Conventions: The input schemes and morphisms are over the complex numbers, as clarified by the author. The base is the spectrum of the universe lift of Mathlib's complex field. The reduction is Mathlib's closed subscheme of the nilradical ideal sheaf, with its canonical immersion and induced structure map. Smoothness refers to that structure map. Reducedness and properness use Mathlib's scheme predicates. The square uses Mathlib's `IsPullback` and `IsPushout` in the category of schemes. The pushout property induces the structure map on the witness, and pullbacks over the base are computed in schemes.

Not stated here: the comment's general observation that a cocartesian square can fail to be Cartesian.
-/

namespace OMA.S_mo_140363

open AlgebraicGeometry CategoryTheory

universe u

/-- The spectrum of the complex field, lifted to the universe of the schemes. -/
noncomputable def complexBase : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

theorem main :
    ∀ (X : Scheme.{u}) (x : X ⟶ complexBase) (_ : ¬ IsReduced X),
      let Xred := X.nilradical.subscheme
      let i : Xred ⟶ X := X.nilradical.subschemeι
      ∀ (_ : Smooth (i ≫ x)) (Z : Scheme.{u}) (z : Z ⟶ complexBase)
        (_ : IsReduced Z) (f : Xred ⟶ Z) (_ : f ≫ z = i ≫ x) (_ : IsProper f),
        ∃ (W : Scheme.{u}) (j : X ⟶ W) (g : Z ⟶ W),
          IsPullback i f j g ∧ IsPushout i f j g := by
  sorry

end OMA.S_mo_140363
