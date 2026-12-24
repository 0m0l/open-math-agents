import Mathlib

/-!
# Perfect complexes form a thick triangulated subcategory of D(R)

Source: https://mathoverflow.net/q/203919 (question body, background remark
citing SGA 6, Expose I, Proposition 4.10).

Formalization notes:
- `R` is a commutative Noetherian local ring (`[CommRing R] [IsNoetherianRing R]
  [IsLocalRing R]`), and `D(R)` is `DerivedCategory.{w} (ModuleCat.{u} R)`
  equipped with `[HasDerivedCategory.{w} (ModuleCat.{u} R)]`.
- A cochain complex `K : CochainComplex (ModuleCat.{u} R) ℤ` is strictly perfect
  if it is bounded (zero outside some interval `[a, b]`) and each term `K.X i`
  is a free `R`-module of finite type (`Module.Free R (K.X i) ∧ Module.Finite R (K.X i)`).
- `isPerfect R` is the `ObjectProperty` on `DerivedCategory.{w} (ModuleCat.{u} R)`
  consisting of objects isomorphic to `DerivedCategory.Q.obj K` for some strictly
  perfect complex `K`. (Because `DerivedCategory.Q` inverts quasi-isomorphisms
  and every strictly perfect complex is `K`-projective, isomorphism in `D(R)` to
  `Q.obj K` is equivalent to being quasi-isomorphic to `K`.)
- A thick (triangulated) subcategory is an `ObjectProperty` satisfying
  `ObjectProperty.IsTriangulated` (contains zero, closed under isomorphisms,
  `ℤ`-shifts, and distinguished triangles) and `ObjectProperty.IsStableUnderRetracts`
  (closed under direct summands / retracts).
- What is not stated: the Hopkins-Neeman-Thomason classification theorem for
  thick subcategories by cohomological support.

Credit: @yhay81
-/

open CategoryTheory

universe w u

namespace OMA.S_mo_203919

def IsStrictlyPerfect (R : Type u) [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → Limits.IsZero (K.X i)) ∧
    ∀ i : ℤ, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)

def isPerfect (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    ObjectProperty (DerivedCategory.{w} (ModuleCat.{u} R)) :=
  fun X => ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
    IsStrictlyPerfect R K ∧ Nonempty (X ≅ DerivedCategory.Q.obj K)

theorem main : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)], (isPerfect.{w, u} R).IsTriangulated ∧ (isPerfect.{w, u} R).IsStableUnderRetracts := by sorry

end OMA.S_mo_203919
