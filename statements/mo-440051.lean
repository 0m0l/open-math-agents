import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
MathOverflow 440051. The distinction is between a homological motive
M(X) and the cohomological object M(X)ᘁ. As suggested in the discussion
of the question, duality changes the argument, not merely its position.

Work in an abelian category A with its tensor derived category and
Extⁱ(A,B) = Hom(A,B[i]) and shift compatibility 1[i] ⊗ B ≅ B[i].
For every degree we construct the additive identification
Extⁱ(M,1) ≃ Extⁱ(1,Mᘁ). Its naturality says that precomposition by a
map M → N on the homological side becomes postcomposition by the
shifted dual Nᘁ → Mᘁ on the cohomological side. Thus a covariant choice
of M(X) yields contravariant cohomology in either convention. There
is no identification with Extⁱ(1,M) for an unchanged general argument.
This is conditional on the tensor formalism, as in the question, and
does not require constructing the conjectural abelian category.
-/
namespace OMA.S_mo_440051
open CategoryTheory CategoryTheory.MonoidalCategory

open CategoryTheory.Abelian

/-- The embedding of objects as complexes concentrated in degree zero. -/
noncomputable abbrev heart (A : Type) [Category.{0} A] [Abelian A]
    [HasDerivedCategory.{0} A] := DerivedCategory.singleFunctor A 0

theorem main : ∀ (A : Type) [Category.{0} A] [Abelian A] [HasExt.{0} A]
    [HasDerivedCategory.{0} A] [MonoidalCategory (DerivedCategory.{0} A)]
    [MonoidalPreadditive (DerivedCategory.{0} A)]
    (U : A) (_u : (heart A).obj U ≅ 𝟙_ (DerivedCategory A)) (D : A → A)
    [_pair : ∀ M, ExactPairing ((heart A).obj M) ((heart A).obj (D M))]
    (n : ℕ),
    (tensorLeft (((heart A).obj U)⟦(n : ℤ)⟧) ≅ shiftFunctor (DerivedCategory A) (n : ℤ)) →
    ∃ e : ∀ M : A, Ext.{0} M U n ≃+ Ext.{0} U (D M) n,
      ∀ (M N : A) (f : M ⟶ N) (g : D N ⟶ D M),
        η_ ((heart A).obj N) ((heart A).obj (D N)) ≫
          ((heart A).obj N) ◁ ((heart A).map g) =
        η_ ((heart A).obj M) ((heart A).obj (D M)) ≫
          ((heart A).map f) ▷ ((heart A).obj (D M)) →
        ∀ y : Ext.{0} N U n,
          e M ((Ext.mk₀ f).comp y (zero_add n)) =
            (e N y).comp (Ext.mk₀ g) (add_zero n) := by
  sorry

end OMA.S_mo_440051
