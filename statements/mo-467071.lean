import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# 2-term silting objects in algebras of global dimension at most 2

Source: https://mathoverflow.net/questions/467071
Author: Mare

Let `P` be a two-term silting complex over a finite-dimensional `K`-algebra `A` of global dimension
at most `2`, let `B = End_{K^b(proj A)}(P)` be its endomorphism ring in the bounded homotopy
category of finitely generated projective `A`-modules, and let `X` be a finitely generated
indecomposable `B`-module. Is it true that `id_B(X) ≤ 3` or `pd_B(X) ≤ 3`?
-/

namespace OMA.S_mo_467071

/-- A ring `R` has (left) global dimension at most `n` if every `R`-module has projective
dimension at most `n`. -/
def HasGlobalDimensionLE (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∀ M : ModuleCat.{0} R, CategoryTheory.HasProjectiveDimensionLE M n

/-- A cochain complex of `A`-modules belongs to `K^b(proj A)` if each term is finitely
generated projective and all terms outside a bounded degree interval are zero. -/
def IsBoundedFinProj (A : Type) [Ring A] (C : CochainComplex (ModuleCat.{0} A) ℤ) : Prop :=
  (∀ i : ℤ, CategoryTheory.Projective (C.X i) ∧ Module.Finite A (C.X i)) ∧
    ∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → CategoryTheory.Limits.IsZero (C.X i)

/-- The canonical image of a cochain complex of `A`-modules in the homotopy category
`K(Mod A)`. -/
noncomputable def toHomotopy (A : Type) [Ring A]
    (C : CochainComplex (ModuleCat.{0} A) ℤ) :
    HomotopyCategory (ModuleCat.{0} A) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).obj C

/-- A cochain complex `P` of `A`-modules is a two-term silting complex in `K^b(proj A)` if each
term is finitely generated projective, `P` vanishes outside cohomological degrees `-1` and `0`,
`Hom_{K(Mod A)}(P, P[i]) = 0` for all `i > 0`, and every thick (triangulated and
retract-closed) subcategory of `K(Mod A)` containing `P` contains `K^b(proj A)`. -/
def IsTwoTermSilting (A : Type) [Ring A] (P : CochainComplex (ModuleCat.{0} A) ℤ) : Prop :=
  (∀ i : ℤ, CategoryTheory.Projective (P.X i) ∧ Module.Finite A (P.X i)) ∧
    (∀ i : ℤ, i ≠ -1 → i ≠ 0 → CategoryTheory.Limits.IsZero (P.X i)) ∧
    (∀ i : ℤ, 0 < i →
      ∀ f : toHomotopy A P ⟶
        (CategoryTheory.shiftFunctor
          (HomotopyCategory (ModuleCat.{0} A) (ComplexShape.up ℤ)) i).obj (toHomotopy A P),
        f = 0) ∧
    ∀ S : CategoryTheory.ObjectProperty
        (HomotopyCategory (ModuleCat.{0} A) (ComplexShape.up ℤ)),
      S.IsTriangulated → S.IsStableUnderRetracts → S (toHomotopy A P) →
      ∀ C : CochainComplex (ModuleCat.{0} A) ℤ, IsBoundedFinProj A C → S (toHomotopy A C)

theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
      HasGlobalDimensionLE A 2 →
      ∀ P : CochainComplex (ModuleCat.{0} A) ℤ, IsTwoTermSilting A P →
      ∀ X : ModuleCat.{0} (CategoryTheory.End (toHomotopy A P)),
        Module.Finite (CategoryTheory.End (toHomotopy A P)) X →
        CategoryTheory.Indecomposable X →
        CategoryTheory.HasInjectiveDimensionLE X 3 ∨
          CategoryTheory.HasProjectiveDimensionLE X 3 := by
  sorry

end OMA.S_mo_467071
