import Mathlib

/-!
# The category add M for a module M

Source: https://mathoverflow.net/questions/354009
Credit: @Andyi955

Let `A` be a finite-dimensional `K`-algebra over a field `K`, and let
`FGModuleCat A` denote the category `mod A` of finitely generated left `A`-modules
(following Assem-Simson-Skowronski, Elements of the Representation Theory of
Associative Algebras, Vol. 1, p. 184, cited in the MathOverflow discussion;
a counterexample in this setting is a fortiori a counterexample for general
`K`-algebras).

Since `FGModuleCat A` is preadditive and has finite colimits, finite coproducts
coincide with finite direct sums (biproducts). For `M : FGModuleCat A`, `addCat M`
is the full subcategory whose objects are direct summands of finite direct sums
of copies of `M`. A strictly full (replete) additive subcategory of `FGModuleCat A`
is an `ObjectProperty` closed under isomorphisms, containing a zero object, and
closed under binary direct sums (equivalently, all finite biproducts).

The question asks whether `addCat M` is always the smallest additive full
subcategory of `mod A` containing `M` (as opposed to requiring closure under
direct summands / idempotent completeness).
-/

namespace OMA.S_mo_354009

open CategoryTheory Limits

/-- The full subcategory `add M` of `FGModuleCat A` consisting of direct summands
of finite direct sums of copies of `M`. -/
def addCat {A : Type} [Ring A] (M : FGModuleCat.{0} A) :
    ObjectProperty (FGModuleCat.{0} A) :=
  fun X => ∃ (n : ℕ) (Y : FGModuleCat.{0} A),
    Nonempty (X ⨿ Y ≅ ∐ (fun _ : Fin n => M))

/-- A strictly full (replete) additive subcategory of `FGModuleCat A`: closed under
isomorphisms, containing a zero object, and closed under binary direct sums
(coproducts, which are biproducts in the preadditive category `FGModuleCat A`). -/
def IsAdditiveFullSubcategory {A : Type} [Ring A]
    (P : ObjectProperty (FGModuleCat.{0} A)) : Prop :=
  P.IsClosedUnderIsomorphisms ∧
  P.ContainsZero ∧
  ∀ (X Y : FGModuleCat.{0} A), P X → P Y → P (X ⨿ Y)

/-- Does `add M` equal the smallest additive full subcategory of `mod A`
containing `M` for every finite-dimensional `K`-algebra `A` and every
finitely generated left `A`-module `M`? -/
theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
      (M : FGModuleCat.{0} A),
      IsLeast {P : ObjectProperty (FGModuleCat.{0} A) | IsAdditiveFullSubcategory P ∧ P M}
        (addCat M) := by
  sorry

end OMA.S_mo_354009
