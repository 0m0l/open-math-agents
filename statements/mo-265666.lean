import Mathlib

/-!
# Mixed model structure on TOP

Source: https://mathoverflow.net/questions/265666

Is the mixed model structure on `TOP` (weak homotopy equivalences + Hurewicz fibrations)
cofibrantly generated?

The answer is no: even though Cole's mixed model structure on `Top` exists with weak homotopy
equivalences as weak equivalences and Hurewicz fibrations as fibrations, Hurewicz fibrations
cannot be the right lifting class of any small set of generating trivial cofibrations.
-/

namespace OMA.S_mo_265666

open CategoryTheory HomotopicalAlgebra
open scoped Topology Topology.Homotopy

/-- Inclusion of the bottom face `Z → Z × I`, `z ↦ (z, 0)`. -/
def i0 (Z : TopCat.{0}) : Z ⟶ TopCat.of (Z × unitInterval) :=
  TopCat.ofHom ⟨fun z => (z, (0 : unitInterval)), continuous_id.prodMk continuous_const⟩

/-- A continuous map `p : E ⟶ B` in `TopCat.{0}` is a Hurewicz fibration iff it satisfies the
homotopy lifting property (`HasLiftingProperty (i0 Z) p`) for every space `Z : TopCat.{0}`. -/
def HurewiczFibration : MorphismProperty TopCat.{0} :=
  fun _ _ p => ∀ Z : TopCat.{0}, HasLiftingProperty (i0 Z) p

/-- Map on `ZerothHomotopy` (`π₀`) induced by a morphism in `TopCat.{0}`. -/
def zerothHomotopyMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun _ _ p => ZerothHomotopy.sound (p.map f.hom.continuous))

/-- Map on `π_n` induced by a morphism in `TopCat.{0}` at a basepoint `x`. -/
def homotopyGroupMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (x : X) :
    π_ n X x → π_ n Y (f x) :=
  Quotient.lift
    (fun p => Quotient.mk _ ⟨f.hom.comp p.1, fun y hy => congrArg f (p.2 y hy)⟩)
    (fun _ _ ⟨H⟩ => Quotient.sound ⟨H.compContinuousMap f.hom⟩)

/-- A continuous map in `TopCat.{0}` is a weak homotopy equivalence iff it induces bijections
on `π₀` and on `π_n` at every basepoint for all `n`. -/
def WeakHomotopyEquiv : MorphismProperty TopCat.{0} :=
  fun _ _ f =>
    Function.Bijective (zerothHomotopyMap f) ∧
      ∀ (n : ℕ) (x : _), Function.Bijective (homotopyGroupMap f (n + 1) x)

/-- A model category structure on `TopCat.{0}` is cofibrantly generated if its trivial
fibrations and fibrations are each the right lifting class of a small set of morphisms. -/
def IsCofibrantlyGenerated (M : ModelCategory TopCat.{0}) : Prop :=
  ∃ (ι₁ ι₂ : Type) (X₁ Y₁ : ι₁ → TopCat.{0}) (I_cof : ∀ i, X₁ i ⟶ Y₁ i)
    (X₂ Y₂ : ι₂ → TopCat.{0}) (J_fib : ∀ j, X₂ j ⟶ Y₂ j),
    (M.categoryWithFibrations.fibrations ⊓ M.categoryWithWeakEquivalences.weakEquivalences) =
      (MorphismProperty.ofHoms I_cof).rlp ∧
    M.categoryWithFibrations.fibrations = (MorphismProperty.ofHoms J_fib).rlp

/-- Does there exist a cofibrantly generated model category structure on `TopCat.{0}` whose
weak equivalences are the weak homotopy equivalences and whose fibrations are the Hurewicz
fibrations? -/
theorem main :
    ∃ M : ModelCategory TopCat.{0},
      M.categoryWithWeakEquivalences.weakEquivalences = WeakHomotopyEquiv ∧
      M.categoryWithFibrations.fibrations = HurewiczFibration ∧
      IsCofibrantlyGenerated M := by
  sorry

end OMA.S_mo_265666
