import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Homotopy equivalences between singular simplicial sets

Source: https://mathoverflow.net/questions/301374
Credit: @kent234535

This formalizes the independently numbered question (2) for a given fixed lower homotopy.
-/

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace OMA.S_mo_301374

/-- The functor `A ↦ S(|S(A)|)`, with its canonical action on maps. -/
abbrev twiceSingular : TopCat.{0} ⥤ SSet.{0} :=
  TopCat.toSSet ⋙ SSet.toTop ⋙ TopCat.toSSet

/-- The map `η_{S(A)} ∘ S(ε_A)` from the MathOverflow question. -/
abbrev collapse (A : TopCat.{0}) : twiceSingular.obj A ⟶ twiceSingular.obj A :=
  TopCat.toSSet.map (sSetTopAdj.counit.app A) ≫ sSetTopAdj.unit.app (TopCat.toSSet.obj A)

/-- Question (2), with the given lower homotopy quantified as in “or any fixed homotopy”.
The square has `S(|S(f)|)` on its two vertical sides. -/
def AllHomotopiesLift (B : TopCat.{0}) : Prop :=
  ∀ (A : TopCat.{0}) (f : A ⟶ B)
    (H : SSet.Homotopy (collapse B) (𝟙 (twiceSingular.obj B))),
    ∃ H' : SSet.Homotopy (collapse A) (𝟙 (twiceSingular.obj A)),
      H'.h ≫ twiceSingular.map f = (twiceSingular.map f ▷ (Δ[1] : SSet.{0})) ≫ H.h

/-- The lifting property in question (2) fails already for the standard 1-simplex. -/
theorem main : ¬ AllHomotopiesLift (SSet.toTop.obj (Δ[1] : SSet.{0})) := by
  sorry

end OMA.S_mo_301374
