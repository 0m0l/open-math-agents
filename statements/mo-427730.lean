import Mathlib

/-!
# Left adjoint that preserves acyclic fibrations or weak equivalences
Source: https://mathoverflow.net/questions/427730

The asker asks whether full faithfulness and preservation of weak equivalences,
fibrations, and cofibrations by the right adjoint of a Quillen adjunction imply
that the left adjoint preserves weak equivalences or acyclic fibrations,
with the goal of preserving cofibrant replacements.

The answer to this implication is negative. The statement exhibits a Quillen
adjunction with all the specified properties of the right adjoint, and a
trivial fibration from a cofibrant source whose image under the left adjoint
fails to be a weak equivalence. The existence of an adjunction and preservation
of cofibrations and trivial cofibrations by the left adjoint encode the
Quillen adjunction. The statement addresses the general implication of the
listed hypotheses. The particular operad application in the comments and
other sufficient conditions remain outside its scope. The page has no answer.
-/

namespace OMA.S_mo_427730

open CategoryTheory HomotopicalAlgebra

theorem main :
    ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
      (_ : ModelCategory C) (_ : ModelCategory D) (L : C ⥤ D) (R : D ⥤ C),
      Nonempty (L ⊣ R) ∧ Nonempty R.FullyFaithful ∧
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (L.map f)) ∧
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y),
        trivialCofibrations C f → trivialCofibrations D (L.map f)) ∧
      (∀ ⦃X Y : D⦄ (f : X ⟶ Y), cofibrations D f → cofibrations C (R.map f)) ∧
      (∀ ⦃X Y : D⦄ (f : X ⟶ Y), fibrations D f → fibrations C (R.map f)) ∧
      (∀ ⦃X Y : D⦄ (f : X ⟶ Y), weakEquivalences D f → weakEquivalences C (R.map f)) ∧
      ∃ (X Y : C) (f : X ⟶ Y), IsCofibrant X ∧ trivialFibrations C f ∧
        ¬ weakEquivalences D (L.map f) := by
  sorry

end OMA.S_mo_427730
