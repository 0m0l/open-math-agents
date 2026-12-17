import Mathlib

/-!
# Failure to extend a homotopy equivalence of sheaf complexes

Source: https://mathoverflow.net/questions/218328

The counterexample uses bounded cochain complexes of sheaves of abelian groups
on a space and its closed subspace. Even degreewise isomorphism after inverse
image is incompatible with a global homotopy equivalence in this example, so
requiring agreement with the original map up to homotopy cannot help.
-/

open CategoryTheory CategoryTheory.Limits TopCat Topology

noncomputable section

namespace OMA.S_mo_218328

abbrev SheafComplex (X : TopCat.{0}) := CochainComplex (X.Sheaf AddCommGrpCat.{0}) ℤ

abbrev restrict {X Z : TopCat.{0}} (i : Z ⟶ X) : SheafComplex X ⥤ SheafComplex Z :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{0} i).mapHomologicalComplex (ComplexShape.up ℤ)

def TwoTerm {X : TopCat.{0}} (F : SheafComplex X) : Prop :=
  ∀ k : ℤ, k ≠ 0 → k ≠ 1 → IsZero (F.X k)

theorem main :
    ∃ (X Z : TopCat.{0}) (i : Z ⟶ X) (F : SheafComplex X) (G : SheafComplex Z),
      IsClosedEmbedding i ∧ TwoTerm F ∧ TwoTerm G ∧
      Nonempty (HomotopyEquiv ((restrict i).obj F) G) ∧
      ¬ ∃ H : SheafComplex X, Nonempty (HomotopyEquiv F H) ∧
        ∀ k : ℤ, Nonempty (((restrict i).obj H).X k ≅ G.X k) := by
  sorry

end OMA.S_mo_218328
