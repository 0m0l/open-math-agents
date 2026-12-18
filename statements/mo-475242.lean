import Mathlib

/-!
Source: https://mathoverflow.net/questions/475242/on-a-simple-alternative-correction-to-roos-theorem-on-varprojlim1
Credit: @kent234535

Scope: question (ii), the comparison of hypotheses with Roos's 2006 correction.
The limit-projection hypothesis does not imply the existence of all products
required by the corrected AB4* hypothesis. The witness is the opposite of the
full category of countable abelian groups, viewed as integer modules. The
projection in the statement is the actual limit projection in that category.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_475242

def countableGroups : ObjectProperty (ModuleCat.{0} ℤ) := fun A => Countable A

abbrev Witness := countableGroups.FullSubcategoryᵒᵖ

def HasEpimorphicTowerProjections (C : Type*) [Category C] : Prop :=
  ∀ F : ℕᵒᵖ ⥤ C, (∀ ⦃m n⦄ (f : m ⟶ n), Epi (F.map f)) →
    ∀ (s : Cone F), IsLimit s → Epi (s.π.app (op (0 : ℕ)))

theorem main : Nonempty (Abelian Witness) ∧
    HasLimitsOfShape ℕᵒᵖ Witness ∧ HasEpimorphicTowerProjections Witness ∧
    ¬ HasProducts.{0} Witness := by
  sorry

end OMA.S_mo_475242
