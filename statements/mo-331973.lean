import Mathlib

namespace OMA.S_mo_331973

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v w

/-- A weak sheaf satisfies the sheaf equalizer condition for covers of the whole space. -/
def Weak (X : TopCat.{w}) (A : Type u) [Category.{v} A] [HasProducts.{w} A] :
    ObjectProperty (TopCat.Presheaf A X) :=
  fun F => ∀ ⦃ι : Type w⦄ (U : ι → Opens X), iSup U = ⊤ →
    Nonempty (IsLimit (TopCat.Presheaf.SheafConditionEqualizerProducts.fork F U))

/-- The three-point space with the discrete topology. -/
abbrev Three : TopCat.{0} := @TopCat.of (Fin 3) ⊥

/--
The two numbered questions at https://mathoverflow.net/questions/331973 have negative answers.
On the discrete three-point space, weak sheaves of sets have no subobject classifier, which every
elementary topos requires, and the category of weak sheaves of abelian groups is not abelian.

In `Weak`, the condition `iSup U = ⊤` says that the open family covers the whole space.
Mathlib's sheaf-condition fork maps the value on the union to the product of values on the
members of the cover. Its parallel arrows restrict from the first and second open in each
pair to their intersection. This is the equalizer diagram in the question. The empty family
covers exactly the empty space. Both products are then empty, so the condition forces the
value on that space to be terminal.

The range of any indexed family is a set of opens in the universe of the space. Repeated
occurrences of an open have equal restrictions by compatibility, so testing these families
also tests covers with larger indexing types.

R. van Dobben de Bruyn suggested the discrete three-point space in
https://mathoverflow.net/questions/331973#comment829618_331973. The two counterexamples
were developed here. The separate question about a reflection is left outside this statement.
-/
theorem main :
    ¬ HasSubobjectClassifier (Weak Three (Type 0)).FullSubcategory ∧
    IsEmpty (Abelian (Weak Three AddCommGrpCat.{0}).FullSubcategory) := by
  sorry

end OMA.S_mo_331973
