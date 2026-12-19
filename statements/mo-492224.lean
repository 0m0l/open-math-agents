import Mathlib

/-!
# Ind extension of Stone duality is fully faithful
Source: https://mathoverflow.net/questions/492224

The asker explicitly asks for a factorization of each continuous map from a
Stone space into a filtered colimit of Stone spaces in Top through a stage.
The answer is negative. A counterexample is the identity of Cantor space
viewed as the colimit of its countable compact subsets.

Mathlib's Profinite category consists of compact Hausdorff totally
disconnected spaces. The diagram is filtered, and the colimit is formed
after including its objects into TopCat. The theorem asserts that a
continuous map exists with no factorization through any colimit injection.
This settles the explicit topological factorization question in the remark.
That property is necessary for the claimed full faithfulness of the
filtered-colimit extension, since maps from representables into filtered
Ind-colimits come from stages. The theorem states the counterexample in Top.
The comments express skepticism but contain no counterexample.
-/

namespace OMA.S_mo_492224

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ Profinite.{0}) (S : Profinite.{0})
      (f : Profinite.toTopCat.obj S ⟶ colimit (F ⋙ Profinite.toTopCat)),
      ¬ ∃ (j : J) (g : Profinite.toTopCat.obj S ⟶ Profinite.toTopCat.obj (F.obj j)),
        g ≫ colimit.ι (F ⋙ Profinite.toTopCat) j = f := by
  sorry

end OMA.S_mo_492224
