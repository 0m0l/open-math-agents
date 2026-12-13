import Mathlib

/-!
# Local finite generation and sections of a sheaf of modules

Source — https://mathoverflow.net/questions/196244

The post asks whether a locally finitely generated module sheaf admits
generators near each point that work on sections over every smaller open.
The answer is negative. On the four-point diamond with its upper-set
topology, restrict continuous real functions to the closed subspace obtained
by deleting the top point. This gives a locally surjective map from the
rank-one free sheaf. The bottom point has only the whole space as a
neighborhood, and on the open obtained by removing the bottom point the
map on sections fails to be surjective.

The existential statement uses Mathlib's ring and module sheaves. Local
surjectivity records surjectivity as a sheaf map. The two restriction-map
conditions also rule out changing the generators, since coefficients from
the smaller open lift to the whole space while some target section does not.
No proof of this particular counterexample was found on the source page.
-/

namespace OMA.S_mo_196244

open CategoryTheory TopologicalSpace Opposite

theorem main :
    ∃ (X : TopCat.{0}) (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{0}) (F : SheafOfModules.{0} O)
      (φ : SheafOfModules.unit O ⟶ F),
      TopCat.Presheaf.IsLocallySurjective ((SheafOfModules.toSheaf O).map φ).hom ∧
      ∃ (a : X) (V : Opens X),
        (∀ U : Opens X, a ∈ U → U = ⊤) ∧
        ¬ Function.Surjective (φ.val.app (op V)) ∧
        Function.Surjective (O.obj.map (homOfLE (le_top : V ≤ ⊤)).op) ∧
        ¬ Function.Surjective (F.val.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  sorry

end OMA.S_mo_196244
