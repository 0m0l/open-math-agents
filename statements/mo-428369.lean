import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Strict pullbacks of homotopy-equivalent diagrams of Kan complexes

Source: https://mathoverflow.net/questions/428369
Question author: Giulio Lo Monaco.

This answers the second question negatively in the explicit Kan-complex
setting asked for in the third question. The two cospans have point
endpoints and a contractible middle object. Collapsing the middle object
compares the cospans by objectwise simplicial homotopy equivalences.
The equal-arrow cospan has a strict pullback at the point. The other
cospan has no cone from any simplicial set with a vertex, so in particular
no strict limit in the full subcategory of contractible Kan complexes.
-/

namespace OMA.S_mo_428369

open CategoryTheory CategoryTheory.Limits Simplicial SSet

theorem main :
    ∃ (P X : SSet.{0}) (a b : P ⟶ X) (collapse : X ⟶ P),
      Nonempty (IsTerminal P) ∧ KanComplex P ∧ KanComplex X ∧
      a ≫ collapse = 𝟙 P ∧ b ≫ collapse = 𝟙 P ∧
      Nonempty (Homotopy (collapse ≫ a) (𝟙 X)) ∧
      Nonempty (Homotopy (collapse ≫ b) (𝟙 X)) ∧
      (∃ c : PullbackCone a a, c.pt = P ∧ Nonempty (IsLimit c)) ∧
      (∀ (Y : SSet.{0}), Nonempty (Y _⦋0⦌) →
        ∀ (f g : Y ⟶ P), f ≫ a ≠ g ≫ b) := by
  sorry

end OMA.S_mo_428369
