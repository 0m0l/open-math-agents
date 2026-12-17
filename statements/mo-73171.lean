import Mathlib

/-!
# The pullback presheaf for a closed embedding

Source: https://mathoverflow.net/questions/73171
Credit: @kent234535

This answers Q1. Even a closed embedding of a compact subspace into a compact,
locally compact, paracompact Hausdorff space need not preserve the sheaf condition
under the presheaf pullback. The counterexample uses the unsheafified pullback
of a sheaf of abelian groups.
-/

open CategoryTheory

namespace OMA.S_mo_73171

theorem main :
    ∃ (X Y : TopCat.{0}) (f : X ⟶ Y) (F : Y.Sheaf AddCommGrpCat.{0}),
      CompactSpace X ∧ CompactSpace Y ∧ T2Space Y ∧ LocallyCompactSpace Y ∧
        ParacompactSpace Y ∧ Topology.IsClosedEmbedding f ∧
          ¬ ((TopCat.Presheaf.pullback AddCommGrpCat f).obj F.presheaf).IsSheaf := by
  sorry

end OMA.S_mo_73171
