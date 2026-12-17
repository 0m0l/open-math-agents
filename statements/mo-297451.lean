import Mathlib

/-!
# A right adjoint preserving Yoneda extensions without a left lifting

Source: https://mathoverflow.net/questions/297451/a-formal-condition-for-a-functor-to-preserve-compact-objects

This counterexample addresses Claim 2, with left lifting in the universal sense
specified by the author. The natural transformation and its bijections express
that universal property directly.
-/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace OMA.S_mo_297451

abbrev G := SingleObj (ZMod 2)

/-- The preservation condition in the question need not give a left lifting along Yoneda. -/
theorem main :
    ∃ L F : Ind G ⥤ Ind G, Nonempty (L ⊣ F) ∧
      F.PreservesLeftKanExtensions (Ind.yoneda (C := G)) ∧
      ¬ ∃ H : G ⥤ G, ∃ unit : Ind.yoneda ⋙ L ⟶ H ⋙ Ind.yoneda,
        ∀ K : G ⥤ G, Function.Bijective
          (fun e : H ⟶ K => unit ≫ whiskerRight e Ind.yoneda) := by
  sorry

end OMA.S_mo_297451
