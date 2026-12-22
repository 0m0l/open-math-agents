import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_195572

theorem main :
    ∀ {V U V' U' : Scheme} (i : U ⟶ V) [IsOpenImmersion i]
      (p : V' ⟶ V) (pU : U' ⟶ U) (j : U' ⟶ V'),
      IsPullback j pU p i →
      IsIso pU →
      ∃ (c : PushoutCocone pU j), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ V') := by
  sorry

end OMA.S_mo_195572
