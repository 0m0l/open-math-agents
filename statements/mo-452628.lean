import Mathlib

/-!
Source: https://mathoverflow.net/questions/452628
Credit: @Kay0k1

Conditional Fermat congruence from the F1 torus counting model: a p-group acting on q^p-1 geometric points with q-1 fixed points forces q^p congruent to q modulo p. The action and counts are inputs, not a historical claim or a proof of PNT.
-/

namespace OMA.S_mo_452628

theorem main :
  ∀ (p q : ℕ) [Fact p.Prime] (G X : Type) [Group G] [Finite X] [MulAction G X],
    IsPGroup p G → Nat.card X + 1 = q^p → Nat.card (MulAction.fixedPoints G X) + 1 = q →
    Nat.ModEq p (q^p) q := by
  sorry

end OMA.S_mo_452628
