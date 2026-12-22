import Mathlib

/-!
# Ideals with a unique maximal ideal among those not containing them
Source: https://mathoverflow.net/questions/294690
The asker wants an equivalent condition on a nonzero ideal `I` of a commutative ring `R`
for the existence of a unique ideal that is maximal among the ideals not containing `I`
(for a local ring with maximal ideal `m` the asker notes: this holds for `I = m` iff `m` is principal).
Claim (for `I` finitely generated and nonzero): such a unique maximal ideal exists iff
`I = (y)` is principal and the set of non-divisors of `y` is closed under addition, i.e.
`a + b ∣ y → a ∣ y ∨ b ∣ y`. (Finite generation is needed to have maximal ideals at all by Zorn;
without it the equivalence is false.)
-/

namespace OMA.S_mo_294690

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I.FG →
    ((∃! J : Ideal R, Maximal (fun K : Ideal R => ¬ I ≤ K) J) ↔
      ∃ y : R, I = Ideal.span {y} ∧ ∀ a b : R, a + b ∣ y → a ∣ y ∨ b ∣ y) := by
  sorry

end OMA.S_mo_294690
