import Mathlib

/-!
Title: Higher Artin-Schreier homomorphism?
Source: https://mathoverflow.net/questions/430561

Take the base to be `ZMod (p^n)`.  The constant cyclic group scheme has
`ZMod (p^n)` as its group of points over the connected residue field
`ZMod p`.  The additive group scheme has `ZMod p` as its group of points
there.  A kernel inclusion in a short exact sequence of group schemes is
injective on these points.  For every higher length `n > 1` this is
impossible, irrespective of the choice of quotient group scheme.
-/
namespace OMA.S_mo_430561

theorem main : ∀ (p n : ℕ), Nat.Prime p → 1 < n →
    ¬ ∃ f : ZMod (p ^ n) →+ ZMod p, Function.Injective f := by
  sorry

end OMA.S_mo_430561
