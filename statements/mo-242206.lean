import Mathlib

/-!
Source: https://mathoverflow.net/questions/242206
Credit: @Kay0k1

Finite cyclic Weyl model for a change of polarization: the Fourier kernel exchanges translation and multiplication for any primitive phase with a cyclic character law. Proves the two intertwining identities only, not equivalence for Teichmuller space.
-/

namespace OMA.S_mo_242206

theorem main :
  ∀ (n : ℕ) [NeZero n] (χ : ZMod n → ℂ),
    (∀ x y, χ (x+y) = χ x * χ y) → ∀ (f : ZMod n → ℂ) (k : ZMod n),
    (∑ j : ZMod n, χ (k*j) * (χ j * f j)) = (∑ j : ZMod n, χ ((k+1)*j) * f j) ∧
    (∑ j : ZMod n, χ (k*j) * f (j+1)) = χ (-k) * ∑ j : ZMod n, χ (k*j) * f j := by
  sorry

end OMA.S_mo_242206
