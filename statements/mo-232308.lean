import Mathlib

/-!
The question relates Gaussian hypergeometric functions over finite fields to the Legendre character.
This file states the classical formula for that character, Euler's criterion: for a prime p and
a ≢ 0 (mod p), a is a square modulo p exactly when a^⌊p/2⌋ = 1 (for odd p, ⌊p/2⌋ = (p − 1)/2).

Source: https://mathoverflow.net/questions/232308
-/

namespace OMA.S_mo_232308

/-- Euler's criterion. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), a ≠ 0 → (IsSquare a ↔ a ^ (p / 2) = 1) := by
  sorry

end OMA.S_mo_232308
