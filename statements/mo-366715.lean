import Mathlib

/-!
# A quadratic nonresidue exists modulo an odd prime

The question asks how small the first `x = 0, 1, 2, ...` with `x² - a` a non-square in `GF(p)` is, for
a deterministic Cipolla algorithm, and compares it with the Tonelli-Shanks search for a non-square
`y`. Both searches rest on the fact that a non-square exists. Formalized here: for an odd prime `p`,
some element of `ZMod p` is not a square.

Source: https://mathoverflow.net/questions/366715
-/

namespace OMA.S_mo_366715

theorem main : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ∃ a : ZMod p, ¬IsSquare a := by
  sorry

end OMA.S_mo_366715
