import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Wilkie's identity holds in `ℕ`

Source: https://mathoverflow.net/questions/510782, question body: in the language
`ℕ(1, +, ·, ^)`, "Wilkie, Gurevich, Burris and others give identities that can't be derived from
the standard eleven", and the question asks about the landscape of "true identities (like
Wilkie's)". Wilkie's identity is the standard example: with `A = 1 + x`, `B = 1 + x + x²`,
`C = 1 + x³`, `D = 1 + x² + x⁴`,
`(A^y + B^y)^z · (C^z + D^z)^y = (A^z + B^z)^y · (C^y + D^y)^z`.

Stated here: Wilkie's identity is true in the natural numbers, for all `x y z : ℕ`.

Credit: @yhay81

Not stated here: that it is not derivable from the eleven high-school axioms (Wilkie's
theorem), Gurevič's infinite independent families, and the question's main ask (the state of
the art on independent true identities).
-/

namespace OMA.S_mo_510782

theorem main : ∀ x y z : ℕ,
    ((1 + x) ^ y + (1 + x + x ^ 2) ^ y) ^ z * ((1 + x ^ 3) ^ z + (1 + x ^ 2 + x ^ 4) ^ z) ^ y =
      ((1 + x) ^ z + (1 + x + x ^ 2) ^ z) ^ y * ((1 + x ^ 3) ^ y + (1 + x ^ 2 + x ^ 4) ^ y) ^ z := by
  sorry

end OMA.S_mo_510782
