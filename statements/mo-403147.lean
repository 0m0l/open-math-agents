import Mathlib

/-!
# Euler's criterion

The question asks for an upper bound on the smallest odd prime `p` with `2 ∣ ord_p(q)`, and compares
it with the condition `q^((p-1)/2) ≡ -1 (mod p)`, that is, `q` a quadratic nonresidue mod `p`. The
link between the two is Euler's criterion. Formalized here: Euler's criterion: for a prime `p` and a
nonzero `a` in `ZMod p`, `a` is a square if and only if `a ^ (p / 2) = 1`.

Source: https://mathoverflow.net/questions/403147
-/

namespace OMA.S_mo_403147

theorem main : ∀ p : ℕ, Nat.Prime p → ∀ a : ZMod p, a ≠ 0 → (IsSquare a ↔ a ^ (p / 2) = 1) := by
  sorry

end OMA.S_mo_403147
