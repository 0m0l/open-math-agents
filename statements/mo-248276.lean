import Mathlib

/-!
# Constraints on solutions of p^a x y - x - y = p^b
Source: https://mathoverflow.net/questions/248276
The asker studies positive integers p (odd prime), a, b, x, y with x, y odd and p, x, y pairwise
coprime satisfying p^a x y - x - y = p^b, and asks (second line of inquiry) for lower bounds on b.
The claim: every solution has a + b odd, a <= b, p^a divides x + y, and b >= 2a, with the strict
bound b >= 2a + 1 as soon as p >= 5 (so for p >= 5 even b > 2a).
-/

namespace OMA.S_mo_248276

theorem main : ∀ (p a b x y : ℕ), p.Prime → p ≠ 2 → 0 < a → 0 < b → 0 < x → 0 < y →
    Odd x → Odd y → Nat.Coprime p x → Nat.Coprime p y → Nat.Coprime x y →
    (p : ℤ) ^ a * x * y - x - y = (p : ℤ) ^ b →
    Odd (a + b) ∧ a ≤ b ∧ ((p ^ a : ℕ) : ℤ) ∣ (x + y : ℤ) ∧ 2 * a ≤ b ∧ (5 ≤ p → 2 * a + 1 ≤ b) := by
  sorry

end OMA.S_mo_248276
