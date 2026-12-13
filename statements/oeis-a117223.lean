import Mathlib

/-!
# A117223: Broadhurst's classification of flat ternary cyclotomic polynomials

The classification linked from https://oeis.org/A117223 is recorded in Kaplan,
*Flat cyclotomic polynomials of order four and higher*, p. 358
(https://math.colgate.edu/~integers/k30/k30.pdf).
-/

namespace OMA.S_oeis_a117223

open Polynomial

def Flat (P : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, (P.coeff k).natAbs ≤ 1

/-- Congruence to either sign, expressed with natural number representatives. -/
def ModEqUpToSign (m x y : ℕ) : Prop :=
  x ≡ y [MOD m] ∨ x + y ≡ 0 [MOD m]

theorem main :
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r →
      p < q → q < r → ∀ w : ℕ, 0 < w → w ≤ (p * q - 1) / 2 →
      ModEqUpToSign (p * q) r w →
      (Flat (cyclotomic (p * q * r) ℤ) ↔
        w = 1 ∨
        (1 < w ∧ q ≡ 1 [MOD p * w] ∧ p ≡ 1 [MOD w]) ∨
        (p < w ∧ p * (p - 1) < q ∧ ModEqUpToSign p q 1 ∧ ModEqUpToSign p w 1 ∧
          ((w ≡ 1 [MOD p]) → ¬ w * p ∣ q + 1 ∧ ¬ w * p ∣ q - 1) ∧
          ∃ s : ℕ,
            IsLeast {j : ℕ | 0 < j ∧ j ≡ 1 [MOD p] ∧ ModEqUpToSign (p * q) j r} s ∧
            ∃ P : Polynomial ℤ, Flat P ∧
              P * cyclotomic (p * q) ℤ = (cyclotomic (p * q) ℤ).comp (X ^ s))) := by
  sorry

end OMA.S_oeis_a117223
