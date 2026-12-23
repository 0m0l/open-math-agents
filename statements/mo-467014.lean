import Mathlib.Logic.Equiv.Defs

/-!
# Bitlength-Constrained Divisors and Square-Root Complementarity (MO #467014)
Source: https://mathoverflow.net/questions/467014/how-to-check-that-a-number-probably-likely-has-a-divisor-having-a-specific-bit-l
Formalization of checking whether `α ∈ Nat` has a divisor (or prime divisor) `F` of
bitlength `n` (`2^n ≤ F < 2^(n+1)`) and its square-root reduction (MathOverflow #467014):
1. `isPrimeB`, `hasBitlenDivisor α n`, `hasBitlenPrimeDivisor α n`: decidable predicates.
2. **Exact Bitlength-Divisor Characterization**: For `1 ≤ α`,
   - `hasBitlenDivisor α n = true ↔ ∃ F, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ F ∣ α`
   - `hasBitlenPrimeDivisor α n = true ↔ ∃ F, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ isPrimeB F = true ∧ F ∣ α`
3. **Square-Root Duality**: If `1 ≤ α`, `2 ^ n ≤ F`, `F < 2 ^ (n + 1)`, and `F ∣ α`, then for
   `G = α / F`: `G ∣ α`, `F * G = α`, `F ^ 2 ≤ α ∨ G ^ 2 ≤ α`, and `α < 2 ^ (2 * n) → G < 2 ^ n`.
4. **Square-Root Primality & Bitlength Exclusion**: If `2 ≤ α` has no divisor `d` with
   `2 ≤ d` and `d ^ 2 ≤ α`, then `isPrimeB α = true` and `∀ n, 1 ≤ n → 2 ^ (n + 1) ≤ α → hasBitlenDivisor α n = false`.
5. **Concrete Witnesses**: `α = 143 = 11 * 13` (`n = 3`), `α = 101` (`n = 3`), and `α = 221 = 13 * 17` (`n = 4`).
-/

namespace OMA.S_mo_467014

/-- Decidable primality test on `Nat`. -/
def isPrimeB (m : Nat) : Bool :=
  decide (2 ≤ m) && (List.range m).all (fun d => decide (d < 2) || decide (m % d != 0))

/-- Decidable check for a divisor `F` of `α` in `[2^n, 2^(n+1) - 1]`. -/
def hasBitlenDivisor (α n : Nat) : Bool :=
  (List.range (min (α + 1) (2 ^ (n + 1)))).any fun F =>
    decide (2 ^ n ≤ F) && decide (α % F == 0)

/-- Decidable check for a prime divisor `F` of `α` in `[2^n, 2^(n+1) - 1]`. -/
def hasBitlenPrimeDivisor (α n : Nat) : Bool :=
  (List.range (min (α + 1) (2 ^ (n + 1)))).any fun F =>
    decide (2 ^ n ≤ F) && isPrimeB F && decide (α % F == 0)

/-- Main theorem answering MathOverflow #467014. -/
theorem main :
    (∀ α n : Nat, 1 ≤ α →
      (hasBitlenDivisor α n = true ↔ ∃ F : Nat, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ F ∣ α)) ∧
    (∀ α n : Nat, 1 ≤ α →
      (hasBitlenPrimeDivisor α n = true ↔
        ∃ F : Nat, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ isPrimeB F = true ∧ F ∣ α)) ∧
    (∀ α n F : Nat, 1 ≤ α → 2 ^ n ≤ F → F < 2 ^ (n + 1) → F ∣ α →
      (α / F) ∣ α ∧ F * (α / F) = α ∧ (F ^ 2 ≤ α ∨ (α / F) ^ 2 ≤ α) ∧
      (α < 2 ^ (2 * n) → α / F < 2 ^ n)) ∧
    (∀ α : Nat, 2 ≤ α → (∀ d : Nat, 2 ≤ d → d ^ 2 ≤ α → ¬ d ∣ α) →
      isPrimeB α = true ∧ ∀ n : Nat, 1 ≤ n → 2 ^ (n + 1) ≤ α → hasBitlenDivisor α n = false) ∧
    (hasBitlenDivisor 143 3 = true ∧ hasBitlenPrimeDivisor 143 3 = true ∧
      hasBitlenDivisor 101 3 = false ∧
      hasBitlenDivisor 221 4 = true ∧ 221 / 17 = 13 ∧ 13 ^ 2 ≤ 221 ∧ 13 < 2 ^ 4) := by
  sorry

end OMA.S_mo_467014
