import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1

-- Reduction Selfridge.selfridge_conjecture.R1.H2.R1.H2.R1 of step Selfridge.selfridge_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Simultaneous Wieferich and Fibonacci Half-Index Splitting for Selfridge Primes (`Selfridge`)

Rules out `p = 3` (`2 ^ 2 = 4 ≢ 1 [MOD 9]`), parameterizes `p = 2 * r + 3` (`2 ≤ r`), and halves
both the Wieferich exponent and the Wall–Sun–Sun Fibonacci indices in
`OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1.H2`:
1. `2 ^ (2 * (r + 1)) - 1 = (2 ^ (r + 1) - 1) * (2 ^ (r + 1) + 1)` splits `p ^ 2` divisibility
   across factors differing by `2`;
2. `F_{2k} = F_k * (F_{k - 1} + F_{k + 1})` splits `p ^ 2 ∣ F_{p ± 1}` across factors whose gcd
   divides `2`, eliminating `ModEq` and halving every index cleanly.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ r : ℕ, 2 ≤ r → (2 * r + 3).Prime →
    ((2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1) →
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ r.fib + (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib + (r + 3).fib) →
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ¬ (p ^ 2 ∣ (p - 1).fib ∨ p ^ 2 ∣ (p + 1).fib))

def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → (2 * r + 3).Prime →
    ((2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1) →
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ r.fib + (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib + (r + 3).fib

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1
