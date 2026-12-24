import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1
import Mathlib

-- Credit: @TianXyousa
-- Write the odd part as the square of b. For three distinct primes
-- the small levels admit finite certificates. The other two steps
-- retain all larger levels and all larger prime supports respectively.
-- See Shnoudi (2026) for earlier computations at bounded levels.

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ 10 → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

def H3 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → Odd b → 4 ≤ b.primeFactors.card →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1.H2 := by
  intro low high many a m ha ho hs hc hp he
  obtain ⟨b, hb⟩ := hs
  have eq : m = b ^ 2 := by simpa [pow_two] using hb
  have odd : Odd b := ho.of_dvd_nat (show b ∣ m from ⟨b, hb⟩)
  rw [eq, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at hc hp
  rw [eq] at he
  by_cases three : b.primeFactors.card = 3
  · by_cases small : a ≤ 10
    · exact low a b ha small odd three hp he
    · exact high a b (by omega) odd three hp he
  exact many a b ha odd (by omega) hp he

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2
