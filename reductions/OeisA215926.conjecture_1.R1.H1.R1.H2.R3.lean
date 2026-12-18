import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1
import Mathlib

-- Credit: @TianXyousa
-- Work on the square root. This preserves prime support and lets the
-- finite searches for five, six and seven primes be checked separately.
-- Kishore (1981) and Shnoudi (2026) give prior bounds for odd almost
-- perfect numbers. The last step has no upper bound on the support size.

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → b.primeFactors.card = 5 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

def H2 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → b.primeFactors.card = 6 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

def H3 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → b.primeFactors.card = 7 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

def H4 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → 8 ≤ b.primeFactors.card → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1.H2 := by
  intro h5 h6 h7 h8 n ho hs hc he
  obtain ⟨b, hb⟩ := hs
  have eq : n = b ^ 2 := by simpa [pow_two] using hb
  have odd : Odd b := ho.of_dvd_nat (show b ∣ n from ⟨b, hb⟩)
  rw [eq, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at hc
  rw [eq] at he
  have big : 1 < b := by
    by_contra! h
    interval_cases b <;> simp at hc
  by_cases five : b.primeFactors.card = 5
  · exact h5 b odd big five he
  by_cases six : b.primeFactors.card = 6
  · exact h6 b odd big six he
  by_cases seven : b.primeFactors.card = 7
  · exact h7 b odd big seven he
  exact h8 b odd big (by omega) he

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3
