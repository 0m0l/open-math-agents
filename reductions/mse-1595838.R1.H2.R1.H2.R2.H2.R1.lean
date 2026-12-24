import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the unseparated strip pairs by the index gap `m - n`.
Gaps 2 and 3 are stated without the prime-factor side condition (exhaustive check:
no collision for 8 < n ≤ 200; for gap 2 the order flips 15 times, so a size bound
cannot close it). Gaps of at least 4 keep the full side condition (no collision for
8 < n ≤ 150). A pure size bound `F n < φ(F m)` is avoided on purpose: `F m / φ(F m)`
already reaches 6.21 at m = 360, near the gap-4 growth factor 6.85.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R2_H2_R1

/-- Gap 2. -/
def H1 : Prop := ∀ n : ℕ, 8 < n → (Nat.fib n).totient ≠ (Nat.fib (n + 2)).totient

/-- Gap 3. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → (Nat.fib n).totient ≠ (Nat.fib (n + 3)).totient

/-- Gaps of at least 4 with many prime factors of `F m`. -/
def H3 : Prop := ∀ n m : ℕ, 8 < n → n + 4 ≤ m → m ≤ 2 * n → ¬ n ∣ m →
  2 ^ ((m - n) / 2) < (Nat.fib m).primeFactors.card + 1 →
  (Nat.fib n).totient ≠ (Nat.fib m).totient

theorem main : H1 → H2 → H3 → OMA.R_mse_1595838_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 n m hn hnm hm hdiv hom
  by_cases e2 : m = n + 2
  · subst e2
    exact h1 n hn
  by_cases e3 : m = n + 3
  · subst e3
    exact h2 n hn
  exact h3 n m hn (by omega) hm hdiv hom

end OMA.R_mse_1595838_R1_H2_R1_H2_R2_H2_R1
