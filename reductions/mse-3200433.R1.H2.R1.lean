import OMAReductions.R_mse_3200433_R1

namespace OMA.R_mse_3200433_R1_H2_R1

/-- Bounded sporadic range (`22 < n ≤ 221`), containing all six remaining sporadic solutions. -/
def H1 : Prop :=
  ∀ n k m l : ℕ,
    22 < n → n ≤ 221 → 2 ≤ k → 2 * k ≤ n → 2 ≤ l → 2 * l ≤ m → m < n →
    n.choose k = m.choose l →
    ((n, k, m, l) ∈ ({
      (56, 2, 22, 3), (120, 2, 36, 3), (153, 2, 19, 5),
      (221, 2, 17, 8), (78, 2, 15, 5), (78, 2, 14, 6)
    } : Set (ℕ × ℕ × ℕ × ℕ))) ∨
    ∃ i : ℕ, 1 ≤ i ∧
      n = Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) ∧
      k = Nat.fib (2 * i) * Nat.fib (2 * i + 3) ∧
      m = n - 1 ∧ l = k + 1

/-- Pure infinite-family tail (`222 ≤ n`), where no sporadic solutions remain. -/
def H2 : Prop :=
  ∀ n k m l : ℕ,
    222 ≤ n → 2 ≤ k → 2 * k ≤ n → 2 ≤ l → 2 * l ≤ m → m < n →
    n.choose k = m.choose l →
    ∃ i : ℕ, 1 ≤ i ∧
      n = Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) ∧
      k = Nat.fib (2 * i) * Nat.fib (2 * i + 3) ∧
      m = n - 1 ∧ l = k + 1

theorem main : H1 → H2 → OMA.R_mse_3200433_R1.H2 := by
  intro h1 h2 n k m l hn hk hkn hl hlm hmn heq
  by_cases hle : n ≤ 221
  · exact h1 n k m l hn hle hk hkn hl hlm hmn heq
  · exact Or.inr (h2 n k m l (by omega) hk hkn hl hlm hmn heq)

end OMA.R_mse_3200433_R1_H2_R1
