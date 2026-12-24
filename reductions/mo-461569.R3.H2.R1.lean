import OMAReductions.R_mo_461569_R3

namespace OMA.R_mo_461569_R3_H2_R1

/-- Even values of `n > 375501` (covering the `10 * k` family). -/
def H1 : Prop :=
  ∀ n : ℕ, 375501 < n → Even n → (Nat.digits 10 (n ^ 2)).sum = 9 →
    (¬ ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d) →
    (∃ k, 0 < k ∧ n = 10 * k) ∨ (∃ a b, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1) ∨
      (∃ a, n = 5 * 10 ^ a + 1) ∨ (∃ a, n = 10 ^ a + 5)

/-- Odd values of `n > 375501` (covering the `10 ^ a + 10 ^ b + 1`, `5 * 10 ^ a + 1`, and `10 ^ a + 5` families). -/
def H2 : Prop :=
  ∀ n : ℕ, 375501 < n → Odd n → (Nat.digits 10 (n ^ 2)).sum = 9 →
    (¬ ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d) →
    (∃ k, 0 < k ∧ n = 10 * k) ∨ (∃ a b, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1) ∨
      (∃ a, n = 5 * 10 ^ a + 1) ∨ (∃ a, n = 10 ^ a + 5)

theorem main : H1 → H2 → OMA.R_mo_461569_R3.H2 := by
  intro h1 h2 n hgt hsum hnot
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hgt he hsum hnot
  · exact h2 n hgt ho hsum hnot

end OMA.R_mo_461569_R3_H2_R1
