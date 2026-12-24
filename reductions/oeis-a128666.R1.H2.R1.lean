import OMAReductions.R_oeis_a128666_R1

/-!
Split tail 7 < n at n = 50.
-/

namespace OMA.R_oeis_a128666_R1_H2_R1

open OMA.S_oeis_a128666

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 50 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a128666_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a128666_R1_H2_R1
