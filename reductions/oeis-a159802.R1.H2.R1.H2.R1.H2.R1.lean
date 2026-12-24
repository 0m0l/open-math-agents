import OMAReductions.R_oeis_a159802_R1_H2_R1_H2_R1

/-!
# oeis-a159802.R1.H2.R1.H2.R1.H2 — witness certificates for 801 through 2848

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a159802_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 801 ≤ n → n ≤ 2848 → ∃ p : ℕ, Nat.Prime p ∧ 4 * n ^ 2 + 1 ≤ p ∧ p < (2 * n + 1) ^ 2 - 2 * n

def H2 : Prop := ∀ n : ℕ, 2848 < n → ∃ p : ℕ, Nat.Prime p ∧ 4 * n ^ 2 + 1 ≤ p ∧ p < (2 * n + 1) ^ 2 - 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a159802_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 2848
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a159802_R1_H2_R1_H2_R1_H2_R1
