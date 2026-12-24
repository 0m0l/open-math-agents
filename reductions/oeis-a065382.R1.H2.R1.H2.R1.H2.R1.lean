import OMAReductions.R_oeis_a065382_R1_H2_R1_H2_R1

/-!
# oeis-a065382.R1.H2.R1.H2.R1.H2 — witness certificates for 551 through 4646

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a065382_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 551 ≤ n → n ≤ 4646 → ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

def H2 : Prop := ∀ n : ℕ, 4646 < n → ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

theorem main : H1 → H2 → OMA.R_oeis_a065382_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 4646
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a065382_R1_H2_R1_H2_R1_H2_R1
