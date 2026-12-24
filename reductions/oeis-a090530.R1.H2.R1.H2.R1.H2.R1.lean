import OMAReductions.R_oeis_a090530_R1_H2_R1_H2_R1

/-!
# oeis-a090530.R1.H2.R1.H2.R1.H2 — witness certificates for 601 through 4696

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a090530_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 601 ≤ n → n ≤ 4696 → n.Prime → ∃ k : ℕ, 0 < k ∧ n ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4696 < n → n.Prime → ∃ k : ℕ, 0 < k ∧ n ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090530_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 4696
  · exact h₁ n (by omega) hs h1
  exact h₂ n (by omega) h1

end OMA.R_oeis_a090530_R1_H2_R1_H2_R1_H2_R1
