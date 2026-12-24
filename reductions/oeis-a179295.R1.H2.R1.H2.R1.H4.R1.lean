import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1

/-!
# oeis-a179295.R1.H2.R1.H2.R1.H4 — witness certificates for 9001 through 41768

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a179295_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 9001 ≤ n → n ≤ 41768 → n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime

def H2 : Prop := ∀ n : ℕ, 41768 < n → n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a179295_R1_H2_R1_H2_R1.H4 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 41768
  · exact h₁ n (by omega) hs h1
  exact h₂ n (by omega) h1

end OMA.R_oeis_a179295_R1_H2_R1_H2_R1_H4_R1
