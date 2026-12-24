import OMAReductions.R_oeis_a081515_R1_H2_R1_H2_R1

/-!
# oeis-a081515.R1.H2.R1.H2.R1.H4 — witness certificates for 1401 through 3448

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a081515_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 1401 ≤ n → n ≤ 3448 → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

def H2 : Prop := ∀ n : ℕ, 3448 < n → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

theorem main : H1 → H2 → OMA.R_oeis_a081515_R1_H2_R1_H2_R1.H4 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 3448
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a081515_R1_H2_R1_H2_R1_H4_R1
