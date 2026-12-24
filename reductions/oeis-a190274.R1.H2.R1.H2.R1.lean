import OMAReductions.R_oeis_a190274_R1_H2_R1

/-!
# oeis-a190274.R1.H2.R1.H2 — witness certificates for 551 through 16934

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a190274_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 551 ≤ n → n ≤ 16934 → n.Prime → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ n * p1 = p1 + p2 + 1

def H2 : Prop := ∀ n : ℕ, 16934 < n → n.Prime → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ n * p1 = p1 + p2 + 1

theorem main : H1 → H2 → OMA.R_oeis_a190274_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2

  by_cases hs : n ≤ 16934
  · exact h₁ n (by omega) hs h1
  exact h₂ n (by omega) h1

end OMA.R_oeis_a190274_R1_H2_R1_H2_R1
