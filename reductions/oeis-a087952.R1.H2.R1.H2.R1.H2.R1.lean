import OMAReductions.R_oeis_a087952_R1_H2_R1_H2_R1

/-!
# oeis-a087952.R1.H2.R1.H2.R1.H2 — witness certificates for 2001 through 6096

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a087952_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 2001 ≤ n → n ≤ 6096 → ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

def H2 : Prop := ∀ n : ℕ, 6096 < n → ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a087952_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 6096
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a087952_R1_H2_R1_H2_R1_H2_R1
