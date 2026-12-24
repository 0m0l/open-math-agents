import OMAReductions.R_oeis_a020483_R1_H2_R1

/-!
# oeis-a020483.R1.H2.R1.H4 — witness certificates for 5501 through 21884

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a020483_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 5501 ≤ n → n ≤ 21884 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime

def H2 : Prop := ∀ n : ℕ, 21884 < n → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a020483_R1_H2_R1.H4 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 21884
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a020483_R1_H2_R1_H4_R1
