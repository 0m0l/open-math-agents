import OMAReductions.R_oeis_a087811_R1_H2_R1_H2_R1

/-!
# oeis-a087811.R1.H2.R1.H2.R1.H2 — witness certificates for 501 through 2050

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a087811_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 501 ≤ n → n ≤ 2050 → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

def H2 : Prop := ∀ n : ℕ, 2050 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a087811_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 2050
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a087811_R1_H2_R1_H2_R1_H2_R1
