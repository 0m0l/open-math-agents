import OMAReductions.R_oeis_a220455_R1_H2_R1_H2_R1

/-!
# oeis-a220455.R1.H2.R1.H2.R1.H2 — witness certificates for 1901 through 5996

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a220455_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1901 ≤ n → n ≤ 5996 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 5996 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220455_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 5996
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a220455_R1_H2_R1_H2_R1_H2_R1
