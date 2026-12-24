import OMAReductions.R_oeis_a020735_R1_H2_R1

/-!
# oeis-a020735.R1.H2.R1.H2 — witness certificates for 1155 through 33921

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a020735_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1155 ≤ n → n ≤ 33921 → n % 2 = 1 → ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p

def H2 : Prop := ∀ n : ℕ, 33921 < n → n % 2 = 1 → ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p

theorem main : H1 → H2 → OMA.R_oeis_a020735_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2

  by_cases hs : n ≤ 33921
  · exact h₁ n (by omega) hs (by omega)
  exact h₂ n (by omega) (by omega)

end OMA.R_oeis_a020735_R1_H2_R1_H2_R1
