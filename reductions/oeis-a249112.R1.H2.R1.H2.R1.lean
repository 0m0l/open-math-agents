import OMAReductions.R_oeis_a249112_R1_H2_R1

/-!
# oeis-a249112.R1.H2.R1.H2 — witness certificates for 351 through 16734

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a249112_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 351 ≤ n → n ≤ 16734 → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 16734 < n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249112_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 16734
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a249112_R1_H2_R1_H2_R1
