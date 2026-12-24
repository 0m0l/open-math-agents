import OMAReductions.R_oeis_a076768_R1

/-!
# oeis-a076768.R1.H1 — witness certificates for 1000001 through 1032768

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a076768_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1000001 ≤ n → n ≤ 1032768 → (∃ k : ℕ, n = k * (k + 1) / 2) ∨ (∃ k p : ℕ, Nat.Prime p ∧ n = k * (k + 1) / 2 + p)

def H2 : Prop := ∀ n : ℕ, 1032768 < n → (∃ k : ℕ, n = k * (k + 1) / 2) ∨ (∃ k p : ℕ, Nat.Prime p ∧ n = k * (k + 1) / 2 + p)

theorem main : H1 → H2 → OMA.R_oeis_a076768_R1.H1 := by
  intro h₁ h₂ n h0

  by_cases hs : n ≤ 1032768
  · exact h₁ n (by omega) hs
  exact h₂ n (by omega)

end OMA.R_oeis_a076768_R1_H1_R1
