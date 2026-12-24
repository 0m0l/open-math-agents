import OMAReductions.R_oeis_a330775_R1

/-!
# oeis-a330775.R1.H2 — witness certificates for 401 through 65936

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a330775_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 401 ≤ n → n ≤ 65936 → n.Prime → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ n ∧ (m * n + 1).Prime

def H2 : Prop := ∀ n : ℕ, 65936 < n → n.Prime → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ n ∧ (m * n + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a330775_R1.H2 := by
  intro h₁ h₂ n h0 h1

  by_cases hs : n ≤ 65936
  · exact h₁ n (by omega) hs h1
  exact h₂ n (by omega) h1

end OMA.R_oeis_a330775_R1_H2_R1
