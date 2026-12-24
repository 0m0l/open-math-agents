import OMAReductions.R_oeis_a079629_R1_H2_R1

/-!
# oeis-a079629.R1.H2.R1.H2 — witness certificates for 451 through 4546

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a079629_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 451 ≤ n → n ≤ 4546 → n.Prime → (n+2).Prime → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ n ^ 2 < r ∧ r + 2 < (n + 2) ^ 2

def H2 : Prop := ∀ n : ℕ, 4546 < n → n.Prime → (n+2).Prime → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ n ^ 2 < r ∧ r + 2 < (n + 2) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a079629_R1_H2_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2

  by_cases hs : n ≤ 4546
  · exact h₁ n (by omega) hs h1 h2
  exact h₂ n (by omega) h1 h2

end OMA.R_oeis_a079629_R1_H2_R1_H2_R1
