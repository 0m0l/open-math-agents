import OMAReductions.R_oeis_a155904_R1

/-!
# oeis-a155904.R1.H2 — witness certificates for 501 through 33267

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The first hypothesis is proved in the companion file. The unbounded tail remains open.
-/

namespace OMA.R_oeis_a155904_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 501 ≤ n → n ≤ 33267 → Odd n → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ n = p + 2 ^ x + 5 * 2 ^ y

def H2 : Prop := ∀ n : ℕ, 33267 < n → Odd n → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ n = p + 2 ^ x + 5 * 2 ^ y

theorem main : H1 → H2 → OMA.R_oeis_a155904_R1.H2 := by
  intro h₁ h₂ n h0 h1 h2
  simp only [Nat.odd_iff] at *
  by_cases hs : n ≤ 33267
  · exact h₁ n (by omega) hs (Nat.odd_iff.mpr (by omega))
  exact h₂ n (by omega) (Nat.odd_iff.mpr (by omega))

end OMA.R_oeis_a155904_R1_H2_R1
