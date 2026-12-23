import OMAReductions.R_oeis_a059998_R2_H2_R1

-- Reduction oeis-a059998.R2.H2.R1.H2.R1 of step oeis-a059998.R2.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a059998_R2_H2_R1_H2_R1

/-- The band `18155 < n ≤ 21000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 18155 < n → n ≤ 21000 → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- The band `21000 < n ≤ 24000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 21000 < n → n ≤ 24000 → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- The band `24000 < n ≤ 27000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 24000 < n → n ≤ 27000 → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- The open rest: every `n > 27000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 27000 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a059998_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 21000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 24000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 27000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a059998_R2_H2_R1_H2_R1
