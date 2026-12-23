import OMAReductions.R_oeis_a007944_R1_H2_R1

-- Reduction oeis-a007944.R1.H2.R1.H2.R1 of step oeis-a007944.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a007944_R1_H2_R1_H2_R1

/-- The band `10150 < n ≤ 20000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 10150 < n → n ≤ 20000 → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

/-- The band `20000 < n ≤ 30000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 30000 → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

/-- The band `30000 < n ≤ 40000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 30000 < n → n ≤ 40000 → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

/-- The open rest: every `n > 40000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 40000 < n → Even n → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a007944_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 20000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 30000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 40000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a007944_R1_H2_R1_H2_R1
