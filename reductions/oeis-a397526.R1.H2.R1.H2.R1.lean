import OMAReductions.R_oeis_a397526_R1_H2_R1

-- Reduction oeis-a397526.R1.H2.R1.H2.R1 of step oeis-a397526.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a397526_R1_H2_R1_H2_R1

/-- The band `350 < n ≤ 2000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 2000 → 0 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1)

/-- The band `2000 < n ≤ 4000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 4000 → 0 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1)

/-- The band `4000 < n ≤ 6000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 6000 → 0 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1)

/-- The open rest: every `n > 6000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 6000 < n → 0 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a397526_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 2000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 4000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 6000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a397526_R1_H2_R1_H2_R1
