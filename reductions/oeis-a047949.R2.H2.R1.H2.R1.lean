import OMAReductions.R_oeis_a047949_R2_H2_R1

-- Reduction oeis-a047949.R2.H2.R1.H2.R1 of step oeis-a047949.R2.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a047949_R2_H2_R1_H2_R1

/-- The band `20150 < n ≤ 30000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 20150 < n → n ≤ 30000 → 2 ≤ n → Even n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- The band `30000 < n ≤ 40000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 30000 < n → n ≤ 40000 → 2 ≤ n → Even n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- The band `40000 < n ≤ 50000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 40000 < n → n ≤ 50000 → 2 ≤ n → Even n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- The open rest: every `n > 50000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 50000 < n → 2 ≤ n → Even n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a047949_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0 hq1
  by_cases c1 : n ≤ 30000
  · exact h1 n h0 c1 hq0 hq1
  by_cases c2 : n ≤ 40000
  · exact h2 n (by omega) c2 hq0 hq1
  by_cases c3 : n ≤ 50000
  · exact h3 n (by omega) c3 hq0 hq1
  exact h4 n (by omega) hq0 hq1

end OMA.R_oeis_a047949_R2_H2_R1_H2_R1
