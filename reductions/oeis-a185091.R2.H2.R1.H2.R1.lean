import OMAReductions.R_oeis_a185091_R2_H2_R1

-- Reduction oeis-a185091.R2.H2.R1.H2.R1 of step oeis-a185091.R2.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a185091_R2_H2_R1_H2_R1

/-- The band `10151 < N ≤ 20000`: a finite check. -/
def H1 : Prop :=
  ∀ N : ℕ, 10151 < N → N ≤ 20000 → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

/-- The band `20000 < N ≤ 30000`: a finite check. -/
def H2 : Prop :=
  ∀ N : ℕ, 20000 < N → N ≤ 30000 → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

/-- The band `30000 < N ≤ 40000`: a finite check. -/
def H3 : Prop :=
  ∀ N : ℕ, 30000 < N → N ≤ 40000 → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

/-- The open rest: every `N > 40000`. -/
def H4 : Prop :=
  ∀ N : ℕ, 40000 < N → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a185091_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 N h0 hq0 hq1
  by_cases c1 : N ≤ 20000
  · exact h1 N h0 c1 hq0 hq1
  by_cases c2 : N ≤ 30000
  · exact h2 N (by omega) c2 hq0 hq1
  by_cases c3 : N ≤ 40000
  · exact h3 N (by omega) c3 hq0 hq1
  exact h4 N (by omega) hq0 hq1

end OMA.R_oeis_a185091_R2_H2_R1_H2_R1
