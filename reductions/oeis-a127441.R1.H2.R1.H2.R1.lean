import OMAReductions.R_oeis_a127441_R1_H2_R1

-- Reduction oeis-a127441.R1.H2.R1.H2.R1 of step oeis-a127441.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (a prime p with n < p and
(p - n) ^ 2 ≤ n, checked by trial division), and the open rest.
-/

namespace OMA.R_oeis_a127441_R1_H2_R1_H2_R1

/-- The band `266 < n ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 266 < n → n ≤ 3000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

/-- The band `3000 < n ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 6000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

/-- The band `6000 < n ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 9000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

/-- The open rest: every `n > 9000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 9000 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a127441_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 3000
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 6000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 9000
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a127441_R1_H2_R1_H2_R1
