import OMAReductions.R_oeis_a060324_R2

-- Reduction oeis-a060324.R2.H1.R1 of step oeis-a060324.R2.H1
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (a prime q with n * (q + 1) - 1
prime, checked by trial division), and the open rest.
-/

namespace OMA.R_oeis_a060324_R2_H1_R1

/-- The band `2000 < n ≤ 5000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 5000 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

/-- The band `5000 < n ≤ 8000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 8000 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

/-- The band `8000 < n ≤ 11000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 11000 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

/-- The open rest: every `n > 11000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 11000 < n → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a060324_R2.H1 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 5000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 8000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 11000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a060324_R2_H1_R1
-- ci-retrigger 2

