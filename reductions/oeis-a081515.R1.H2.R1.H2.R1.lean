import OMAReductions.R_oeis_a081515_R1_H2_R1

-- Reduction oeis-a081515.R1.H2.R1.H2.R1 of step oeis-a081515.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (checked by trial division in
the kernel), and the open rest.
-/

namespace OMA.R_oeis_a081515_R1_H2_R1_H2_R1

/-- The band `220 < n ≤ 600`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 220 < n → n ≤ 600 → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

/-- The band `600 < n ≤ 1000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1000 → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

/-- The band `1000 < n ≤ 1400`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1400 → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

/-- The open rest: every `n > 1400`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1400 < n → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a081515_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 600
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 1000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 1400
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a081515_R1_H2_R1_H2_R1
