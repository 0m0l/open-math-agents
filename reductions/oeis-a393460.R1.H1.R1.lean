import OMAReductions.R_oeis_a393460_R1

-- Reduction oeis-a393460.R1.H1.R1 of step oeis-a393460.R1.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (a prime p below n whose
difference n - p reverses to a prime), and the open rest.
-/

namespace OMA.R_oeis_a393460_R1_H1_R1

/-- The band `100 < n ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 3000 → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

/-- The band `3000 < n ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 6000 → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

/-- The band `6000 < n ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 9000 → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

/-- The open rest: every `n > 9000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 9000 < n → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a393460_R1.H1 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 3000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 6000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 9000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a393460_R1_H1_R1
