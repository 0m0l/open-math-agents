import OMAReductions.R_oeis_a249061_R1

-- Reduction oeis-a249061.R1.H2.R1 of step oeis-a249061.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_oeis_a249061_R1_H2_R1

/-- The band `999 < n ≤ 3500`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 999 < n → n ≤ 3500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

/-- The band `3500 < n ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 3500 < n → n ≤ 6000 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

/-- The band `6000 < n ≤ 8500`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 8500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

/-- The open rest: every `n > 8500`. -/
def H4 : Prop :=
  ∀ n : ℕ, 8500 < n → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a249061_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 3500
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 6000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 8500
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a249061_R1_H2_R1
-- ci-retrigger
