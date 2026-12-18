import OMAReductions.R_oeis_a069003_R2

-- Reduction oeis-a069003.R2.H1.R1 of step oeis-a069003.R2.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each settled by an explicit table of d
with n^2 + d^2 prime (checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_oeis_a069003_R2_H1_R1

/-- The band `700 < n ≤ 1000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 700 < n → n ≤ 1000 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

/-- The band `1000 < n ≤ 1300`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1300 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

/-- The band `1300 < n ≤ 1600`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 1600 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

/-- The open rest: every `n > 1600`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1600 < n → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069003_R2.H1 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 1000
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 1300
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 1600
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a069003_R2_H1_R1
