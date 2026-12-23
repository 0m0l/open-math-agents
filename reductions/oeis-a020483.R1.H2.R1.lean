import OMAReductions.R_oeis_a020483_R1

-- Reduction oeis-a020483.R1.H2.R1 of step oeis-a020483.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each settled by an explicit table of primes p
with p + 2n prime (checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_oeis_a020483_R1_H2_R1

/-- The band `999 < n ≤ 2500`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 999 < n → n ≤ 2500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime

/-- The band `2500 < n ≤ 4000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 2500 < n → n ≤ 4000 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime

/-- The band `4000 < n ≤ 5500`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 5500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime

/-- The open rest: every `n > 5500`. -/
def H4 : Prop :=
  ∀ n : ℕ, 5500 < n → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a020483_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 2500
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 4000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 5500
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a020483_R1_H2_R1
