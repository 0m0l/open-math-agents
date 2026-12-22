import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2

-- Reduction OeisA34693.exists_k.R1.H2.R2.H1.R1 of step OeisA34693.exists_k.R1.H2.R2.H1
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

/-- The band `2000 < m ≤ 4000`: a finite check. -/
def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m ≤ 4000 → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

/-- The band `4000 < m ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ m : ℕ, 4000 < m → m ≤ 6000 → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

/-- The band `6000 < m ≤ 8000`: a finite check. -/
def H3 : Prop :=
  ∀ m : ℕ, 6000 < m → m ≤ 8000 → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

/-- The open rest: every `m > 8000`. -/
def H4 : Prop :=
  ∀ m : ℕ, 8000 < m → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA34693_exists_k_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 m h0 hp
  by_cases c1 : m ≤ 4000
  · exact h1 m h0 c1 hp
  by_cases c2 : m ≤ 6000
  · exact h2 m (by omega) c2 hp
  by_cases c3 : m ≤ 8000
  · exact h3 m (by omega) c3 hp
  exact h4 m (by omega) hp

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1
-- ci-retrigger
