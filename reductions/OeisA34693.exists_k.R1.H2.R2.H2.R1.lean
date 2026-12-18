import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2

-- Reduction OeisA34693.exists_k.R1.H2.R2.H2.R1 of step OeisA34693.exists_k.R1.H2.R2.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each settled by an explicit table of k < 4m
with 4mk + 1 prime (checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1

/-- The band `500 < m ≤ 1500`: a finite check. -/
def H1 : Prop :=
  ∀ m : ℕ, 500 < m → m ≤ 1500 → ∃ k < 4 * m, (4 * m * k + 1).Prime

/-- The band `1500 < m ≤ 2500`: a finite check. -/
def H2 : Prop :=
  ∀ m : ℕ, 1500 < m → m ≤ 2500 → ∃ k < 4 * m, (4 * m * k + 1).Prime

/-- The band `2500 < m ≤ 3500`: a finite check. -/
def H3 : Prop :=
  ∀ m : ℕ, 2500 < m → m ≤ 3500 → ∃ k < 4 * m, (4 * m * k + 1).Prime

/-- The open rest: every `m > 3500`. -/
def H4 : Prop :=
  ∀ m : ℕ, 3500 < m → ∃ k < 4 * m, (4 * m * k + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA34693_exists_k_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 m h0
  by_cases c1 : m ≤ 1500
  · exact h1 m h0 c1
  by_cases c2 : m ≤ 2500
  · exact h2 m (by omega) c2
  by_cases c3 : m ≤ 3500
  · exact h3 m (by omega) c3
  exact h4 m (by omega)

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1
