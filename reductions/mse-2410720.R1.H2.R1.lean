import OMAReductions.R_mse_2410720_R1

-- Reduction mse-2410720.R1.H2.R1 of step mse-2410720.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_mse_2410720_R1_H2_R1

/-- The band `2000 < m ≤ 2150`: a finite check. -/
def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m ≤ 2150 → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

/-- The band `2150 < m ≤ 2300`: a finite check. -/
def H2 : Prop :=
  ∀ m : ℕ, 2150 < m → m ≤ 2300 → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

/-- The band `2300 < m ≤ 2450`: a finite check. -/
def H3 : Prop :=
  ∀ m : ℕ, 2300 < m → m ≤ 2450 → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

/-- The open rest: every `m > 2450`. -/
def H4 : Prop :=
  ∀ m : ℕ, 2450 < m → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_2410720_R1.H2 := by
  intro h1 h2 h3 h4 m h0
  by_cases c1 : m ≤ 2150
  · exact h1 m h0 c1
  by_cases c2 : m ≤ 2300
  · exact h2 m (by omega) c2
  by_cases c3 : m ≤ 2450
  · exact h3 m (by omega) c3
  exact h4 m (by omega)

end OMA.R_mse_2410720_R1_H2_R1
-- ci-retrigger
