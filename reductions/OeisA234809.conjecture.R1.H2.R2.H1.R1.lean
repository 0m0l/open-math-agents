import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2

-- Reduction OeisA234809.conjecture.R1.H2.R2.H1.R1 of step OeisA234809.conjecture.R1.H2.R2.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division; a composite p is refuted by a divisor), and the open rest.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1

/-- The band `4000 < n ≤ 10000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 10000 → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

/-- The band `10000 < n ≤ 16000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 16000 → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

/-- The band `16000 < n ≤ 22000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 16000 < n → n ≤ 22000 → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

/-- The open rest: every `n > 22000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 22000 < n → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA234809_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 10000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 16000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 22000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1
