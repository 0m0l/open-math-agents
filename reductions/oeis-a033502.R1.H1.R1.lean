import OMAReductions.R_oeis_a033502_R1

namespace OMA.R_oeis_a033502_R1_H1_R1

open scoped Classical

/-- Initial thresholds `B ≤ 3`: certified at `T = 3` (`3^5 = 243`) by 9 Chernick prime triples. -/
def H1 : Prop :=
  ∀ B : ℕ, B ≤ 3 → ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14*n+13) + 1) ∧ IsPrimePow (12 * (14*n+13) + 1) ∧
    IsPrimePow (18 * (14*n+13) + 1)).card

/-- Remaining thresholds `4 ≤ B`. -/
def H2 : Prop :=
  ∀ B : ℕ, 4 ≤ B → ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14*n+13) + 1) ∧ IsPrimePow (12 * (14*n+13) + 1) ∧
    IsPrimePow (18 * (14*n+13) + 1)).card

theorem main : H1 → H2 → OMA.R_oeis_a033502_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 3
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a033502_R1_H1_R1
