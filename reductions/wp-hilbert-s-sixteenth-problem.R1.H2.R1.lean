import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R1

namespace OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1

open OMA.S_wp_hilbert_s_sixteenth_problem

/-- Cubic planar polynomial vector fields (`n = 3`, degree at least `2`) admit a uniform finite
bound `H(3)` on the number of limit cycles. -/
def H1 : Prop :=
  ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ 3 → Q.totalDegree ≤ 3 →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

/-- Higher-degree planar polynomial vector fields (`4 ≤ n`, degree at least `2`) admit a uniform
finite bound `H(n)` on the number of limit cycles. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R1.H2 := by
  intro hCubic hHigh n hn3
  by_cases hn : n = 3
  · subst hn
    exact hCubic
  · exact hHigh n (by omega)

end OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1
