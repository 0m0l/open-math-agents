import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1

/-!
Split tail 4 ≤ n at n = 304.
-/

namespace OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1_H2_R1

open OMA.S_wp_hilbert_s_sixteenth_problem

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wp_hilbert_s_sixteenth_problem_R1_H2_R1_H2_R1
