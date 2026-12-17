import OMAReductions.R_wp_hilbert_arnold_problem_R1

/-!
Splits `wp-hilbert-arnold-problem.R1.H2` (local cyclicity at compact supports containing an
equilibrium, including polycycles) into low-codimension parameter families (`n ≤ 2`) and
higher-codimension families (`3 ≤ n`).
-/

open Set TopologicalSpace OMA.S_wp_hilbert_arnold_problem

namespace OMA.R_wp_hilbert_arnold_problem_R1_H2_R1

/-- Local cyclicity at equilibrium-bearing supports for parameter dimension `n ≤ 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

/-- Local cyclicity at equilibrium-bearing supports for parameter dimension `3 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

theorem main : H1 → H2 → OMA.R_wp_hilbert_arnold_problem_R1.H2 := by
  intro h1 h2 n U B hU hB hBU
  by_cases hn : n ≤ 2
  · exact h1 n hn U B hU hB hBU
  · exact h2 n (by omega) U B hU hB hBU

end OMA.R_wp_hilbert_arnold_problem_R1_H2_R1
