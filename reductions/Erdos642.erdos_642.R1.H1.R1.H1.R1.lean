import OMAReductions.R_Erdos642_erdos_642_R1_H1_R1

/-!
# Separate bounded-column and large-column incidence estimates

For a fixed bound on the number of columns, the first step isolates the uniform
finite-instance estimate. The second step retains the unbounded high-connectivity
problem, but only above a chosen column threshold. The two estimates combine by
taking the larger of their constants.
-/

namespace OMA.R_Erdos642_erdos_642_R1_H1_R1_H1_R1

open scoped Classical

/-- Uniform bounds for incidence systems with a prescribed finite column bound. -/
def H1 : Prop :=
  ∀ K d : ℕ, ∃ C : ℕ, ∀ (V : Type) [Fintype V] (R T : Finset V) (F : V → Finset V),
    Disjoint R T → (∀ x ∈ R, F x ⊆ T ∧ (F x).card = 4) →
    Erdos642.CyclesHaveMoreVerticesThanChords (SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)) →
    (∀ y ∈ T, d < (R.filter (fun x => y ∈ F x)).card) →
    (∀ A B : Finset V, A ⊂ T → B ⊂ T → A ∪ B = T →
      4 ≤ (A ∩ B).card + (R.filter (fun x => ¬ F x ⊆ A ∧ ¬ F x ⊆ B)).card) →
    T.card < K → R.card ≤ C*T.card

/-- The high-connectivity estimate above a chosen column threshold. -/
def H2 : Prop :=
  ∃ N d K C : ℕ, ∀ (V : Type) [Fintype V] (R T : Finset V) (F : V → Finset V),
    Disjoint R T → (∀ x ∈ R, F x ⊆ T ∧ (F x).card = 4) →
    Erdos642.CyclesHaveMoreVerticesThanChords (SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)) →
    N ≤ R.card + T.card → (∀ y ∈ T, d < (R.filter (fun x => y ∈ F x)).card) →
    (∀ A B : Finset V, A ⊂ T → B ⊂ T → A ∪ B = T →
      4 ≤ (A ∩ B).card + (R.filter (fun x => ¬ F x ⊆ A ∧ ¬ F x ⊆ B)).card) →
    K ≤ T.card → R.card ≤ C*T.card

theorem main : H1 → H2 → OMA.R_Erdos642_erdos_642_R1_H1_R1.H1 := by
  intro small large
  obtain ⟨N, d, K, C, large⟩ := large
  obtain ⟨D, small⟩ := small K d
  refine ⟨N, d, max C D, ?_⟩
  intro V inst R T F hdisj hF hG hN hdeg hcov
  by_cases hK : K ≤ T.card
  · exact (large V R T F hdisj hF hG hN hdeg hcov hK).trans
      (Nat.mul_le_mul_right T.card (Nat.le_max_left C D))
  · have hbound := small V R T F hdisj hF hG hdeg hcov (Nat.lt_of_not_ge hK)
    exact hbound.trans (Nat.mul_le_mul_right T.card (Nat.le_max_right C D))

end OMA.R_Erdos642_erdos_642_R1_H1_R1_H1_R1
