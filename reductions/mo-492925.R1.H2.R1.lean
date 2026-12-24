import OMAReductions.R_mo_492925_R1

namespace OMA.R_mo_492925_R1_H2_R1

open OMA.S_mo_492925 (Covers DifferentiableTransitions)

/-- Low-dimensional case (`n ≤ 3`). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 3 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))),
    Covers A → DifferentiableTransitions A A →
    (¬ ∃ D ⊆ A, Covers D ∧ D.Pairwise (fun e f => Disjoint e.source f.source)) →
    ∃ B : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      Covers B ∧
      (∀ e ∈ B, ∀ f ∈ B, ContDiffOn ℝ 1 (e.symm.trans f) (e.symm.trans f).source) ∧
      DifferentiableTransitions A B ∧ DifferentiableTransitions B A

/-- Higher-dimensional case (`4 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))),
    Covers A → DifferentiableTransitions A A →
    (¬ ∃ D ⊆ A, Covers D ∧ D.Pairwise (fun e f => Disjoint e.source f.source)) →
    ∃ B : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      Covers B ∧
      (∀ e ∈ B, ∀ f ∈ B, ContDiffOn ℝ 1 (e.symm.trans f) (e.symm.trans f).source) ∧
      DifferentiableTransitions A B ∧ DifferentiableTransitions B A

theorem main : H1 → H2 → OMA.R_mo_492925_R1.H2 := by
  intro h1 h2 n M _ _ _ A hcov hdiff hno
  by_cases hn : n ≤ 3
  · exact h1 n hn M A hcov hdiff hno
  · exact h2 n (by omega) M A hcov hdiff hno

end OMA.R_mo_492925_R1_H2_R1
