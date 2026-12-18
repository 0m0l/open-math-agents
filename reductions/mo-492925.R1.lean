import OMAStatements.S_mo_492925

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_492925_R1

open OMA.S_mo_492925 (Covers DifferentiableTransitions)

/-- A disjoint chart subcover gives a `C^1` subatlas, without requiring any
regularity of the other charts. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))),
    (∃ D ⊆ A, Covers D ∧ D.Pairwise (fun e f => Disjoint e.source f.source)) →
    ∃ B ⊆ A, Covers B ∧
      ∀ e ∈ B, ∀ f ∈ B, ContDiffOn ℝ 1 (e.symm.trans f) (e.symm.trans f).source

/-- The remaining case: the differentiable atlas has no disjoint chart subcover. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))),
    Covers A → DifferentiableTransitions A A →
    (¬ ∃ D ⊆ A, Covers D ∧ D.Pairwise (fun e f => Disjoint e.source f.source)) →
    ∃ B : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      Covers B ∧
      (∀ e ∈ B, ∀ f ∈ B, ContDiffOn ℝ 1 (e.symm.trans f) (e.symm.trans f).source) ∧
      DifferentiableTransitions A B ∧ DifferentiableTransitions B A

lemma disjoint_subcover_case : H1 := by
  classical
  intro n M _ A hD
  obtain ⟨D, hDA, hcov, hdis⟩ := hD
  refine ⟨D, hDA, hcov, ?_⟩
  intro e he f hf
  by_cases hef : e = f
  · subst f
    refine contDiffOn_id.congr ?_
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    rw [OpenPartialHomeomorph.trans_apply]
    exact e.right_inv hx.1
  · have hEmpty : (e.symm.trans f).source = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact Set.disjoint_left.mp (hdis he hf hef) (e.symm.map_source hx.1) hx.2
    rw [hEmpty]
    exact contDiffOn_empty

theorem main : H1 → H2 → type_of% @OMA.S_mo_492925.main := by
  classical
  intro h1 h2 n M _ _ _ A hcov hdiff
  by_cases hD : ∃ D ⊆ A, Covers D ∧ D.Pairwise (fun e f => Disjoint e.source f.source)
  · obtain ⟨B, hBA, hBcov, hBsmooth⟩ := h1 n M A hD
    refine ⟨B, hBcov, hBsmooth, ?_, ?_⟩
    · intro e he f hf
      exact hdiff e he f (hBA hf)
    · intro e he f hf
      exact hdiff e (hBA he) f hf
  · exact h2 n M A hcov hdiff hD

end OMA.R_mo_492925_R1
