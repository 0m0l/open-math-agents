import OMAReductions.R_wp_finite_lattice_representation_problem_R2

-- Step wp-finite-lattice-representation-problem.R2.H2: hypothesis H2 of reduction wp-finite-lattice-representation-problem.R2
-- Credit: @derek1403
-- H2 := ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),     ∃ (A : Type) (_ : Finite A) (_ : MulAction G A) (a : A),       (∀ x : A, ∃ g : G, g • a = x) ∧ MulAction.stabilizer G a = H

theorem OMA.solution : OMA.R_wp_finite_lattice_representation_problem_R2.H2 := by
  intro G _ _ H
  refine ⟨G ⧸ H, inferInstance, inferInstance, (QuotientGroup.mk 1 : G ⧸ H), ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x fun g => ?_
    exact ⟨g, by simp [QuotientGroup.mk_mul_of_mem]⟩
  · ext g
    simp [MulAction.mem_stabilizer_iff, QuotientGroup.eq_one_iff]
