import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R2

-- Step InvariantSubspaceProblem.Invariant_subspace_problem.R2.H2: hypothesis H2 of reduction InvariantSubspaceProblem.Invariant_subspace_problem.R2
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R2.H2 := by
  classical
  intro m d h
  let V : ℕ → Submodule ℂ (Fin (d + 1) → ℂ) := fun N =>
    { carrier := { c | ∀ n < N, ∑ j : Fin (d + 1), c j * m (n + j.val) = 0 }
      add_mem' := by
        intro a b ha hb n hn
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha n hn, hb n hn, add_zero]
      zero_mem' := by
        intro n _
        simp
      smul_mem' := by
        intro r a ha n hn
        simp only [Set.mem_setOf_eq] at ha ⊢
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha n hn, mul_zero] }
  have hanti : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → V N₂ ≤ V N₁ := by
    intro N₁ N₂ hle c hc n hn
    exact hc n (lt_of_lt_of_le hn hle)
  have hex : ∃ r : ℕ, ∃ N : ℕ, Module.finrank ℂ (V N) = r := ⟨_, 0, rfl⟩
  let r0 : ℕ := Nat.find hex
  obtain ⟨N0, hN0⟩ := Nat.find_spec hex
  have hstab : ∀ N : ℕ, N0 ≤ N → V N = V N0 := by
    intro N hle
    have hsub : V N ≤ V N0 := hanti hle
    have hfr_le : Module.finrank ℂ (V N) ≤ Module.finrank ℂ (V N0) :=
      Submodule.finrank_mono hsub
    have hfr_ge : r0 ≤ Module.finrank ℂ (V N) := Nat.find_min' hex ⟨N, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  obtain ⟨c, hcne, hc⟩ := h N0
  refine ⟨c, hcne, fun n => ?_⟩
  have hmem : c ∈ V (max N0 (n + 1)) := by
    rw [hstab (max N0 (n + 1)) (le_max_left _ _)]
    exact hc
  exact hmem n (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _))
