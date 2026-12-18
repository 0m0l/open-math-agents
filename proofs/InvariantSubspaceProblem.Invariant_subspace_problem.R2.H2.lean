import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R2
import Mathlib

/-!
For each `N` the coefficient vectors annihilating the first `N` rows form a subspace `V N` of
`Fin (d + 1) → ℂ`. These subspaces decrease with `N` and are all nonzero by hypothesis. Take `N₀`
where the dimension of `V N` is least; every later `V N` is contained in `V N₀` with the same
dimension, so equals it. A nonzero vector of `V N₀` then annihilates every row.
-/

theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R2.H2 := by
  intro m d h
  classical
  let V : ℕ → Submodule ℂ (Fin (d + 1) → ℂ) := fun N =>
    { carrier := {c | ∀ n < N, ∑ j : Fin (d + 1), c j * m (n + j.val) = 0}
      add_mem' := by
        intro a b ha hb n hn
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [ha n hn, hb n hn, add_zero]
      zero_mem' := by
        intro n _
        simp
      smul_mem' := by
        intro r a ha n hn
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, ha n hn, mul_zero] }
  have hmem : ∀ N c, c ∈ V N ↔ ∀ n < N, ∑ j : Fin (d + 1), c j * m (n + j.val) = 0 :=
    fun _ _ => Iff.rfl
  have hanti : ∀ N N', N ≤ N' → V N' ≤ V N := by
    intro N N' hle c hc
    rw [hmem] at hc ⊢
    exact fun n hn => hc n (lt_of_lt_of_le hn hle)
  have hne : ∀ N, V N ≠ ⊥ := by
    intro N hbot
    obtain ⟨c, hc0, hc⟩ := h N
    have hcV : c ∈ V N := (hmem N c).mpr hc
    rw [hbot, Submodule.mem_bot] at hcV
    exact hc0 hcV
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ N, Module.finrank ℂ (V N₀) ≤ Module.finrank ℂ (V N) := by
    have hex : ∃ k, ∃ N, Module.finrank ℂ (V N) = k := ⟨_, 0, rfl⟩
    obtain ⟨N₀, hN₀⟩ := Nat.find_spec hex
    refine ⟨N₀, fun N => ?_⟩
    rw [hN₀]
    exact Nat.find_min' hex ⟨N, rfl⟩
  have hstab : ∀ N, N₀ ≤ N → V N = V N₀ := by
    intro N hN
    apply Submodule.eq_of_le_of_finrank_eq (hanti N₀ N hN)
    exact le_antisymm (Submodule.finrank_mono (hanti N₀ N hN)) (hN₀ N)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne N₀)
  refine ⟨c, hc0, fun n => ?_⟩
  have hcN : c ∈ V (max N₀ (n + 1)) := by
    rw [hstab _ (le_max_left _ _)]
    exact hc
  exact (hmem _ c).mp hcN n (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _))
