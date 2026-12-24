import OMAStatements.S_mo_306963

-- Upstream: statements/mo-306963.lean (declaration OMA.S_mo_306963.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open Real OMA.S_mo_306963 in
theorem OMA.solution : type_of% @OMA.S_mo_306963.main := by
  intro n hn p hp
  have key : ∀ q : V n, pd p q = π/2 ↔ inner ℝ p q = 0 := by
    intro q; unfold pd; rw [arccos_eq_pi_div_two, abs_eq_zero]
  refine ⟨?_, ?_⟩
  · ext q; simp only [Set.mem_setOf_eq, key]
  · intro q hq hpq
    rw [key] at hpq
    have hqp : inner ℝ q p = 0 := by rw [real_inner_comm]; exact hpq
    have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
    have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
    have hin : ∀ s t : ℝ, inner ℝ (arc p q s) (arc p q t) = cos (t - s) := by
      intro s t
      simp only [arc, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hpp, hqq, hpq, hqp]
      rw [cos_sub]; ring
    refine ⟨by simp [arc], by simp [arc], ?_, ?_, ?_⟩
    · intro t
      have h := hin t t
      rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at h
      have h0 : 0 ≤ ‖arc p q t‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖arc p q t‖ - 1)]
    · intro s t hs hst ht
      unfold pd
      rw [hin, abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩),
        arccos_cos (by linarith) (by linarith [pi_pos])]
    · intro t ht
      unfold pd
      calc arccos |inner ℝ p (arc p q t)| ≤ π/2 := arccos_le_pi_div_two.2 (abs_nonneg _)
        _ < t := ht
