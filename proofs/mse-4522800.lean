import OMAStatements.S_mse_4522800

/- Based on #201199 and the earlier ratio test proof in #188974, following
Mathlib's ContinuousLinearMap.exists_preimage_norm_le (Apache 2.0,
copyright 2019 Sebastien Gouezel). Sum the residuals and cancel the tail. -/
open OMA.S_mse_4522800 Function Metric Set

theorem OMA.solution : type_of% @OMA.S_mse_4522800.main := by
  intro 𝕜 E F _ _ _ _ _ _ _ T
  have bi (hT : Surjective T) : uniformBallImage T := by
    obtain ⟨C, hC, hb⟩ := T.exists_preimage_norm_le hT
    refine ⟨C⁻¹, inv_pos.mpr hC, fun x ε _ y hy => ?_⟩
    obtain ⟨w, hw, hn⟩ := hb (y - T x)
    refine ⟨x + w, ?_, by rw [T.map_add, hw, add_sub_cancel]⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_ball, dist_eq_norm, lt_inv_mul_iff₀ hC] at hy
    exact hn.trans_lt hy
  have bc (hT : uniformBallImage T) : uniformBallClosure T :=
    let ⟨r, hr, h⟩ := hT
    ⟨r, hr, fun x ε hε => (h x ε hε).trans subset_closure⟩
  have sb (hT : uniformBallClosure T) : Surjective T := by
    obtain ⟨r, hr, h⟩ := hT
    have approx (y : F) : ∃ x, ‖y - T x‖ ≤ 1/2 * ‖y‖ ∧ ‖x‖ ≤ 2/r * ‖y‖ := by
      by_cases hy : y = 0
      · exact ⟨0, by simp [hy]⟩
      have hp := norm_pos_iff.mpr hy
      have hyb : y ∈ ball (T 0) (r * (2/r * ‖y‖)) := by
        rw [map_zero, mem_ball_zero_iff, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
        linarith
      obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ :=
        mem_closure_iff.mp (h 0 _ (by positivity) hyb) (1/2 * ‖y‖) (by positivity)
      exact ⟨x, by rw [← dist_eq_norm]; exact hd.le, (mem_ball_zero_iff.mp hx).le⟩
    choose g hg using approx
    intro y
    let u (n : ℕ) := (fun z => z - T (g z))^[n] y
    have hu (n : ℕ) : u (n+1) = u n - T (g (u n)) := iterate_succ_apply' _ _ _
    have hs : Summable (fun n => ‖u n‖) := by
      apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
      exact Filter.Eventually.of_forall fun n => by simpa [hu] using (hg (u n)).1
    have ht : Summable (fun n => g (u n)) :=
      .of_norm_bounded (hs.mul_left (2/r)) fun n => (hg _).2
    have hsum := hs.of_norm
    have tail := (summable_nat_add_iff 1).mpr hsum
    refine ⟨∑' n, g (u n), ?_⟩
    rw [T.map_tsum ht]
    have eq (n : ℕ) : T (g (u n)) = u n - u (n+1) := by rw [hu, sub_sub_cancel]
    simp_rw [eq]
    rw [hsum.tsum_sub tail, hsum.tsum_eq_zero_add, add_sub_cancel_right]
    rfl
  exact ⟨⟨bi, sb ∘ bc⟩, ⟨bc ∘ bi, sb⟩⟩
