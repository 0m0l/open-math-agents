import OMAStatements.S_mo_492293

open Metric OMA.S_mo_492293

theorem OMA.solution : type_of% @OMA.S_mo_492293.main := by
  have center (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) :
      kob v = ‖v‖ := by
    apply IsLeast.csInf_eq
    constructor
    · let c : ℂ := ‖v‖
      let w := c⁻¹ • v
      have hc : ‖c‖ = ‖v‖ := by simp [c]
      have hw : ‖w‖ ≤ 1 := by
        rw [show w = c⁻¹ • v from rfl, norm_smul, norm_inv, hc]
        by_cases h : v = 0
        · simp [h]
        · exact le_of_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h))
      refine ⟨c, fun z => z • w, hc.symm, zero_smul _ _, ?_, ?_, ?_⟩
      · exact (differentiable_id.smul_const w).differentiableOn
      · intro z hz
        rw [mem_ball, dist_zero_right] at hz ⊢
        rw [norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hw) hz
      · rw [((hasDerivAt_id' (0 : ℂ)).smul_const w).deriv, one_smul]
        by_cases h : v = 0
        · simp [w, h]
        · have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ norm_ne_zero_iff.mpr h)
          exact smul_inv_smul₀ hc' v
    · rintro r ⟨c, f, rfl, hf, hd, hm, hv⟩
      have h := Complex.norm_deriv_le_one_of_mapsTo_ball hd
        (by rw [hf]; exact hm.mono_right ball_subset_closedBall) zero_lt_one
      rw [← hv, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) h
  refine ⟨center, ?_⟩
  intro E F _ _ _ _ _ _
  rintro ⟨B, hB⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  let u : E × F := (x, 0)
  let v : E × F := (0, y)
  have hp : kob (u+v)^2 + kob (u-v)^2 = 2 * (kob u^2 + kob v^2) := by
    simp only [← hB, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  simp [center, u, v, Prod.norm_def] at hp
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h] at hp
    nlinarith [norm_pos_iff.mpr hx]
  · rw [max_eq_left h] at hp
    nlinarith [norm_pos_iff.mpr hy]
