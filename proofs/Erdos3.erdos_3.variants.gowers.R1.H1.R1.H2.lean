import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1.H2 := by
  intro d
  let c : ℝ := 1 / (2 * ((d : ℝ) + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hc).eventually (eventually_ge_atTop 2)] with x hx h
  change 2 ≤ x ^ c at h
  refine ⟨⌈x ^ c⌉₊, Nat.le_ceil _, ?_⟩
  have bound : (⌈x ^ c⌉₊ : ℝ) ≤ x ^ (c + c) := by
    rw [Real.rpow_add hx]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ x ^ c by positivity)
    nlinarith
  rw [← pow_succ']
  refine (pow_le_pow_left₀ (by positivity) bound (d + 1)).trans ?_
  rw [← Real.rpow_mul_natCast hx.le, Nat.cast_succ,
    show (c + c) * ((d : ℝ) + 1) = 1 by unfold c; field_simp; ring,
    Real.rpow_one]
