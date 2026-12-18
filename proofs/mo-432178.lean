import OMAStatements.S_mo_432178

open OMA.S_mo_432178 Filter Topology

theorem mo432178_zero_of_tendsto (F : ℝ → ℝ) (v : ℝ) (hF : Tendsto F atTop (𝓝 v))
    (he : ∀ᶠ r : ℝ in atTop, F r = 0) : v = 0 :=
  tendsto_nhds_unique hF (tendsto_const_nhds.congr' (he.mono fun _ hr => hr.symm))

theorem mo432178_inv_sq : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)

theorem mo432178_inv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero

theorem mo432178_f_one (f : ℝ → ℝ) (C : ℝ)
    (tC : Tendsto (fun r : ℝ => r ^ 2 * (f r - 1)) atTop (𝓝 (-C))) :
    Tendsto f atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => (r ^ 2 * (f r - 1)) * (r ^ 2)⁻¹) atTop (𝓝 (-C * 0)) :=
    tC.mul mo432178_inv_sq
  have h2 : Tendsto (fun r : ℝ => 1 + (r ^ 2 * (f r - 1)) * (r ^ 2)⁻¹) atTop
      (𝓝 (1 + -C * 0)) := tendsto_const_nhds.add h1
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_432178.main := by
  intro lh lf lc hlh hlf hlc f h C K hK e1 e2 tK tK' tK'' tC tC' tC''
  have hf1 := mo432178_f_one f C tC
  -- first equation times r^3
  have A : -(2 * K) - (-K) + lc * K * (-C) * (1 + 1) + 4 * lh * K ^ 3 = 0 := by
    refine mo432178_zero_of_tendsto
      (fun r => -(r ^ 3 * deriv (deriv h) r) - r ^ 2 * deriv h r
        + lc * (r * h r) * (r ^ 2 * (f r - 1)) * (f r + 1) + 4 * lh * (r * h r) ^ 3) _ ?_ ?_
    · exact (((tK''.neg).sub tK').add
        (((tendsto_const_nhds.mul tK).mul tC).mul (hf1.add_const 1))).add
        (tendsto_const_nhds.mul (tK.pow 3))
    · filter_upwards [e1, eventually_gt_atTop (0 : ℝ)] with r hr hpos
      have : r ^ 3 * (-deriv (deriv h) r - deriv h r / r + lc * h r * (f r ^ 2 - 1)
          + 4 * lh * h r ^ 3) = 0 := by rw [hr, mul_zero]
      rw [← this]
      field_simp
      ring
  -- second equation times r^2
  have B : -(0 : ℝ) - 0 + 1 + lf * 1 * (1 + 1) * (-C) + 2 * lc * 1 * K ^ 2 = 0 := by
    have t1 : Tendsto (fun r : ℝ => r ^ 4 * deriv (deriv f) r * (r ^ 2)⁻¹) atTop
        (𝓝 (-6 * C * 0)) := tC''.mul mo432178_inv_sq
    have t2 : Tendsto (fun r : ℝ => r ^ 3 * deriv f r * (r ^ 2)⁻¹) atTop
        (𝓝 (2 * C * 0)) := tC'.mul mo432178_inv_sq
    rw [mul_zero] at t1 t2
    refine mo432178_zero_of_tendsto
      (fun r => -(r ^ 4 * deriv (deriv f) r * (r ^ 2)⁻¹) - r ^ 3 * deriv f r * (r ^ 2)⁻¹
        + f r + lf * f r * (f r + 1) * (r ^ 2 * (f r - 1))
        + 2 * lc * f r * (r * h r) ^ 2) _ ?_ ?_
    · have t3 : Tendsto (fun r : ℝ => lf * f r * (f r + 1) * (r ^ 2 * (f r - 1))) atTop
          (𝓝 (lf * 1 * (1 + 1) * (-C))) :=
        (((tendsto_const_nhds.mul hf1).mul (hf1.add_const 1))).mul tC
      have t4 : Tendsto (fun r : ℝ => 2 * lc * f r * (r * h r) ^ 2) atTop
          (𝓝 (2 * lc * 1 * K ^ 2)) :=
        ((tendsto_const_nhds.mul hf1)).mul (tK.pow 2)
      exact (((t1.neg.sub t2).add hf1).add t3).add t4
    · filter_upwards [e2, eventually_gt_atTop (0 : ℝ)] with r hr hpos
      have : r ^ 2 * (-deriv (deriv f) r - deriv f r / r + f r / r ^ 2
          + f r * (-lf + 2 * lc * h r ^ 2) + lf * f r ^ 3) = 0 := by rw [hr, mul_zero]
      rw [← this]
      field_simp
      ring
  have hK2 : 0 < K ^ 2 := by positivity
  -- A : 4 lh K^2 = 1 + 2 lc C ;  B : 2 lf C = 1 + 2 lc K^2
  have A' : 4 * lh * K ^ 2 = 1 + 2 * lc * C := by
    have : K * (4 * lh * K ^ 2 - (1 + 2 * lc * C)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hK
    · linarith
  have B' : 2 * lf * C = 1 + 2 * lc * K ^ 2 := by linarith
  have eK : (2 * lh * lf - lc ^ 2) * (2 * K ^ 2) = lf + lc := by
    linear_combination lf * A' + lc * B'
  have eC : (2 * lh * lf - lc ^ 2) * (2 * C) = 2 * lh + lc := by
    linear_combination lc * A' + 2 * lh * B'
  have hC : 0 < C := by nlinarith
  have hD : 0 < 2 * lh * lf - lc ^ 2 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    linarith
  · rw [eq_div_iff (by positivity)]
    linarith
