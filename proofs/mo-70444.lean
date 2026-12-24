import OMAStatements.S_mo_70444

open Filter Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  intro lam α hlam hα hα_not_nat n c hc heq
  have hα_ne : α ≠ (n : ℝ) := fun h => hα_not_nat ⟨n, h⟩
  have hrhs_lim : Tendsto (fun s : ℝ => s ^ n * ∏ i : Fin n, c i / (c i + s)) atTop
      (𝓝 (∏ i : Fin n, c i)) := by
    have hprod_eq : (fun s : ℝ => s ^ n * ∏ i : Fin n, c i / (c i + s)) =ᶠ[atTop]
        (fun s : ℝ => ∏ i : Fin n, (c i / (c i / s + 1))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hs_pow : s ^ n = ∏ _i : Fin n, s := by simp
      rw [hs_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hci := hc i
      field_simp
    rw [tendsto_congr' hprod_eq]
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    have h1 : Tendsto (fun s : ℝ => c i / s + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have h2 : Tendsto (fun s : ℝ => c i / (c i / s + 1)) atTop (𝓝 (c i / (0 + 1))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa using h2
  have hlhs_base : Tendsto (fun s : ℝ => (lam / (lam / s + 1)) ^ α) atTop (𝓝 (lam ^ α)) := by
    have h1 : Tendsto (fun s : ℝ => lam / s + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have h2 : Tendsto (fun s : ℝ => lam / (lam / s + 1)) atTop (𝓝 (lam / (0 + 1))) :=
      tendsto_const_nhds.div h1 (by norm_num)
    have h3 : Tendsto (fun s : ℝ => lam / (lam / s + 1)) atTop (𝓝 lam) := by simpa using h2
    exact h3.rpow_const (Or.inl hlam.ne')
  have hlhs_eq : (fun s : ℝ => s ^ n * (lam / (lam + s)) ^ α) =ᶠ[atTop]
      (fun s : ℝ => (lam / (lam / s + 1)) ^ α * s ^ ((n : ℝ) - α)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hdiv : lam / (lam + s) = (lam / (lam / s + 1)) * s⁻¹ := by
      field_simp
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast s n,
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    rw [show s ^ (n : ℝ) * ((lam / (lam / s + 1)) ^ α * s ^ (-α)) =
        (lam / (lam / s + 1)) ^ α * (s ^ (n : ℝ) * s ^ (-α)) by ring]
    rw [← Real.rpow_add hs, sub_eq_add_neg]
  have hEq_ev : (fun s : ℝ => (lam / (lam / s + 1)) ^ α * s ^ ((n : ℝ) - α)) =ᶠ[atTop]
      (fun s : ℝ => s ^ n * ∏ i : Fin n, c i / (c i + s)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlhs_eq] with s hs h1
    rw [← h1, heq s hs]
  have hlim_lhs : Tendsto (fun s : ℝ => (lam / (lam / s + 1)) ^ α * s ^ ((n : ℝ) - α))
      atTop (𝓝 (∏ i : Fin n, c i)) := hrhs_lim.congr' hEq_ev.symm
  rcases lt_or_gt_of_ne hα_ne with hlt | hgt
  · have hpow_top : Tendsto (fun s : ℝ => s ^ ((n : ℝ) - α)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hmul_top : Tendsto (fun s : ℝ => (lam / (lam / s + 1)) ^ α * s ^ ((n : ℝ) - α))
        atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (Real.rpow_pos_of_pos hlam α) hlhs_base hpow_top
    exact not_tendsto_nhds_of_tendsto_atTop hmul_top _ hlim_lhs
  · have hpow_zero : Tendsto (fun s : ℝ => s ^ ((n : ℝ) - α)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => s ^ (-(α - (n : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      simpa [neg_sub] using h0
    have hmul_zero : Tendsto (fun s : ℝ => (lam / (lam / s + 1)) ^ α * s ^ ((n : ℝ) - α))
        atTop (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => (lam / (lam / s + 1)) ^ α * s ^ ((n : ℝ) - α))
          atTop (𝓝 (lam ^ α * 0)) := Filter.Tendsto.mul hlhs_base hpow_zero
      rwa [mul_zero] at h
    have hzero : ∏ i : Fin n, c i = 0 := tendsto_nhds_unique hlim_lhs hmul_zero
    have hpos : 0 < ∏ i : Fin n, c i := Finset.prod_pos fun i _ => hc i
    linarith
