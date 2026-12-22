import OMAStatements.S_mo_404424

open OMA.S_mo_404424
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_404424.main := by
  intro s hs
  have he (l : ℕ) : 0 < Real.rpow (eigenvalue l) s := by
    apply Real.rpow_pos_of_pos
    unfold eigenvalue
    positivity
  let a : ℕ → ℝ := fun l => Real.sqrt ((1 / 2 : ℝ)^l / Real.rpow (eigenvalue l) s)
  have ha (l : ℕ) : 0 < a l := by
    dsimp [a]
    exact Real.sqrt_pos.mpr (div_pos (pow_pos (by norm_num) _) (he l))
  refine ⟨a, fun l r => (a l)⁻¹ / r^2, ?_, ?_, ?_⟩
  · have hterm (l : ℕ) : Real.rpow (eigenvalue l) s * (a l)^2 = (1 / 2 : ℝ)^l := by
      dsimp only [a]
      have hx : 0 ≤ (1 / 2 : ℝ)^l / Real.rpow (eigenvalue l) s :=
        div_nonneg (by positivity) (he l).le
      rw [Real.sq_sqrt hx]
      rw [mul_comm, div_mul_cancel₀ _ (he l).ne']
    simp_rw [hterm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro l
    refine ⟨?_, (a l)⁻¹, inv_pos.mpr (ha l), ?_⟩
    · apply AnalyticOnNhd.div analyticOnNhd_const (analyticOnNhd_id.pow 2)
      intro r hr
      have hr' : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
      exact pow_ne_zero 2 hr'.ne'
    · intro r hr
      have hr' : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
      have hal := ha l
      rw [abs_of_nonneg (div_nonneg (inv_nonneg.mpr hal.le) (sq_nonneg r))]
  · intro r hr
    have hr' : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
    have hc (l : ℕ) : (a l)⁻¹ / r^2 * a l = (r^2)⁻¹ := by
      field_simp [(ha l).ne', hr'.ne']
    refine ⟨hc, ?_⟩
    simp_rw [hc]
    intro h
    have hz : ((r^2)⁻¹)^2 = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero
    exact (by positivity : 0 < ((r^2)⁻¹)^2).ne' hz
