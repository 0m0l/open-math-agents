import OMAReductions.R_oeis_a285848_R2

open Filter

theorem OMA.solution : OMA.R_oeis_a285848_R2.H4 := by
  intro a inc width
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · rw [Metric.tendsto_nhds]
    intro ε ep
    obtain ⟨N,hN⟩ := eventually_atTop.1 (width (ε/2) (by positivity))
    have top := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_ge_atTop (2*N+2), top.eventually (eventually_gt_atTop ((2+ε)/ε))]
      with n big size
    have sn : 2+ε < (n:ℝ)*ε := (div_lt_iff₀ ep).mp size
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have upper := (hN n (by omega)).1 n (by omega) le_rfl
    have bigger := inc n (by omega)
    let m := a n/2+1
    have lower := (hN m (by unfold m; omega)).2 n (by unfold m; omega)
    have cap : 2*(m:ℝ) ≤ (a n:ℝ)+2 := by
      exact_mod_cast (show 2*m ≤ a n+2 by unfold m; omega)
    have coarse : (2:ℝ)*n < (a n:ℝ)*(1+ε/2) + (n:ℝ)*ε := by
      nlinarith [mul_le_mul_of_nonneg_left cap ep.le]
    simp only [Pi.div_apply,Real.dist_eq]
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
      by_cases ok : (2:ℝ)*n ≤ (a n:ℝ)
      · nlinarith
      · push Not at ok
        nlinarith [mul_lt_mul_of_pos_right ok ep]
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
      nlinarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    dsimp
    positivity
