import OMAReductions.R_oeis_a308033_R1

private lemma harmonicCyclic_eq_harmonic (n : ℕ) :
    OMA.S_oeis_a308033.harmonicCyclic n = harmonic n := by
  unfold OMA.S_oeis_a308033.harmonicCyclic harmonic
  apply Finset.sum_congr rfl
  intro k _
  simp [one_div]

theorem OMA.solution : OMA.R_oeis_a308033_R1.H2 := by
  intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : k ≠ 0 := by omega
  have hH_eq : (OMA.S_oeis_a308033.harmonicCyclic k : ℝ) = (harmonic k : ℝ) := by
    rw [harmonicCyclic_eq_harmonic]
  have hγ_lt : Real.eulerMascheroniConstant < (harmonic k : ℝ) - Real.log k := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
    simpa [Real.eulerMascheroniSeq', hk_ne] using h
  have hγ_pos : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hlog_add_lt : Real.eulerMascheroniConstant + Real.log k < (harmonic k : ℝ) := by
    linarith
  have hlog_gt_one : 1 < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hk_pos]
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog_gt_one
  have hexp_le : Real.exp Real.eulerMascheroniConstant * (k : ℝ) ≤ Real.exp (harmonic k : ℝ) := by
    have hmul : Real.exp Real.eulerMascheroniConstant * (k : ℝ) =
        Real.exp (Real.eulerMascheroniConstant + Real.log k) := by
      rw [Real.exp_add, Real.exp_log hk_pos]
    rw [hmul]
    exact Real.exp_le_exp.mpr hlog_add_lt.le
  have hlog_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (harmonic k : ℝ) :=
    Real.log_le_log hlog_pos (by linarith)
  rw [hH_eq]
  exact mul_le_mul hexp_le hlog_le hloglog_pos.le (Real.exp_pos _).le
