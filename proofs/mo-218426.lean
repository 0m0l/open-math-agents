import OMAStatements.S_mo_218426

open OMA.S_mo_218426 ProbabilityTheory Real Finset

theorem OMA.solution : type_of% @OMA.S_mo_218426.main := by
  refine fun m n x y => ⟨fun k f Θ hf hp θ hθ => ?_, fun v hv => ?_⟩
  · have L η (h : η ∈ Θ) : log (likelihood x y f η) = score x y f η := log_prod fun i _ => (hp η h i).ne'
    refine ⟨fun u => hf _, fun z => prod_nonneg fun i _ => (hf _).2.1 _, ?_, L θ hθ, forall₂_congr fun η h => ?_⟩
    · simp [likelihood, MeasureTheory.integral_fintype_prod_volume_eq_prod, (hf _).2.2]
    · rw [← L η h, ← L θ hθ]
      exact (log_le_log_iff (prod_pos fun i _ => hp η h i) (prod_pos fun i _ => hp θ hθ i)).symm
  · have h b : ll x y v b = n * log (√(2 * π * v))⁻¹ - rss x y b / (2 * v) := by
      simp only [ll, rss, density, gaussianPDFReal_def, log_mul (by positivity : (√(2 * π * v))⁻¹ ≠ 0) (exp_ne_zero _), log_exp, neg_div, ← sub_eq_add_neg, sum_sub_distrib, sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ⟨fun b u => integral_gaussianPDFReal_eq_one _ hv.ne', h, fun b => ?_⟩
    simp only [h, sub_le_sub_iff_left, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * v)]
