import OMAStatements.S_mo_218426
open OMA.S_mo_218426 ProbabilityTheory Finset

theorem OMA.solution : type_of% @OMA.S_mo_218426.main := by
  intro m n x y
  constructor
  · intro k f Θ hf hp θ hθ
    have pl (η) (hη : η ∈ Θ) : 0 < likelihood x y f η ∧ Real.log (likelihood x y f η) = score x y f η :=
      ⟨prod_pos (fun i _ => hp η hη i), Real.log_prod (fun i _ => (hp η hη i).ne')⟩
    refine ⟨fun u => hf (θ u), ?_, ?_, (pl θ hθ).2, ?_⟩
    · intro z
      exact prod_nonneg (fun i _ => (hf (θ (x i))).2.1 (z i))
    · unfold likelihood
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
      simp only [fun i => (hf (θ (x i))).2.2, prod_const_one]
    · refine forall₂_congr fun η hη => ?_
      rw [← (pl η hη).2, ← (pl θ hθ).2, Real.log_le_log_iff (pl η hη).1 (pl θ hθ).1]
  · intro v hv
    have hp : 0 < (v : ℝ) := hv
    constructor
    · exact fun b u => integral_gaussianPDFReal_eq_one _ hv.ne'
    have h (b : Vec m) : ll x y v b = (n : ℝ) * Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ - rss x y b / (2 * (v : ℝ)) := by
      unfold ll rss density
      simp only [gaussianPDFReal_def, Real.log_mul (show (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 by positivity) (Real.exp_ne_zero _), Real.log_exp, neg_div, ← sub_eq_add_neg, sum_sub_distrib, sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ⟨h, fun b => by simp only [h, sub_le_sub_iff_left, div_le_div_iff_of_pos_right (show 0 < 2 * (v : ℝ) by positivity)]⟩
