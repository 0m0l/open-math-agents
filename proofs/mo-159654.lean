import OMAStatements.S_mo_159654

open OMA.S_mo_159654 MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.P_mo_159654

lemma pdf_meas (α β : ℝ) : Measurable (betaPDF α β) :=
  (measurable_betaPDFReal α β).ennreal_ofReal

lemma pdf_real (α β x : ℝ) (ha : 0 < α) (hb : 0 < β) :
    (betaPDF α β x).toReal = betaPDFReal α β x := by
  apply ENNReal.toReal_ofReal
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

lemma density_integral (α β : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂betaMeasure α β) =
      ∫ x, (betaPDF α β x).toReal * g x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (pdf_meas α β)]
  · rfl
  · exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top

lemma moment (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (k : ℕ) :
    (∫ x, (1 - x)^k ∂betaMeasure α β) = beta α (β + k) / beta α β := by
  have hc : 0 < β + (k : ℝ) := by positivity
  letI := isProbabilityMeasureBeta ha hc
  have hnorm : (∫ x : ℝ, betaPDFReal α (β + k) x) = 1 := by
    have h := density_integral α (β+k) (fun _ => 1)
    simp only [pdf_real α (β+k) _ ha hc, mul_one, integral_const, probReal_univ, one_smul] at h
    exact h.symm
  rw [density_integral]
  calc
    _ = ∫ x : ℝ, (beta α (β+k) / beta α β) * betaPDFReal α (β+k) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [pdf_real α β x ha hb]
      by_cases hx : 0 < x ∧ x < 1
      · simp only [betaPDFReal, if_pos hx]
        rw [show β + (k : ℝ) - 1 = (β - 1) + (k : ℝ) by ring,
          Real.rpow_add_natCast (by linarith [hx.2] : 1-x ≠ 0)]
        field_simp [ne_of_gt (beta_pos ha hb), ne_of_gt (beta_pos ha hc)]
        <;> ring
      · simp [betaPDFReal, hx]
    _ = _ := by rw [integral_const_mul, hnorm, mul_one]

end OMA.P_mo_159654

open OMA.P_mo_159654

theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a ha hb hp
  let μ := betaMeasure α β
  letI : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha hb
  let q : ℝ := 1 / (a+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := by dsimp [q]; apply (div_lt_one (by positivity)).2; linarith
  have hs : ∀ᵐ x ∂μ, 0 < x ∧ x < 1 := by
    change ∀ᵐ x ∂volume.withDensity (betaPDF α β), _
    rw [ae_withDensity_iff (pdf_meas α β)]
    filter_upwards [] with x hx
    by_contra hn
    exact hx (by simp [betaPDF, betaPDFReal, hn])
  let F (n : ℕ) (x : ℝ) := ((1-x)*q)^(n+1) / ((n : ℝ)+1)
  have hbnd (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ q^n := by
    filter_upwards [hs] with x hx
    have h0 : 0 ≤ (1-x)*q := mul_nonneg (by linarith [hx.2]) hq.le
    have h1 : (1-x)*q ≤ q := by nlinarith [hq, hx.1]
    have h2 : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_of_nonneg (by dsimp [F]; exact div_nonneg (pow_nonneg h0 _) (by positivity) : 0 ≤ F n x)]
    dsimp [F]
    calc
      _ ≤ ((1-x)*q)^(n+1) := div_le_self (pow_nonneg h0 _) h2
      _ ≤ q^(n+1) := pow_le_pow_left₀ h0 h1 _
      _ ≤ q^n := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hq'.le
  have hgeom : Summable (fun n : ℕ => q^n) := summable_geometric_of_lt_one hq.le hq'
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by dsimp [F]; fun_prop
  have hL : ∀ᵐ x ∂μ, HasSum (fun n => F n x) (Real.log (a+1) - Real.log (x+a)) := by
    filter_upwards [hs] with x hx
    have hxq : 0 ≤ (1-x)*q := mul_nonneg (by linarith [hx.2]) hq.le
    have hxq' : (1-x)*q < 1 := by nlinarith [hq, hq', hx.1]
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hxq])
    have hid : 1 - (1-x)*q = (x+a)/(a+1) := by
      dsimp [q]
      field_simp
      <;> ring
    rw [hid, Real.log_div (by linarith [hx.1]) (by positivity), neg_sub] at h
    exact h
  have hi : Integrable (fun x : ℝ => Real.log (a+1) - Real.log (x+a)) μ := by
    apply (integrable_const (μ := μ) (∑' n : ℕ, q^n)).mono'
    · exact (measurable_const.sub (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
    · have hB := ae_all_iff.2 hbnd
      filter_upwards [hB, hL] with x hx h
      rw [← h.tsum_eq]
      exact (norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hx)).trans
        (Summable.tsum_le_tsum hx (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hx) hgeom)
  have hsum := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (fun n _ => q^n) hm hbnd (Filter.Eventually.of_forall fun _ => hgeom)
    (integrable_const _) hL
  have hInt (n : ℕ) : (∫ x, F n x ∂μ) =
      beta α (β + (n : ℝ)+1) / beta α β / ((n : ℝ)+1) * q^(n+1) := by
    change (∫ x, ((1-x)*q)^(n+1) / ((n : ℝ)+1) ∂μ) = _
    simp_rw [mul_pow, div_eq_mul_inv, mul_assoc]
    rw [integral_mul_const, moment α β ha hb]
    push_cast
    ring_nf
  have hEq : (∫ x, Real.log (x+a) ∂μ) =
      Real.log (a+1) - ∫ x, (Real.log (a+1) - Real.log (x+a)) ∂μ := by
    calc
      _ = ∫ x, Real.log (a+1) - (Real.log (a+1) - Real.log (x+a)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by rw [integral_sub (integrable_const _) hi]; simp
  change (∫ x, Real.log (x+a) ∂μ) = _
  rw [hEq, ← hsum.tsum_eq]
  congr 1
  exact tsum_congr hInt
