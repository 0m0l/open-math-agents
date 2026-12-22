import OMAStatements.S_mo_130352

open OMA.S_mo_130352
open MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_130352

noncomputable def U : Measure ℝ := volume.restrict (Ioo 0 1)

noncomputable def f (w u : ℝ) : ℝ := max 0 (w + Real.log ((1-u)/u))

lemma f_nn (w u : ℝ) : 0 ≤ f w u := le_max_left _ _

lemma f_meas (w : ℝ) : Measurable (f w) := by
  unfold f
  fun_prop

lemma tail (w t : ℝ) (ht : 0 < t) :
    U {u | t < f w u} = ENNReal.ofReal (1 / (Real.exp (t-w) + 1)) := by
  have hE : 0 < Real.exp (t-w) := Real.exp_pos _
  have hc : 1 / (Real.exp (t-w) + 1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  rw [U, Measure.restrict_apply (measurableSet_lt measurable_const (f_meas w))]
  have hset : {u | t < f w u} ∩ Ioo 0 1 = Ioo 0 (1 / (Real.exp (t-w) + 1)) := by
    ext u
    constructor
    · rintro ⟨hu, hu0, hu1⟩
      have hlog : t-w < Real.log ((1-u)/u) := by
        change t < max 0 (w + Real.log ((1-u)/u)) at hu
        rw [lt_max_iff] at hu
        rcases hu with h | h
        · linarith
        · linarith
      have h := (Real.lt_log_iff_exp_lt (by positivity : 0 < (1-u)/u)).1 hlog
      have hh := (lt_div_iff₀ hu0).1 h
      exact ⟨hu0, (lt_div_iff₀ (by positivity)).2 (by linarith)⟩
    · rintro ⟨hu0, hu⟩
      have hu1 := hu.trans hc
      have hh := (lt_div_iff₀ (by positivity : 0 < Real.exp (t-w)+1)).1 hu
      have h : Real.exp (t-w) < (1-u)/u := (lt_div_iff₀ hu0).2 (by linarith)
      have hlog := (Real.lt_log_iff_exp_lt (by positivity : 0 < (1-u)/u)).2 h
      refine ⟨?_, hu0, hu1⟩
      change t < max 0 (w + Real.log ((1-u)/u))
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  rw [hset, Real.volume_Ioo, sub_zero]

noncomputable def g (p w t : ℝ) : ℝ := t ^ (p-1) / (Real.exp (t-w)+1)

lemma g_nn (p w t : ℝ) (ht : 0 < t) : 0 ≤ g p w t := by
  unfold g
  positivity

lemma g_int (p w : ℝ) (hp : 0 < p) : IntegrableOn (g p w) (Ioi 0) := by
  refine ((Real.GammaIntegral_convergent hp).const_mul (Real.exp w)).mono' ?_ ?_
  · unfold g
    exact ((measurable_id.pow measurable_const).div
      ((Real.measurable_exp.comp (measurable_id.sub_const w)).add_const 1)).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    have hpos : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (g_nn p w t hpos)]
    unfold g
    calc
      _ ≤ t ^ (p-1) / Real.exp (t-w) := div_le_div_of_nonneg_left (Real.rpow_nonneg hpos.le _) (Real.exp_pos _) (by linarith)
      _ = Real.exp w * (Real.exp (-t) * t ^ (p-1)) := by
        rw [Real.exp_sub, Real.exp_neg]
        field_simp

lemma cake (p w : ℝ) (hp : 0 < p) :
    (∫⁻ u, ENNReal.ofReal (f w u ^ p) ∂U) =
      ENNReal.ofReal p * ENNReal.ofReal (∫ t in Ioi 0, g p w t) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul U
    (Filter.Eventually.of_forall (f_nn w)) (f_meas w).aemeasurable hp]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (g_int p w hp)]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change U {u | t < f w u} * ENNReal.ofReal (t ^ (p-1)) = ENNReal.ofReal (g p w t)
    rw [tail w t ht, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold g
    ring
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    exact g_nn p w t ht

lemma f_mem (p w : ℝ) (hp : 0 < p) : MemLp (f w) (ENNReal.ofReal p) U := by
  refine ⟨(f_meas w).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le, ← ofReal_norm,
    Real.norm_eq_abs,
    abs_of_nonneg (f_nn w _)]
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (f_nn w _) hp.le]
  rw [cake p w hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma norm_repr (p w : ℝ) (hp : 0 < p) :
    lpNorm (f w) (ENNReal.ofReal p) U =
      ((∫ t in Ioi 0, g p w t) * p) ^ (1/p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    (f_meas w).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (f_nn w _), one_div]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => Real.rpow_nonneg (f_nn w u) p)
    ((f_meas w).pow measurable_const).aestronglyMeasurable, cake p w hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal]
  · ring
  · apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    exact g_nn p w t ht

lemma repr (p w : ℝ) (hp : 0 < p) :
    (negPolylogExp p w) ^ (1/p) =
      lpNorm (f w) (ENNReal.ofReal p) U / (p * Real.Gamma p) ^ (1/p) := by
  have hg : 0 ≤ ∫ t in Ioi 0, g p w t := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
    exact g_nn p w t ht
  rw [norm_repr p w hp, ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  change (∫ t in Ioi 0, g p w t) / Real.Gamma p = _
  field_simp [hp.ne', (Real.Gamma_pos_of_pos hp).ne']

end OMA.P_mo_130352

open OMA.P_mo_130352

theorem OMA.solution : type_of% @OMA.S_mo_130352.main := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.ofReal_le_ofReal hp
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, repr p _ hp0]
  have hmem : MemLp (a • f x + b • f y) (ENNReal.ofReal p) U :=
    ((f_mem p x hp0).const_smul a).add ((f_mem p y hp0).const_smul b)
  have hmono := lpNorm_mono_real (f := f (a*x+b*y)) hmem (by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (f_nn _ _)]
    change max 0 (a*x+b*y+Real.log ((1-u)/u)) ≤
      a * max 0 (x+Real.log ((1-u)/u)) + b * max 0 (y+Real.log ((1-u)/u))
    apply max_le
    · positivity
    · have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (x+Real.log ((1-u)/u))) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (y+Real.log ((1-u)/u))) hb
      nlinarith [congrArg (fun z : ℝ => z * Real.log ((1-u)/u)) hab])
  have htri := lpNorm_add_le ((f_mem p x hp0).const_smul a) (g := b • f y) hp1
  rw [lpNorm_const_smul, lpNorm_const_smul] at htri
  simp only [Real.nnnorm_of_nonneg ha, Real.nnnorm_of_nonneg hb] at htri
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hmono.trans htri) (by positivity)
