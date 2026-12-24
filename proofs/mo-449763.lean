import OMAStatements.S_mo_449763
import Mathlib

namespace OMA.P_mo_449763

open MeasureTheory Filter Set Topology
open OMA.S_mo_449763

/-- the periodic function: inverse square root singularity at the half integers -/
noncomputable def g (x : ℝ) : ℝ := (Real.sqrt |Int.fract x - 1 / 2|)⁻¹

/-- the dilation parameters -/
noncomputable def Lam (n : ℕ) : ℝ := 4 ^ (n + 1)

/-- width (in the dilated variable) of the n-th spike -/
noncomputable def d (n : ℕ) : ℝ := (1 / 64) ^ (n + 1)

/-- height of the n-th spike; its mass is (1/2)^n -/
noncomputable def h (n : ℕ) : ℝ := (1 / 2) ^ n * Lam n / d n

/-- support of the n-th spike: the t with 1/2 < Lam n * t < 1/2 + d n -/
noncomputable def P (n : ℕ) : Set ℝ := Ioo ((1 / 2) / Lam n) ((1 / 2 + d n) / Lam n)

/-- the integrable function: a sum of disjoint spikes accumulating at 0 -/
noncomputable def f (t : ℝ) : ℝ := ∑' n : ℕ, (P n).indicator (fun _ => h n) t

lemma g_periodic : Function.Periodic g 1 := by
  intro x
  simp [g]

lemma g_nonneg (x : ℝ) : 0 ≤ g x := by unfold g; positivity

lemma Lam_tendsto : Tendsto Lam atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp (tendsto_add_atTop_nat 1)

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

lemma d_le (n : ℕ) : d n ≤ 1 / 64 := by
  unfold d
  calc (1 / 64 : ℝ) ^ (n + 1) ≤ (1 / 64) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 64 := by norm_num

lemma Lam_pos (n : ℕ) : 0 < Lam n := by unfold Lam; positivity

lemma h_pos (n : ℕ) : 0 < h n := div_pos (mul_pos (by positivity) (Lam_pos n)) (d_pos n)

lemma Lam_lt {n m : ℕ} (hnm : n < m) : 4 * Lam n ≤ Lam m := by
  unfold Lam
  calc 4 * (4 : ℝ) ^ (n + 1) = 4 ^ (n + 2) := by ring
    _ ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma mem_P {n : ℕ} {t : ℝ} : t ∈ P n ↔ 1 / 2 < Lam n * t ∧ Lam n * t < 1 / 2 + d n := by
  unfold P
  rw [mem_Ioo, div_lt_iff₀ (Lam_pos n), lt_div_iff₀ (Lam_pos n), mul_comm t]

lemma P_meas (n : ℕ) : MeasurableSet (P n) := measurableSet_Ioo

lemma P_pos {n : ℕ} {t : ℝ} (ht : t ∈ P n) : 0 < t := by
  have h1 := (mem_P.1 ht).1
  by_contra hc
  have : Lam n * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Lam_pos n).le (not_lt.1 hc)
  linarith

lemma P_disj_aux {n m : ℕ} {t : ℝ} (hn : t ∈ P n) (hm : t ∈ P m) : ¬ n < m := by
  intro hlt
  have h1 := (mem_P.1 hn).1
  have h2 := (mem_P.1 hm).2
  have h3 := mul_le_mul_of_nonneg_right (Lam_lt hlt) (P_pos hn).le
  have h4 := d_le m
  nlinarith

lemma P_disj {n m : ℕ} {t : ℝ} (hn : t ∈ P n) (hm : t ∈ P m) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact P_disj_aux hn hm hlt
  · exact P_disj_aux hm hn hlt

lemma f_eq {n : ℕ} {t : ℝ} (ht : t ∈ P n) : f t = h n := by
  unfold f
  rw [tsum_eq_single n]
  · simp [ht]
  · intro m hm
    have : t ∉ P m := fun h' => hm (P_disj h' ht)
    simp [this]

lemma f_zero {t : ℝ} (ht : ∀ n, t ∉ P n) : f t = 0 := by
  unfold f
  simp [ht]

lemma f_nonneg (t : ℝ) : 0 ≤ f t := by
  by_cases ht : ∃ n, t ∈ P n
  · obtain ⟨n, hn⟩ := ht
    rw [f_eq hn]
    exact (h_pos n).le
  · push Not at ht
    rw [f_zero ht]

lemma prod_nonneg (lam t : ℝ) : 0 ≤ f t * g (lam * t) := mul_nonneg (f_nonneg t) (g_nonneg _)

lemma g_measurable : Measurable g := by
  unfold g
  fun_prop

lemma g_meas : NullMeasurable g volume := g_measurable.nullMeasurable

lemma f_measurable : Measurable f := by
  have hs : ∀ t, Summable (fun n : ℕ => (P n).indicator (fun _ => h n) t) := by
    intro t
    by_cases ht : ∃ n, t ∈ P n
    · obtain ⟨n, hn⟩ := ht
      refine summable_of_ne_finset_zero (s := {n}) ?_
      intro m hm
      have : t ∉ P m := fun h' => hm (by simp [P_disj h' hn])
      simp [this]
    · push Not at ht
      refine summable_of_ne_finset_zero (s := ∅) ?_
      intro m _
      simp [ht m]
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) t => ∑ n ∈ Finset.range N, (P n).indicator (fun _ => h n) t) ?_ ?_
  · intro N
    exact Finset.measurable_sum _ (fun n _ => (measurable_const.indicator (P_meas n)))
  · rw [tendsto_pi_nhds]
    intro t
    exact (hs t).hasSum.tendsto_sum_nat

lemma f_meas : NullMeasurable f volume := f_measurable.nullMeasurable

lemma vol_P (n : ℕ) : volume.real (P n) = d n / Lam n := by
  have e : (1 / 2 + d n) / Lam n - (1 / 2) / Lam n = d n / Lam n := by ring
  unfold P
  rw [Measure.real, Real.volume_Ioo, e, ENNReal.toReal_ofReal (div_pos (d_pos n) (Lam_pos n)).le]

lemma const_intOn (n : ℕ) (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (P n) :=
  (continuous_const.integrableOn_Icc (a := (1 / 2) / Lam n) (b := (1 / 2 + d n) / Lam n)).mono_set
    Ioo_subset_Icc_self

lemma f_intOn (n : ℕ) : IntegrableOn f (P n) :=
  (const_intOn n (h n)).congr_fun (fun _ ht => (f_eq ht).symm) (P_meas n)

lemma mass (n : ℕ) : d n / Lam n * h n = (1 / 2 : ℝ) ^ n := by
  have h1 := (d_pos n).ne'
  have h2 := (Lam_pos n).ne'
  unfold h
  field_simp

lemma f_norm_int (n : ℕ) : ∫ t in P n, ‖f t‖ = (1 / 2 : ℝ) ^ n := by
  have e : ∫ t in P n, ‖f t‖ = ∫ t in P n, h n :=
    setIntegral_congr_fun (P_meas n)
      (fun _ ht => by simp only [f_eq ht, Real.norm_of_nonneg (h_pos n).le])
  rw [e, setIntegral_const, vol_P, smul_eq_mul, mass]

lemma f_support : Function.support f ⊆ ⋃ n, P n := by
  intro t ht
  by_contra hc
  exact ht (f_zero (by simpa using hc))

lemma f_int : Integrable f volume := by
  have hU : IntegrableOn f (⋃ n, P n) := by
    refine integrableOn_iUnion_of_summable_integral_norm f_intOn ?_
    have : (fun n => ∫ t in P n, ‖f t‖) = fun n : ℕ => (1 / 2 : ℝ) ^ n := funext f_norm_int
    rw [this]
    exact summable_geometric_two
  exact (integrableOn_iff_integrable_of_support_subset f_support).1 hU

lemma sqrt_inv_eq (y : ℝ) : (Real.sqrt |y|)⁻¹ = |y| ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]

lemma g_int : IntegrableOn g (Icc 0 1) volume := by
  have hr : IntegrableOn (fun x : ℝ => (x - 1 / 2) ^ (-(1 / 2) : ℝ)) (Ioc (1 / 2) 1) := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (r := -(1 / 2)) (by norm_num)).comp_sub_right (1 / 2)
    have e : IntervalIntegrable (fun x : ℝ => (x - 1 / 2) ^ (-(1 / 2) : ℝ)) volume (1 / 2) 1 := by
      convert h0 using 1 <;> norm_num
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 e
  have hl : IntegrableOn (fun x : ℝ => (1 / 2 - x) ^ (-(1 / 2) : ℝ)) (Ioc 0 (1 / 2)) := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 1 / 2) (b := 0)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left (1 / 2)
    have e : IntervalIntegrable (fun x : ℝ => (1 / 2 - x) ^ (-(1 / 2) : ℝ)) volume 0 (1 / 2) := by
      convert h0 using 1 <;> norm_num
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 e
  have hr' : IntegrableOn g (Ioo (1 / 2) 1) := by
    refine (hr.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
    intro x hx
    have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith [hx.1], hx.2⟩
    show (x - 1 / 2) ^ (-(1 / 2) : ℝ) = g x
    unfold g
    rw [hfr, sqrt_inv_eq, abs_of_pos (by linarith [hx.1])]
  have hl' : IntegrableOn g (Ioc 0 (1 / 2)) := by
    refine hl.congr_fun ?_ measurableSet_Ioc
    intro x hx
    have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨hx.1.le, by linarith [hx.2]⟩
    show (1 / 2 - x) ^ (-(1 / 2) : ℝ) = g x
    unfold g
    rw [hfr, sqrt_inv_eq, abs_of_nonpos (by linarith [hx.2])]
    congr 1
    ring
  have hU : IntegrableOn g (Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1) := hl'.union hr'
  rw [Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)] at hU
  exact (integrableOn_Icc_iff_integrableOn_Ioo enorm_ne_top enorm_ne_top).2 hU

lemma g_unbdd : ¬ MemLp g ⊤ (volume.restrict (Icc 0 1)) := by
  intro hM
  have hlt : eLpNormEssSup g (volume.restrict (Icc (0 : ℝ) 1)) < ⊤ := by
    have h0 := hM.2
    rwa [eLpNorm_exponent_top] at h0
  set C : ℝ := (eLpNormEssSup g (volume.restrict (Icc (0 : ℝ) 1))).toReal with hC
  have hae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), g x ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (Icc (0 : ℝ) 1))] with x hx
    rw [Real.enorm_eq_ofReal (g_nonneg x)] at hx
    rw [hC]
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 hx
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  set δ : ℝ := min (1 / 4) (1 / (C + 1) ^ 2) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (C + 1) ^ 2 := min_le_right _ _
  have hbig : ∀ x ∈ Ioo (1 / 2 : ℝ) (1 / 2 + δ), C < g x := by
    intro x hx
    have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpos : 0 < x - 1 / 2 := by linarith [hx.1]
    have hs : Real.sqrt (x - 1 / 2) < 1 / (C + 1) := by
      rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]
      linarith [hx.2]
    have h2 : (1 / (C + 1))⁻¹ < (Real.sqrt (x - 1 / 2))⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.2 hpos) hs
    rw [one_div, inv_inv] at h2
    unfold g
    rw [hfr, abs_of_pos hpos]
    linarith
  have hsub : Ioo (1 / 2 : ℝ) (1 / 2 + δ) ⊆ Icc 0 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmeas : volume.restrict (Icc (0 : ℝ) 1) (Ioo (1 / 2 : ℝ) (1 / 2 + δ)) = 0 :=
    measure_mono_null (fun x hx => not_le.2 (hbig x hx)) (ae_iff.1 hae)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hmeas
  linarith

lemma one_le_Lam (n : ℕ) : 1 ≤ Lam n := by
  unfold Lam
  exact one_le_pow₀ (by norm_num)

lemma P_sub (n : ℕ) : P n ⊆ Ioc 0 1 := by
  intro t ht
  obtain ⟨h1, h2⟩ := mem_P.1 ht
  have h3 := d_le n
  have h4 := P_pos ht
  have h5 : t ≤ Lam n * t := le_mul_of_one_le_left h4.le (one_le_Lam n)
  exact ⟨h4, by linarith⟩

lemma gdil_intOn (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    IntegrableOn (fun t => g (lam * t)) (P n) := by
  have h0 : IntervalIntegrable g volume 0 (0 + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    simpa using g_int
  have h1 : IntervalIntegrable g volume 0 lam := g_periodic.intervalIntegrable one_ne_zero h0 0 lam
  have h2 := h1.comp_mul_left (c := lam) enorm_ne_top enorm_ne_top
  have h3 : IntervalIntegrable (fun t => g (lam * t)) volume 0 1 := by
    convert h2 using 1 <;> simp [hlam.ne']
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h3).mono_set (P_sub n)

lemma prod_intOn (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    IntegrableOn (fun t => f t * g (lam * t)) (P n) := by
  have hc : IntegrableOn (fun t => h n * g (lam * t)) (P n) :=
    (gdil_intOn lam hlam n).const_mul (h n)
  refine hc.congr_fun ?_ (P_meas n)
  intro t ht
  show h n * g (lam * t) = f t * g (lam * t)
  rw [f_eq ht]

lemma g_le_two {lam t : ℝ} {n : ℕ} (hlam : 0 < lam) (hn : 4 * lam ≤ Lam n) (ht : t ∈ P n) :
    g (lam * t) ≤ 2 := by
  obtain ⟨h1, h2⟩ := mem_P.1 ht
  have h3 := d_le n
  have h4 := P_pos ht
  have h5 : 4 * lam * t ≤ Lam n * t := mul_le_mul_of_nonneg_right hn h4.le
  have h6 : 0 < lam * t := mul_pos hlam h4
  have h7 : lam * t < 3 / 16 := by nlinarith
  have hfr : Int.fract (lam * t) = lam * t := Int.fract_eq_self.2 ⟨h6.le, by linarith⟩
  have h8 : (1 / 2 : ℝ) ≤ Real.sqrt (-(lam * t - 1 / 2)) := by
    rw [Real.le_sqrt' (by norm_num)]
    nlinarith
  have h9 : (Real.sqrt (-(lam * t - 1 / 2)))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h8
  have h10 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [h10] at h9
  unfold g
  rw [hfr, abs_of_neg (by linarith)]
  exact h9

lemma prod_int (lam : ℝ) (hlam : 0 < lam) : Integrable (fun t => f t * g (lam * t)) volume := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Lam_tendsto.eventually_ge_atTop (4 * lam))
  have hbd : ∀ n, N ≤ n → ∫ t in P n, ‖f t * g (lam * t)‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n hn
    have h1 : ∫ t in P n, ‖f t * g (lam * t)‖ ≤ ∫ t in P n, h n * 2 := by
      refine setIntegral_mono_on (prod_intOn lam hlam n).norm (const_intOn n _) (P_meas n) ?_
      intro t ht
      rw [Real.norm_of_nonneg (prod_nonneg lam t), f_eq ht]
      exact mul_le_mul_of_nonneg_left (g_le_two hlam (hN n hn) ht) (h_pos n).le
    rw [setIntegral_const, vol_P, smul_eq_mul, ← mul_assoc, mass] at h1
    linarith
  have hsum : Summable (fun n => ∫ t in P n, ‖f t * g (lam * t)‖) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
      (fun n => hbd (n + N) (by omega)) ?_
    exact (summable_geometric_two.comp_injective (add_left_injective N)).mul_left 2
  have hU : IntegrableOn (fun t => f t * g (lam * t)) (⋃ n, P n) :=
    integrableOn_iUnion_of_summable_integral_norm (prod_intOn lam hlam) hsum
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hU
  intro t ht
  apply f_support
  intro h0
  exact ht (by simp [h0])

lemma g_ge {n : ℕ} {t : ℝ} (ht : t ∈ P n) : (8 : ℝ) ^ (n + 1) ≤ g (Lam n * t) := by
  obtain ⟨h1, h2⟩ := mem_P.1 ht
  have hd := d_le n
  have hfr : Int.fract (Lam n * t) = Lam n * t :=
    Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have hx : 0 < Lam n * t - 1 / 2 := by linarith
  have hd2 : d n = ((1 / 8 : ℝ) ^ (n + 1)) ^ 2 := by
    unfold d
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hs : Real.sqrt (Lam n * t - 1 / 2) ≤ (1 / 8 : ℝ) ^ (n + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [← hd2]
    linarith
  have h8 : (8 : ℝ) ^ (n + 1) = ((1 / 8 : ℝ) ^ (n + 1))⁻¹ := by
    rw [← inv_pow]
    norm_num
  unfold g
  rw [hfr, abs_of_pos hx, h8]
  exact inv_anti₀ (Real.sqrt_pos.2 hx) hs

/-- on the n-th spike, g (Lam n * t) is at least 8^(n+1), so the n-th spike alone contributes
(1/2)^n * 8^(n+1) to the integral at Lam n; everything else is nonnegative -/
lemma lower (n : ℕ) : (4 : ℝ) ^ n ≤ halfLineDilationIntegral f g (Lam n) := by
  unfold halfLineDilationIntegral
  have hsub : P n ⊆ Ioi 0 := fun t ht => P_pos ht
  have h1 : ∫ t in P n, f t * g (Lam n * t) ≤ ∫ t in Ioi (0 : ℝ), f t * g (Lam n * t) :=
    setIntegral_mono_set (prod_int (Lam n) (Lam_pos n)).integrableOn
      (ae_of_all _ (fun t => prod_nonneg _ t)) (LE.le.eventuallyLE hsub)
  have h2 : ∫ t in P n, h n * (8 : ℝ) ^ (n + 1) ≤ ∫ t in P n, f t * g (Lam n * t) := by
    refine setIntegral_mono_on (const_intOn n _) (prod_int (Lam n) (Lam_pos n)).integrableOn
      (P_meas n) ?_
    intro t ht
    rw [f_eq ht]
    exact mul_le_mul_of_nonneg_left (g_ge ht) (h_pos n).le
  rw [setIntegral_const, vol_P, smul_eq_mul, ← mul_assoc, mass] at h2
  have e2 : (1 / 2 : ℝ) ^ n * 8 ^ (n + 1) = 8 * 4 ^ n := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
    ring
  have h5 : (0 : ℝ) < 4 ^ n := by positivity
  linarith

lemma no_limit : ¬ ∃ L : ℝ, Tendsto (halfLineDilationIntegral f g) atTop (𝓝 L) := by
  rintro ⟨l, hl⟩
  have h1 : Tendsto (fun n : ℕ => halfLineDilationIntegral f g (Lam n)) atTop (𝓝 l) :=
    hl.comp Lam_tendsto
  have h2 : Tendsto (fun n : ℕ => (4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds h1 (tendsto_atTop_mono lower h2)

end OMA.P_mo_449763

theorem OMA.solution : type_of% @OMA.S_mo_449763.main :=
  ⟨OMA.P_mo_449763.g, OMA.P_mo_449763.f, OMA.P_mo_449763.g_meas, OMA.P_mo_449763.f_meas,
    OMA.P_mo_449763.g_periodic, OMA.P_mo_449763.g_int, OMA.P_mo_449763.g_unbdd,
    OMA.P_mo_449763.f_int, OMA.P_mo_449763.prod_int, Or.inl OMA.P_mo_449763.no_limit⟩
