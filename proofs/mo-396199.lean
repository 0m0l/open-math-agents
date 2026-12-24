import OMAStatements.S_mo_396199

open OMA.S_mo_396199
open MeasureTheory Set Complex Filter Topology
open scoped ENNReal

namespace OMA.P_mo_396199

lemma weights (t : ℝ) (ht : 1 ≤ t) :
    (1+t) ^ (3/4 : ℝ) / t^2 ≤ 4 / (1+t^(5/4:ℝ)) ∧
    1 / (1+t^(5/4:ℝ)) ≤ 1 / (1+t^(3/4:ℝ)) := by
  have ht0 : 0 < t := by linarith
  have h1 := Real.one_le_rpow ht (by norm_num : 0 ≤ (5/4:ℝ))
  have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ 1+t) (show 1+t ≤ 2*t by linarith) (by norm_num : 0 ≤ (3/4:ℝ))
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ht0.le] at h2
  have h3 := Real.rpow_le_self_of_one_le (by norm_num : 1 ≤ (2:ℝ)) (by norm_num : (3/4:ℝ) ≤ 1)
  have h4 : t^(3/4:ℝ)*t^(5/4:ℝ) = t^2 := by
    rw [← Real.rpow_add ht0]; norm_num
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      (1+t)^(3/4:ℝ)*(1+t^(5/4:ℝ)) ≤ (2*t^(3/4:ℝ))*(2*t^(5/4:ℝ)) := by
        gcongr
        · exact h2.trans (by gcongr)
        · linarith
      _ = 4*t^2 := by rw [← h4]; ring
  · exact one_div_le_one_div_of_le (by positivity)
      (by linarith [Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (3/4:ℝ) ≤ 5/4)])

lemma analysis_meas_bound {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (ν : Measure V) [SigmaFinite ν] (K : U × V → ℂ) (f : V → ℂ)
    (hK : Measurable K) (hk : ∀ z, ‖K z‖ = 1) (hf : Measurable f) :
    Measurable (analysis ν K f) ∧ ∀ u, ‖analysis ν K f u‖ ≤ ∫ v, ‖f v‖ ∂ν := by
  constructor
  · exact (show StronglyMeasurable (fun z : U × V => star (K z) * f z.2) from
      ((Complex.continuous_conj.measurable.comp hK).mul (hf.comp measurable_snd)).stronglyMeasurable).integral_prod_right'.measurable
  · intro u
    unfold analysis
    simpa only [norm_mul, norm_star, hk, one_mul] using
      (norm_integral_le_integral_norm (f := fun v => star (K (u,v)) * f v) (μ := ν))

lemma pairing {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν]
    (K : U × V → ℂ) (f : V → ℂ) (a : U → ℂ)
    (hK : Measurable K) (hk : ∀ z, ‖K z‖ = 1)
    (hf : Measurable f) (hfi : Integrable f ν) (ha : Measurable a) (hai : Integrable a μ) :
    (∫ v, star (synthesis μ K a v) * f v ∂ν) =
      ∫ u, star (a u) * analysis ν K f u ∂μ := by
  have hi : Integrable (fun z : U × V => star (a z.1) * (star (K z) * f z.2)) (μ.prod ν) :=
    (hai.norm.mul_prod hfi.norm).mono
      (((Complex.continuous_conj.measurable.comp ha).comp measurable_fst) |>.mul ((Complex.continuous_conj.measurable.comp hK).mul (hf.comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun z => by simp [norm_mul, hk])
  unfold synthesis analysis
  calc
    _ = ∫ v, ∫ u, star (a u) * (star (K (u,v)) * f v) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with v
      rw [Complex.star_def, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with u
      simp [Complex.star_def, mul_assoc, mul_comm, mul_left_comm]
    _ = ∫ u, ∫ v, star (a u) * (star (K (u,v)) * f v) ∂ν ∂μ := (integral_integral_swap hi).symm
    _ = _ := by simp_rw [integral_const_mul]

lemma bounded_indicator {U E : Type} [MeasurableSpace U] [NormedAddCommGroup E]
    (μ : Measure U) (s : Set U) (hs : MeasurableSet s) (hsf : μ s < ∞)
    (a : U → E) (ha : AEStronglyMeasurable a μ) (M : ℝ) (hb : ∀ u ∈ s, ‖a u‖ ≤ M) :
    Integrable (s.indicator a) μ :=
  (integrable_indicator_iff hs).2 (μ.integrableOn_of_bounded hsf.ne ha
    (by filter_upwards [ae_restrict_mem hs] with u hu using hb u hu))

lemma exhaust {U : Type} [MeasurableSpace U] (μ : Measure U) [SigmaFinite μ] (u : U) :
    ∀ᶠ n in atTop, u ∈ spanningSets μ n := by
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.1 (iUnion_spanningSets μ) u
  exact eventually_atTop.2 ⟨n, fun k hk => spanningSets_mono hk hn⟩

lemma dual {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν]
    (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ) (B : ℝ)
    (hK : Measurable K) (hk : ∀ z, ‖K z‖ = 1) (hw : Measurable w) (hw1 : ∀ u, 1 ≤ w u)
    (hf : Measurable f) (hfi : Integrable f ν) (hB : 0 ≤ B) (hb : synthesisBound μ ν K w f B) :
    (∫⁻ u, ENNReal.ofReal (‖analysis ν K f u‖^2 / w u) ∂μ) ≤ ENNReal.ofReal (B^2) := by
  let F := analysis ν K f
  let e := fun u => ‖F u‖^2 / w u
  obtain ⟨hF, hbound⟩ := analysis_meas_bound ν K f hK hk hf
  have he : Measurable e := hF.norm.pow_const 2 |>.div hw
  have hen : ∀ u, 0 ≤ e u := fun u => div_nonneg (sq_nonneg _) (by linarith [hw1 u])
  have hwp : ∀ u, 0 < w u := fun u => by linarith [hw1 u]
  have ht : ∀ s : Set U, MeasurableSet s → μ s < ∞ →
      (∫⁻ u, s.indicator (fun u => ENNReal.ofReal (e u)) u ∂μ) ≤ ENNReal.ofReal (B^2) := by
    intro s hs hsf
    let a := s.indicator (fun u => F u / (w u : ℂ))
    have ha : Measurable a := (hF.div (Complex.continuous_ofReal.measurable.comp hw)).indicator hs
    have ai : Integrable a μ := bounded_indicator μ s hs hsf _
      (hF.div (Complex.continuous_ofReal.measurable.comp hw)).aestronglyMeasurable _ (fun u _ => by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hwp u).le]
        exact (div_le_self (norm_nonneg _) (hw1 u)).trans (hbound u))
    have ei : Integrable (s.indicator e) μ := bounded_indicator μ s hs hsf _ he.aestronglyMeasurable ((∫ v, ‖f v‖ ∂ν)^2)
      (fun u _ => by
        rw [Real.norm_of_nonneg (hen u)]
        exact (div_le_self (sq_nonneg _) (hw1 u)).trans (by gcongr; exact hbound u))
    have heq : (fun u => w u * ‖a u‖^2) = s.indicator e := by
      funext u
      by_cases hu : u ∈ s
      · simp [a, e, hu, norm_div, Complex.norm_real, Real.norm_of_nonneg (hwp u).le]
        field_simp
      · simp [a, hu]
    have hp : (fun u => star (a u) * F u) = fun u => ((s.indicator e u : ℝ) : ℂ) := by
      funext u
      by_cases hu : u ∈ s
      · simp only [a, indicator_of_mem hu, e, map_div₀, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_div, Complex.ofReal_pow]
        rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · simp [a, hu]
    have h := hb a ha ai (heq.symm ▸ ei)
    rw [heq, pairing μ ν K f a hK hk hf hfi ha ai, hp, integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg (fun u => by
        by_cases hu : u ∈ s <;> simp [hu, hen]))] at h
    have hnon : 0 ≤ ∫ u, s.indicator e u ∂μ := integral_nonneg (fun u => by
      by_cases hu : u ∈ s <;> simp [hu, hen])
    have hsq := Real.sq_sqrt hnon
    have heB : (∫ u, s.indicator e u ∂μ) ≤ B^2 := by
      by_cases hz : Real.sqrt (∫ u, s.indicator e u ∂μ) = 0
      · nlinarith
      · have hp := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
        have : Real.sqrt (∫ u, s.indicator e u ∂μ) ≤ B := by nlinarith
        nlinarith
    calc
      (∫⁻ u, s.indicator (fun u => ENNReal.ofReal (e u)) u ∂μ) =
          ∫⁻ u, ENNReal.ofReal (s.indicator e u) ∂μ := by
        apply lintegral_congr
        intro u
        by_cases hu : u ∈ s <;> simp [hu]
      _ = ENNReal.ofReal (∫ u, s.indicator e u ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal ei (ae_of_all _ fun u => by
          by_cases hu : u ∈ s <;> simp [hu, hen])).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal heB
  have hmeas : ∀ n, Measurable ((spanningSets μ n).indicator (fun u => ENNReal.ofReal (e u))) :=
    fun n => he.ennreal_ofReal.indicator (measurableSet_spanningSets μ n)
  have hmono : Monotone (fun n => (spanningSets μ n).indicator (fun u => ENNReal.ofReal (e u))) := by
    intro i j hij u
    by_cases hi : u ∈ spanningSets μ i
    · simp [hi, spanningSets_mono hij hi]
    · simp [hi]
  have heq : (fun u => ENNReal.ofReal (e u)) =
      fun u => ⨆ n, (spanningSets μ n).indicator (fun u => ENNReal.ofReal (e u)) u := by
    funext u
    apply le_antisymm
    · obtain ⟨n, hn⟩ := (exhaust μ u).exists
      exact le_iSup_of_le n (by simp [hn])
    · exact iSup_le (fun n => by by_cases hn : u ∈ spanningSets μ n <;> simp [hn])
  change (∫⁻ u, ENNReal.ofReal (e u) ∂μ) ≤ _
  rw [heq, lintegral_iSup hmeas hmono]
  exact iSup_le fun n => ht _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n)

lemma from_estimate {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [IsFiniteMeasure ν]
    (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ) (C : ℝ)
    (hK : Measurable K) (hk : ∀ z, ‖K z‖ = 1) (hw : Measurable w) (hw1 : ∀ u, 1 ≤ w u)
    (hf : Measurable f) (hfp : MemLp f (ENNReal.ofReal (4/3:ℝ)) ν) (hC : 0 ≤ C)
    (hest : estimate26 μ ν K w C) :
    (∫⁻ u, ENNReal.ofReal (‖analysis ν K f u‖^2 / w u) ∂μ) ≤
      ENNReal.ofReal ((C * physicalNorm (4/3) ν f)^2) := by
  have hfN : 0 ≤ physicalNorm (4/3) ν f := by unfold physicalNorm; positivity
  apply dual μ ν K w f _ hK hk hw hw1 hf (hfp.integrable (by norm_num)) (mul_nonneg hC hfN)
  intro a ha hai he
  obtain ⟨hp, hn⟩ := hest a ha hai he
  have hp' : MemLp (synthesis μ K a) (ENNReal.ofReal (4:ℝ)) ν := by norm_num; exact hp
  have hc : (4:ℝ).HolderConjugate (4/3) := by norm_num [Real.holderConjugate_iff]
  calc
    ‖∫ v, star (synthesis μ K a v) * f v ∂ν‖ ≤ ∫ v, ‖synthesis μ K a v‖ * ‖f v‖ ∂ν := by
      simpa only [norm_mul, norm_star] using norm_integral_le_integral_norm (f := fun v => star (synthesis μ K a v) * f v)
    _ ≤ physicalNorm 4 ν (synthesis μ K a) * physicalNorm (4/3) ν f :=
      integral_mul_norm_le_Lp_mul_Lq hc hp' hfp
    _ ≤ _ := by
      unfold weightedEnergy at hn
      nlinarith [mul_le_mul_of_nonneg_right hn hfN]

end OMA.P_mo_396199

open OMA.P_mo_396199

theorem OMA.solution : type_of% @OMA.S_mo_396199.main := by
  refine ⟨weights, @dual, @from_estimate, ?_⟩
  intro U V _ _ μ _ ν _ K m f C hK hk hm hf hfp hC hest
  classical
  let w := modulationWeight m
  let F := analysis ν K f
  let D := C * physicalNorm (4/3) ν f
  have hw : Measurable w := by unfold w modulationWeight; fun_prop
  have hw1 : ∀ u, 1 ≤ w u := fun u => Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg (m u))) (by norm_num)
  have hd := from_estimate μ ν K w f C hK hk hw hw1 hf hfp hC hest
  obtain ⟨hF, hb⟩ := analysis_meas_bound ν K f hK hk hf
  let e : ℝ → U → ℝ := fun p u => ‖F u‖^2 / (1 + |m u|^p)
  have em : ∀ p, Measurable (e p) := by intro p; unfold e; fun_prop
  have en : ∀ p u, 0 ≤ e p u := by intro p u; unfold e; positivity
  have he3 : denominatorEnergy μ m (3/4) F ≤ 2 * ENNReal.ofReal (D^2) := by
    calc
      _ ≤ ∫⁻ u, 2 * ENNReal.ofReal (‖F u‖^2 / w u) ∂μ := by
        apply lintegral_mono
        intro u
        have hwp : 0 < w u := by linarith [hw1 u]
        have hwle : w u ≤ 2 * (1 + |m u|^(3/4:ℝ)) := by
          unfold w modulationWeight
          by_cases ht : 1 ≤ |m u|
          · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|m u|)
              (show 1+|m u| ≤ 2*|m u| by linarith) (by norm_num : 0 ≤ (3/4:ℝ))
            rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (abs_nonneg _)] at hh
            have h2 := Real.rpow_le_self_of_one_le (by norm_num : 1 ≤ (2:ℝ)) (by norm_num : (3/4:ℝ) ≤ 1)
            nlinarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (abs_nonneg (m u)) (3/4))]
          · have hh := Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (abs_nonneg (m u)) : 1 ≤ 1+|m u|)
              (by norm_num : (3/4:ℝ) ≤ 1)
            linarith [abs_nonneg (m u), Real.rpow_nonneg (abs_nonneg (m u)) (3/4)]
        change ENNReal.ofReal (e (3/4) u) ≤ 2 * ENNReal.ofReal (‖F u‖^2 / w u)
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
        apply ENNReal.ofReal_le_ofReal
        change e (3/4) u ≤ _
        unfold e
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) hwp).2
        nlinarith [mul_le_mul_of_nonneg_left hwle (sq_nonneg ‖F u‖)]
      _ = 2 * (∫⁻ u, ENNReal.ofReal (‖F u‖^2 / w u) ∂μ) := by
        rw [lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by gcongr
  have he5 : denominatorEnergy μ m (5/4) F ≤ 2 * denominatorEnergy μ m (3/4) F := by
    unfold denominatorEnergy
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono
    intro u
    change ENNReal.ofReal (e (5/4) u) ≤ 2 * ENNReal.ofReal (e (3/4) u)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    change e (5/4) u ≤ 2*e (3/4) u
    unfold e
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hle : 1 + |m u|^(3/4:ℝ) ≤ 2 * (1 + |m u|^(5/4:ℝ)) := by
      by_cases ht : 1 ≤ |m u|
      · have hh := Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (3/4:ℝ) ≤ 5/4)
        linarith [Real.rpow_nonneg (abs_nonneg (m u)) (5/4)]
      · have hh := Real.rpow_le_one (abs_nonneg (m u)) (le_of_not_ge ht) (by norm_num : 0 ≤ (3/4:ℝ))
        linarith [Real.rpow_nonneg (abs_nonneg (m u)) (5/4)]
    nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg ‖F u‖)]
  have he5fin : denominatorEnergy μ m (5/4) F < ∞ :=
    he5.trans_lt (ENNReal.mul_lt_top (by simp) (he3.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)))
  have hei : Integrable (e (5/4)) μ :=
    ⟨(em _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (en _))).2 he5fin⟩
  have heint : (∫ u, e (5/4) u ∂μ) = (denominatorEnergy μ m (5/4) F).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (en _)) (em _).aestronglyMeasurable
  let a := fun s : Set U => truncatedCoefficient s m F
  have hme : MeasurableSet {u : U | 1 < |m u|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  have ham : ∀ s, MeasurableSet s → Measurable (a s) :=
    fun s hs => (hF.div (Complex.continuous_ofReal.measurable.comp hm)).indicator (hs.inter hme)
  have hai : ∀ s, MeasurableSet s → μ s < ∞ → Integrable (a s) μ := by
    intro s hs hsfin
    apply bounded_indicator μ _ (hs.inter hme) ((measure_mono inter_subset_left).trans_lt hsfin)
      _ (hF.div (Complex.continuous_ofReal.measurable.comp hm)).aestronglyMeasurable
      (∫ v, ‖f v‖ ∂ν)
    intro u hu
    change ‖F u / (m u : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_self (norm_nonneg _) hu.2.le).trans (hb u)
  have henergy : ∀ s u, w u * ‖a s u‖^2 ≤ (s.indicator (fun u => 4 * e (5/4) u)) u := by
    intro s u
    by_cases hu : u ∈ s ∩ {u | 1 < |m u|}
    · have ht : 1 ≤ |m u| := hu.2.le
      simp only [a, truncatedCoefficient, indicator_of_mem hu, norm_div, Complex.norm_real,
        Real.norm_eq_abs, indicator_of_mem hu.1, e, w, modulationWeight, div_pow]
      calc
        _ = ‖F u‖^2 * ((1+|m u|)^(3/4:ℝ) / |m u|^2) := by ring
        _ ≤ ‖F u‖^2 * (4 / (1+|m u|^(5/4:ℝ))) := mul_le_mul_of_nonneg_left (weights _ ht).1 (sq_nonneg _)
        _ = _ := by ring
    · rw [show a s u = 0 by simp [a, truncatedCoefficient, hu], norm_zero]
      by_cases h : u ∈ s <;> simp [h, en]
  have hin : ∀ s, MeasurableSet s → Integrable (fun u => w u * ‖a s u‖^2) μ := by
    intro s hs
    apply ((hei.const_mul 4).indicator hs).mono_nonneg
      (hw.mul ((ham s hs).norm.pow_const 2)).aestronglyMeasurable
    · exact ae_of_all _ fun u => mul_nonneg (by linarith [hw1 u]) (sq_nonneg _)
    · exact ae_of_all _ (henergy s)
  have hLp : ∀ s, MeasurableSet s → μ s < ∞ → MemLp (synthesis μ K (a s)) 4 ν ∧
      physicalNorm 4 ν (synthesis μ K (a s)) ≤
        C * Real.sqrt (∫ u, (s.indicator (fun u => 4 * e (5/4) u)) u ∂μ) := by
    intro s hs hsfin
    obtain ⟨h, hb'⟩ := hest _ (ham s hs) (hai s hs hsfin) (hin s hs)
    refine ⟨h, hb'.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.sqrt_le_sqrt
    exact integral_mono (hin s hs) ((hei.const_mul 4).indicator hs) (henergy s)
  have hnorm : ∀ s, MeasurableSet s → μ s < ∞ →
      physicalNorm 4 ν (synthesis μ K (a s)) ≤ 2*C*Real.sqrt (denominatorEnergy μ m (5/4) F).toReal := by
    intro s hs hsfin
    apply (hLp s hs hsfin).2.trans
    have hle := integral_mono ((hei.const_mul 4).indicator hs) (hei.const_mul 4)
      (fun u => by by_cases hu : u ∈ s <;> simp [hu, en])
    rw [integral_const_mul, heint] at hle
    calc
      _ ≤ C * Real.sqrt (4*(denominatorEnergy μ m (5/4) F).toReal) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hC
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)), show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]; ring
  refine ⟨he3, he5, hnorm, ?_⟩
  let S := spanningSets μ
  let h : ∀ n, MemLp (synthesis μ K (a (S n))) 4 ν :=
    fun n => (hLp _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n)).1
  let G := fun n => (h n).toLp _
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have normeq {b : V → ℂ} (hb : MemLp b 4 ν) : ‖hb.toLp b‖ = physicalNorm 4 ν b := by
    rw [Lp.norm_toLp, toReal_eLpNorm hb.1, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hb.1]
    norm_num [physicalNorm]
  have htail : Tendsto (fun n => C * Real.sqrt (∫ u, ((S n)ᶜ).indicator (fun u => 4 * e (5/4) u) u ∂μ))
      atTop (𝓝 0) := by
    have hi : Tendsto (fun n => ∫ u, ((S n)ᶜ).indicator (fun u => 4 * e (5/4) u) u ∂μ)
        atTop (𝓝 (∫ u, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun u => 4 * e (5/4) u)
      · intro n
        exact ((hei.const_mul 4).indicator (measurableSet_spanningSets μ n).compl).1
      · exact hei.const_mul 4
      · intro n
        exact ae_of_all _ fun u => by by_cases hu : u ∈ S n <;> simp [S, hu, abs_of_nonneg (en _ _), en]
      · exact ae_of_all _ fun u => tendsto_const_nhds.congr' ((exhaust μ u).mono fun n hn => by simp [S, hn])
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hi)
  have hdist : ∀ n j, n ≤ j →
      dist (G j) (G n) ≤ C * Real.sqrt (∫ u, ((S n)ᶜ).indicator (fun u => 4 * e (5/4) u) u ∂μ) := by
    intro n j hnj
    let T := S j \ S n
    have hmT : MeasurableSet T := (measurableSet_spanningSets μ j).diff (measurableSet_spanningSets μ n)
    have hfT : μ T < ∞ := (measure_mono diff_subset).trans_lt (measure_spanningSets_lt_top μ j)
    have hdT : a (S j) - a (S n) = a T := by
      funext u
      have hsub := spanningSets_mono (μ := μ) hnj
      change a (spanningSets μ j) u - a (spanningSets μ n) u = a (spanningSets μ j \ spanningSets μ n) u
      by_cases hn : u ∈ spanningSets μ n
      · have hj := hsub hn
        by_cases hm' : 1 < |m u| <;> simp [a, truncatedCoefficient, hj, hn, hm']
      · by_cases hj : u ∈ spanningSets μ j <;> by_cases hm' : 1 < |m u| <;>
          simp [a, truncatedCoefficient, hj, hn, hm']
    have hsub : synthesis μ K (a (S j)) - synthesis μ K (a (S n)) = synthesis μ K (a T) := by
      rw [← hdT]
      funext v
      have hi (k : ℕ) : Integrable (fun u => K (u,v) * a (S k) u) μ :=
        (hai _ (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k)).mono
          (((hK.comp measurable_prodMk_right).mul (ham _ (measurableSet_spanningSets μ k))).aestronglyMeasurable)
          (ae_of_all _ fun u => by simp [norm_mul, hk, S])
      simp only [synthesis, Pi.sub_apply, mul_sub, integral_sub (hi j) (hi n)]
    have hT := hLp T hmT hfT
    rw [dist_eq_norm]
    change ‖(h j).toLp _ - (h n).toLp _‖ ≤ _
    rw [← MemLp.toLp_sub, normeq, hsub]
    apply hT.2.trans
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hC
    apply integral_mono ((hei.const_mul 4).indicator hmT) ((hei.const_mul 4).indicator (measurableSet_spanningSets μ n).compl)
    intro u
    by_cases hu : u ∈ T
    · have hn : u ∉ spanningSets μ n := hu.2
      simp [hu, hn, S]
    · by_cases hn : u ∈ spanningSets μ n <;> simp [hu, hn, en, S]
  have hcauchy : CauchySeq G := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds hε))
    exact ⟨N, fun n hn => (hdist N n hn).trans_lt (hN N le_rfl)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨h, g, hg, le_of_tendsto' hg.norm ?_⟩
  intro n
  exact (normeq (h n)).trans_le (hnorm _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n))
