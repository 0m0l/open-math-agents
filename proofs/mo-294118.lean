import OMAStatements.S_mo_294118

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_294118
open scoped Topology
open Set

namespace OMA.S_mo_294118

private noncomputable def upper (t : ℝ) : ℤ := max 0 ⌊t⌋ + 1
private noncomputable def lower (t : ℝ) : ℤ := max 1 ⌊t⌋

private lemma measurable_upper : Measurable upper :=
  (measurable_const.max Int.measurable_floor).add_const 1

private lemma measurable_lower : Measurable lower :=
  measurable_const.max Int.measurable_floor

private lemma upper_one (t : ℝ) : upper t = 1 ↔ t < 1 := by
  have h : ⌊t⌋ < (1 : ℤ) ↔ t < 1 := by simpa using (Int.floor_lt (a := t) (z := 1))
  rw [← h]
  unfold upper
  omega

private lemma lower_one (t : ℝ) : lower t = 1 ↔ t < 2 := by
  have h : ⌊t⌋ < (2 : ℤ) ↔ t < 2 := by simpa using (Int.floor_lt (a := t) (z := 2))
  rw [← h]
  unfold lower
  omega

private lemma floor_on (j : ℤ) {t : ℝ} (ht : t ∈ Ico (j : ℝ) (j + 1 : ℤ)) :
    ⌊t⌋ = j := by
  have h₁ := (Int.le_floor (a := t) (z := j)).2 ht.1
  have h₂ := (Int.floor_lt (a := t) (z := j + 1)).2 ht.2
  omega

private lemma measurable_levy : Measurable (fun t => ENNReal.ofReal (levyDensity t)) := by
  apply ENNReal.measurable_ofReal.comp
  unfold levyDensity levyMain
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma levy_positive {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < levyLaw (Ioo a b) := by
  unfold levyLaw
  rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff measurable_levy]
  have hsub : Ioo a b ⊆ Function.support (fun t => ENNReal.ofReal (levyDensity t)) ∩ Ioo a b := by
    intro t hmem
    have hpos : 0 < t := ha.trans_lt hmem.1
    have hval : 0 < levyDensity t := by
      rw [levyDensity, if_pos hpos]
      unfold levyMain
      positivity
    exact ⟨(ENNReal.ofReal_pos.mpr hval).ne', hmem⟩
  have hvol : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  exact hvol.trans_le (measure_mono hsub)

private lemma levy_nonneg : ∀ᵐ t ∂levyLaw, 0 ≤ t := by
  have hm : levyLaw (Iio 0) = 0 := by
    unfold levyLaw
    rw [withDensity_apply _ measurableSet_Iio]
    apply (setLIntegral_eq_zero_iff measurableSet_Iio measurable_levy).2
    exact Eventually.of_forall fun t ht => by
      change t < 0 at ht
      simp [levyDensity, if_neg (not_lt_of_ge ht.le)]
  rw [ae_iff]
  convert hm using 2
  ext t
  exact not_le

variable [IsProbabilityMeasure levyLaw]

private lemma sample_nonneg : ∀ᵐ ω ∂samples levyLaw, ∀ i : ℕ, 0 ≤ ω i := by
  rw [ae_all_iff]
  intro i
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => levyLaw) i
  exact ae_of_ae_map h.measurable.aemeasurable (h.map_eq.symm ▸ levy_nonneg)

private lemma iid_rounding (f : ℝ → ℤ) (hf : Measurable f)
    (h₁ : 0 < levyLaw (f ⁻¹' {1})) (h₂ : 0 < levyLaw (f ⁻¹' {2})) :
    LatticeIID (samples levyLaw) (fun i ω => f (ω i)) := by
  have hm (i : ℕ) : Measurable (fun ω : ℕ → ℝ => f (ω i)) :=
    hf.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : (samples levyLaw).map (fun ω : ℕ → ℝ => f (ω i)) = levyLaw.map f := by
    change (samples levyLaw).map (f ∘ Function.eval i) = _
    rw [← Measure.map_map hf (measurable_pi_apply i)]
    rw [samples, Measure.infinitePi_map_eval]
  refine ⟨iIndepFun_infinitePi (fun _ => hf), fun i =>
    ⟨(hm 0).aemeasurable, (hm i).aemeasurable, (hmap 0).trans (hmap i).symm⟩, ?_, ?_⟩
  · change 0 < (samples levyLaw) ((fun ω : ℕ → ℝ => f (ω 0)) ⁻¹' {1})
    rw [← Measure.map_apply (hm 0) (measurableSet_singleton _), hmap,
      Measure.map_apply hf (measurableSet_singleton _)]
    exact h₁
  · change 0 < (samples levyLaw) ((fun ω : ℕ → ℝ => f (ω 0)) ⁻¹' {2})
    rw [← Measure.map_apply (hm 0) (measurableSet_singleton _), hmap,
      Measure.map_apply hf (measurableSet_singleton _)]
    exact h₂

private lemma mass_at_n (f : ℝ → ℤ) (hf : Measurable f) (hmin : ∀ t, 1 ≤ f t)
    (n : ℕ) :
    latticeMass (samples levyLaw) (fun i ω => f (ω i)) n n =
      (levyLaw.real (f ⁻¹' {1})) ^ n := by
  classical
  have hs : {ω : ℕ → ℝ | partialSum (fun i ω => f (ω i)) n ω = (n : ℤ)} =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ => f ⁻¹' {1}) := by
    ext ω
    change (∑ i ∈ Finset.range n, f (ω i)) = (n : ℤ) ↔
      ∀ i ∈ Finset.range n, f (ω i) ∈ ({1} : Set ℤ)
    simp only [mem_singleton_iff]
    constructor
    · intro h i hi
      have hd : ∑ j ∈ Finset.range n, (f (ω j) - 1) = 0 := by
        rw [Finset.sum_sub_distrib, h]
        simp
      exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (hmin (ω j)))).mp hd i hi)
    · intro h
      rw [Finset.sum_congr rfl h]
      simp
  rw [latticeMass, hs, measureReal_def, samples, Measure.infinitePi_pi _
    (fun _ _ => hf (measurableSet_singleton _))]
  simp [measureReal_def, ENNReal.toReal_pow]

omit [IsProbabilityMeasure levyLaw] in
private lemma norming_eventually : ∀ᶠ n : ℕ in atTop, 0 < n ∧ norming n = (n : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hn, by simp [norming, max_eq_right hnR]⟩

omit [IsProbabilityMeasure levyLaw] in
private lemma near_zero : Tendsto (fun n : ℕ => (n : ℝ) / norming n) atTop (nhds 0) := by
  apply (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr'
  filter_upwards [norming_eventually] with n hn
  rw [hn.2]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.1.ne'
  field_simp

private lemma rounding_converges (f : ℝ → ℤ) (hf : Measurable f)
    (hbound : ∀ t : ℝ, 0 ≤ t → |(f t : ℝ) - t| ≤ 1)
    (hstable : ∀ n : ℕ, 0 < n → (samples levyLaw).map (scaledRealSums n) = levyLaw) :
    TendstoInDistribution (scaledSums (fun i ω => f (ω i))) atTop (fun t : ℝ => t)
      (fun _ => samples levyLaw) levyLaw := by
  have hr (n : ℕ) : Measurable (scaledRealSums n) := by
    unfold scaledRealSums
    fun_prop
  have hi (n : ℕ) : Measurable (scaledSums (fun i ω => f (ω i)) n) := by
    unfold scaledSums partialSum
    fun_prop
  have hweak : TendstoInDistribution scaledRealSums atTop (fun t : ℝ => t)
      (fun _ => samples levyLaw) levyLaw := by
    refine ⟨fun n => (hr n).aemeasurable, measurable_id.aemeasurable, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [norming_eventually] with n hn
    exact Subtype.ext (by simpa using (hstable n hn.1).symm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hweak ?_
    (fun n => (hi n).aemeasurable)
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((hi n).sub (hr n)).aestronglyMeasurable
  · filter_upwards [sample_nonneg] with ω hω
    have hnorm : Tendsto (fun n =>
        |scaledSums (fun i ω => f (ω i)) n ω - scaledRealSums n ω|) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds near_zero
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun n => ?_)
      have hn : 0 < norming n := by unfold norming; positivity
      unfold scaledSums partialSum scaledRealSums
      rw [← sub_div, abs_div, abs_of_pos hn]
      apply div_le_div_of_nonneg_right _ hn.le
      push_cast
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ i ∈ Finset.range n, ((f (ω i) : ℝ) - ω i)| ≤
            ∑ i ∈ Finset.range n, |(f (ω i) : ℝ) - ω i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hbound _ (hω i)
        _ = n := by simp
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [Real.dist_eq] using hnorm

omit [IsProbabilityMeasure levyLaw] in
private lemma upper_bound (t : ℝ) (ht : 0 ≤ t) : |(upper t : ℝ) - t| ≤ 1 := by
  have hf : 0 ≤ ⌊t⌋ := (Int.le_floor).2 (by exact_mod_cast ht)
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  rw [upper, max_eq_right hf, Int.cast_add, Int.cast_one, abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure levyLaw] in
private lemma lower_bound (t : ℝ) (ht : 0 ≤ t) : |(lower t : ℝ) - t| ≤ 1 := by
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  rw [lower, Int.cast_max, Int.cast_one, abs_le]
  constructor
  · linarith [le_max_right (1 : ℝ) (⌊t⌋ : ℝ)]
  · have h := max_le (show (1 : ℝ) ≤ t + 1 by linarith)
      (show (⌊t⌋ : ℝ) ≤ t + 1 by linarith)
    linarith

private lemma levy_Iio_order :
    0 < levyLaw.real (Iio 1) ∧ levyLaw.real (Iio 1) < levyLaw.real (Iio 2) ∧
      levyLaw.real (Iio 2) < 1 := by
  have h01 : 0 < levyLaw (Ioo 0 1) := levy_positive (by norm_num) (by norm_num)
  have h12 : 0 < levyLaw (Ioo 1 2) := levy_positive (by norm_num) (by norm_num)
  have h23 : 0 < levyLaw (Ioo 2 3) := levy_positive (by norm_num) (by norm_num)
  have hdisj (a b : ℝ) : Disjoint (Iio a) (Ioo a b) :=
    Set.disjoint_left.mpr fun _ hx hy => (lt_asymm hx hy.1)
  have hunion (a b : ℝ) (h : a ≤ b) : Iio a ∪ Ioo a b ⊆ Iio b := by
    rintro t (ht | ht)
    · exact ht.trans_le h
    · exact ht.2
  have hp : 0 < levyLaw (Iio 1) := h01.trans_le (measure_mono Ioo_subset_Iio_self)
  have hpq : levyLaw (Iio 1) < levyLaw (Iio 2) := by
    calc
      levyLaw (Iio 1) < levyLaw (Iio 1) + levyLaw (Ioo 1 2) :=
        ENNReal.lt_add_right (measure_ne_top _ _) h12.ne'
      _ = levyLaw (Iio 1 ∪ Ioo 1 2) := (measure_union (hdisj _ _) measurableSet_Ioo).symm
      _ ≤ levyLaw (Iio 2) := measure_mono (hunion _ _ (by norm_num))
  have hq : levyLaw (Iio 2) < 1 := by
    calc
      levyLaw (Iio 2) < levyLaw (Iio 2) + levyLaw (Ioo 2 3) :=
        ENNReal.lt_add_right (measure_ne_top _ _) h23.ne'
      _ = levyLaw (Iio 2 ∪ Ioo 2 3) := (measure_union (hdisj _ _) measurableSet_Ioo).symm
      _ ≤ levyLaw univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  exact ⟨ENNReal.toReal_pos hp.ne' (measure_ne_top _ _),
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hpq,
    by simpa [measureReal_def] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hq⟩

omit [IsProbabilityMeasure levyLaw] in
private theorem separation : GeometricSeparation := by
  intro _ hstable
  have hU : upper ⁻¹' ({1} : Set ℤ) = Iio 1 := by ext t; exact upper_one t
  have hL : lower ⁻¹' ({1} : Set ℤ) = Iio 2 := by ext t; exact lower_one t
  have hU2 : Ioo (1 : ℝ) 2 ⊆ upper ⁻¹' ({2} : Set ℤ) := by
    intro t ht
    have hfloor := floor_on 1 (t := t) (by exact ⟨by simpa using ht.1.le, by simpa using ht.2⟩)
    simp [upper, hfloor]
  have hL2 : Ioo (2 : ℝ) 3 ⊆ lower ⁻¹' ({2} : Set ℤ) := by
    intro t ht
    have hfloor := floor_on 2 (t := t) (by exact ⟨by simpa using ht.1.le, by simpa using ht.2⟩)
    simp [lower, hfloor]
  obtain ⟨hp, hpq, hq⟩ := levy_Iio_order
  have hp' : 0 < levyLaw (upper ⁻¹' {1}) := by
    rw [hU]
    exact pos_iff_ne_zero.2 (fun hz => hp.ne' (by simp [measureReal_def, hz]))
  have hq' : 0 < levyLaw (lower ⁻¹' {1}) := by
    rw [hL]
    exact pos_iff_ne_zero.2 (fun hz => (hp.trans hpq).ne' (by simp [measureReal_def, hz]))
  refine ⟨fun i ω => upper (ω i), fun i ω => lower (ω i),
    iid_rounding _ measurable_upper hp'
      ((levy_positive (by norm_num) (by norm_num)).trans_le (measure_mono hU2)),
    iid_rounding _ measurable_lower hq'
      ((levy_positive (by norm_num) (by norm_num)).trans_le (measure_mono hL2)),
    rounding_converges _ measurable_upper upper_bound hstable,
    rounding_converges _ measurable_lower lower_bound hstable, near_zero,
    levyLaw.real (Iio 1), levyLaw.real (Iio 2), hp, hpq, hq, ?_⟩
  have hpos := hp.trans hpq
  have hU_mass (n : ℕ) : latticeMass (samples levyLaw) (fun i ω => upper (ω i)) n n =
      (levyLaw.real (Iio 1)) ^ n := by
    rw [mass_at_n _ measurable_upper (fun _ => by unfold upper; omega), hU]
  have hL_mass (n : ℕ) : latticeMass (samples levyLaw) (fun i ω => lower (ω i)) n n =
      (levyLaw.real (Iio 2)) ^ n := by
    rw [mass_at_n _ measurable_lower (fun _ => by unfold lower; omega), hL]
  have hrat := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hp.le hpos.le) ((div_lt_one hpos).2 hpq)
  have hsep : Tendsto (fun n : ℕ =>
      latticeMass (samples levyLaw) (fun i ω => upper (ω i)) n n /
        latticeMass (samples levyLaw) (fun i ω => lower (ω i)) n n) atTop (nhds 0) :=
    hrat.congr fun n => by rw [hU_mass, hL_mass, div_pow]
  refine ⟨fun n => ⟨hU_mass n, hL_mass n⟩, hsep, ?_⟩
  intro lead hlead h
  have hratio := h.1.div h.2 one_ne_zero
  rw [div_self one_ne_zero] at hratio
  have hone : Tendsto (fun n : ℕ =>
      latticeMass (samples levyLaw) (fun i ω => upper (ω i)) n n /
        latticeMass (samples levyLaw) (fun i ω => lower (ω i)) n n) atTop (nhds 1) := by
    refine hratio.congr' ?_
    filter_upwards [hlead] with n hn
    change (latticeMass (samples levyLaw) (fun i ω => upper (ω i)) n n / lead n) /
      (latticeMass (samples levyLaw) (fun i ω => lower (ω i)) n n / lead n) = _
    rw [hU_mass, hL_mass]
    field_simp [hn.ne', (pow_pos hpos n).ne']
  exact zero_ne_one (tendsto_nhds_unique hsep hone)

omit [IsProbabilityMeasure levyLaw] in
private theorem additive : AdditiveRemainder := by
  intro a η mass density hη hlim herr
  refine ⟨η, hlim, ?_⟩
  intro n x hx hxa
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxZ : (1 : ℤ) ≤ x := by omega
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hxZ
  have ha := hx1.trans hxa
  have haR : 0 < a n := zero_lt_one.trans_le ha
  have hsqrt : Real.sqrt (x : ℝ) ≤ a n :=
    (Real.sqrt_le_sqrt hxa).trans (Real.sqrt_le_self_iff.2 (Or.inr ha))
  have hmul : (x : ℝ) * Real.sqrt x ≤ a n * a n :=
    mul_le_mul hxa hsqrt (Real.sqrt_nonneg _) haR.le
  refine (herr n x).trans ?_
  apply (div_le_div_iff₀ haR (mul_pos hxR (Real.sqrt_pos.2 hxR))).2
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmul (hη n)

end OMA.S_mo_294118

theorem OMA.solution : type_of% @OMA.S_mo_294118.main := ⟨additive, separation⟩

