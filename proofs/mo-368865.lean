import OMAStatements.S_mo_368865

namespace Mo368865Proof

open MeasureTheory OMA.S_mo_368865

noncomputable section

/-- Indicator function of a closed interval `[a, b]`. -/
private def indIcc (a b : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))

private lemma indIcc_mul (a b : ℝ) (u : ℝ → ℝ) :
    (fun t : ℝ => indIcc a b t * u t) = Set.indicator (Set.Icc a b) u := by
  funext t
  unfold indIcc
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, one_mul]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]

private lemma setIntegral_const_Icc {a b c : ℝ} (hab : a ≤ b) :
    (∫ _t in Set.Icc a b, c) = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma input_indIcc (a b : ℝ) : Input (indIcc a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact measurable_const.indicator measurableSet_Icc
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp))
  · intro t
    unfold indIcc
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]; norm_num
    · rw [Set.indicator_of_notMem ht]
  · refine ⟨1, fun t => ?_⟩
    unfold indIcc
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]; norm_num

private lemma admissible_indIcc (a b : ℝ) : Admissible (indIcc a b) := by
  refine ⟨input_indIcc a b, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
  intro t ht
  simp only [Function.mem_support, indIcc] at ht
  by_contra hnot
  exact ht (Set.indicator_of_notMem hnot _)

private lemma input_add {u v : ℝ → ℝ} (hu : Input u) (hv : Input v) :
    Input (fun t => u t + v t) := by
  obtain ⟨hu_m, hu_i, hu_nn, C₁, hC₁⟩ := hu
  obtain ⟨hv_m, hv_i, hv_nn, C₂, hC₂⟩ := hv
  exact ⟨hu_m.add hv_m, hu_i.add hv_i, fun t => add_nonneg (hu_nn t) (hv_nn t),
    ⟨C₁ + C₂, fun t => add_le_add (hC₁ t) (hC₂ t)⟩⟩

private lemma input_const_mul {c : ℝ} (hc : 0 ≤ c) {u : ℝ → ℝ} (hu : Input u) :
    Input (fun t => c * u t) := by
  obtain ⟨hu_m, hu_i, hu_nn, C, hC⟩ := hu
  exact ⟨measurable_const.mul hu_m, hu_i.const_mul c, fun t => mul_nonneg hc (hu_nn t),
    ⟨c * C, fun t => mul_le_mul_of_nonneg_left (hC t) hc⟩⟩

private lemma admissible_add {u v : ℝ → ℝ} (hu : Admissible u) (hv : Admissible v) :
    Admissible (fun t => u t + v t) :=
  ⟨input_add hu.1 hv.1, hu.2.add hv.2⟩

private lemma admissible_const_mul {c : ℝ} (hc : 0 ≤ c) {u : ℝ → ℝ} (hu : Admissible u) :
    Admissible (fun t => c * u t) :=
  ⟨input_const_mul hc hu.1, hu.2.mul_left⟩

/-- Fixed frequency profile `f₀ = 1_{[1, 11/10]}`. -/
private def f₀ : ℝ → ℝ := indIcc 1 (11 / 10)

/-- Fixed first spatial profile `g₀ = 1_{[0, 1/10]}`. -/
private def g₀ : ℝ → ℝ := indIcc 0 (1 / 10)

/-- Continuity of the sinc kernel `K x y z` in `(x, y, z)`. -/
private lemma continuous_K : Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) := by
  unfold K
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1 / Real.pi) :=
    continuous_fst.div_const Real.pi
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ => Real.sinc (p.1 * (p.2.2 - p.2.1))) :=
    Real.continuous_sinc.comp (continuous_fst.mul ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.comp continuous_snd)))
  exact h1.mul h2

/-- Inner integral `I(d, x, y) = ∫ z in [d, d + 1/10], K x y z`. -/
private def innerK (d x y : ℝ) : ℝ :=
  ∫ z : ℝ, indIcc d (d + 1 / 10) z * K x y z

/-- Double spatial integral `J(d, x) = ∫ y in [0, 1/10], innerK d x y`. -/
private def midK (d x : ℝ) : ℝ :=
  ∫ y : ℝ, g₀ y * innerK d x y

/-- Full triple integral `T(d) = Aone f₀ g₀ (indIcc d (d + 1/10))`. -/
private def fullK (d : ℝ) : ℝ :=
  Aone f₀ g₀ (indIcc d (d + 1 / 10))

private lemma integrable_indIcc_mul_K (d x y : ℝ) :
    Integrable (fun z : ℝ => indIcc d (d + 1 / 10) z * K x y z) := by
  have hcont : Continuous (fun z : ℝ => K x y z) :=
    continuous_K.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rw [indIcc_mul, integrable_indicator_iff measurableSet_Icc]
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

private lemma continuous_innerK (d : ℝ) : Continuous (fun p : ℝ × ℝ => innerK d p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => innerK d p.1 p.2) =
      fun p : ℝ × ℝ => ∫ z in Set.Icc d (d + 1 / 10), K p.1 p.2 z := by
    funext p
    unfold innerK
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
  rw [heq, continuous_iff_continuousAt]
  intro p₀
  refine continuousAt_of_dominated (bound := fun _ => (|p₀.1| + 1) / Real.pi) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall (fun p => ?_)
    exact (continuous_K.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun p hp => ?_⟩
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hp1 : |p.1| ≤ |p₀.1| + 1 := by
      have h1 : |p.1 - p₀.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hp
      have := abs_sub_abs_le_abs_sub p.1 p₀.1
      linarith
    have hsinc : |Real.sinc (p.1 * (z - p.2))| ≤ 1 := Real.abs_sinc_le_one _
    rw [Real.norm_eq_abs, K, abs_mul, abs_div, abs_of_pos Real.pi_pos]
    calc |p.1| / Real.pi * |Real.sinc (p.1 * (z - p.2))|
        ≤ |p.1| / Real.pi * 1 := mul_le_mul_of_nonneg_left hsinc (by positivity)
      _ = |p.1| / Real.pi := mul_one _
      _ ≤ (|p₀.1| + 1) / Real.pi := div_le_div_of_nonneg_right hp1 (le_of_lt Real.pi_pos)
  · exact integrableOn_const (by simp)
  · refine Filter.Eventually.of_forall (fun z => ?_)
    exact (continuous_K.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousAt

private lemma integrable_g0_mul_innerK (d x : ℝ) :
    Integrable (fun y : ℝ => g₀ y * innerK d x y) := by
  have hcont : Continuous (fun y : ℝ => innerK d x y) :=
    (continuous_innerK d).comp (continuous_const.prodMk continuous_id)
  unfold g₀
  rw [indIcc_mul, integrable_indicator_iff measurableSet_Icc]
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

private lemma continuous_midK (d : ℝ) : Continuous (midK d) := by
  have heq : midK d = fun x : ℝ => ∫ y in Set.Icc (0 : ℝ) (1 / 10), innerK d x y := by
    funext x
    unfold midK g₀
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
  rw [heq, continuous_iff_continuousAt]
  intro x₀
  have hbound : ∀ x y, |innerK d x y| ≤ (|x| / Real.pi) * (1 / 10) := by
    intro x y
    unfold innerK
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
    have hle : ‖∫ z in Set.Icc d (d + 1 / 10), K x y z‖ ≤
        ∫ _z in Set.Icc d (d + 1 / 10), (|x| / Real.pi) := by
      refine norm_integral_le_of_norm_le (integrableOn_const (by simp)) ?_
      refine Filter.Eventually.of_forall (fun z => ?_)
      rw [Real.norm_eq_abs, K, abs_mul, abs_div, abs_of_pos Real.pi_pos]
      calc |x| / Real.pi * |Real.sinc (x * (z - y))|
          ≤ |x| / Real.pi * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (by positivity)
        _ = |x| / Real.pi := mul_one _
    rw [Real.norm_eq_abs, setIntegral_const_Icc (by linarith)] at hle
    have hlen : (d + 1 / 10 - d) * (|x| / Real.pi) = (|x| / Real.pi) * (1 / 10) := by ring
    linarith
  refine continuousAt_of_dominated (bound := fun _ => ((|x₀| + 1) / Real.pi) * (1 / 10)) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall (fun x => ?_)
    exact ((continuous_innerK d).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun x hx => ?_⟩
    refine Filter.Eventually.of_forall (fun y => ?_)
    have hx1 : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Real.dist_eq] at hx
      linarith
    rw [Real.norm_eq_abs]
    exact le_trans (hbound x y) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hx1 (le_of_lt Real.pi_pos)) (by norm_num))
  · exact integrableOn_const (by simp)
  · refine Filter.Eventually.of_forall (fun y => ?_)
    exact ((continuous_innerK d).comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma integrableOn_f0_mul_midK (d : ℝ) :
    IntegrableOn (fun x : ℝ => f₀ x * midK d x) (Set.Ioi (0 : ℝ)) := by
  unfold f₀
  rw [indIcc_mul]
  have hint : Integrable (Set.indicator (Set.Icc (1 : ℝ) (11 / 10)) (midK d)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_midK d).continuousOn.integrableOn_compact isCompact_Icc)
  exact hint.integrableOn

/-- Linearity of `Aone f₀ g₀` in `h = c₁ • 1_{[0, 1/10]} + c₂ • 1_{[d, d+1/10]}`. -/
private lemma Aone_comb (c₁ c₂ d : ℝ) :
    Aone f₀ g₀ (fun z => c₁ * indIcc 0 (1 / 10) z + c₂ * indIcc d (d + 1 / 10) z) =
      c₁ * fullK 0 + c₂ * fullK d := by
  have hinner : ∀ x y : ℝ,
      (∫ z : ℝ, (c₁ * indIcc 0 (1 / 10) z + c₂ * indIcc d (d + 1 / 10) z) * K x y z) =
        c₁ * innerK 0 x y + c₂ * innerK d x y := by
    intro x y
    have h0 : (0 : ℝ) + 1 / 10 = 1 / 10 := zero_add _
    have hsplit : (fun z : ℝ => (c₁ * indIcc 0 (1 / 10) z + c₂ * indIcc d (d + 1 / 10) z) * K x y z) =
        fun z => c₁ * (indIcc 0 (0 + 1 / 10) z * K x y z) + c₂ * (indIcc d (d + 1 / 10) z * K x y z) := by
      funext z; rw [h0]; ring
    rw [hsplit, integral_add ((integrable_indIcc_mul_K 0 x y).const_mul c₁)
        ((integrable_indIcc_mul_K d x y).const_mul c₂),
      integral_const_mul, integral_const_mul]
    rfl
  have hmid : ∀ x : ℝ,
      (∫ y : ℝ, g₀ y * (c₁ * innerK 0 x y + c₂ * innerK d x y)) =
        c₁ * midK 0 x + c₂ * midK d x := by
    intro x
    have hsplit : (fun y : ℝ => g₀ y * (c₁ * innerK 0 x y + c₂ * innerK d x y)) =
        fun y => c₁ * (g₀ y * innerK 0 x y) + c₂ * (g₀ y * innerK d x y) := by
      funext y; ring
    rw [hsplit, integral_add ((integrable_g0_mul_innerK 0 x).const_mul c₁)
        ((integrable_g0_mul_innerK d x).const_mul c₂),
      integral_const_mul, integral_const_mul]
    rfl
  unfold Aone fullK Aone
  simp_rw [hinner, hmid]
  have hsplit : (fun x : ℝ => f₀ x * (c₁ * midK 0 x + c₂ * midK d x)) =
      fun x => c₁ * (f₀ x * midK 0 x) + c₂ * (f₀ x * midK d x) := by
    funext x; ring
  rw [hsplit, integral_add ((integrableOn_f0_mul_midK 0).const_mul c₁)
      ((integrableOn_f0_mul_midK d).const_mul c₂),
    integral_const_mul, integral_const_mul]
  rfl

/-- `Azero f₀ g₀ (c₁ * g₀ + c₂ * indIcc d (d + 1/10)) = c₁ / 100` whenever `d > 1/10`. -/
private lemma Azero_comb (c₁ c₂ d : ℝ) (hd : 1 / 10 < d) :
    Azero f₀ g₀ (fun y => c₁ * indIcc 0 (1 / 10) y + c₂ * indIcc d (d + 1 / 10) y) =
      c₁ / 100 := by
  unfold Azero
  have hspatial : (∫ y : ℝ, g₀ y * (c₁ * indIcc 0 (1 / 10) y + c₂ * indIcc d (d + 1 / 10) y)) =
      c₁ / 10 := by
    have hfun : (fun y : ℝ => g₀ y * (c₁ * indIcc 0 (1 / 10) y + c₂ * indIcc d (d + 1 / 10) y)) =
        Set.indicator (Set.Icc (0 : ℝ) (1 / 10)) (fun _ => c₁) := by
      funext y
      unfold g₀ indIcc
      by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 / 10)
      · have hnot : y ∉ Set.Icc d (d + 1 / 10) := fun h => by linarith [hy.2, h.1]
        rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hnot, Set.indicator_of_mem hy]
        ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const_Icc (by norm_num)]
    ring
  rw [hspatial]
  have hsub : Set.Icc (1 : ℝ) (11 / 10) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    change 0 < x
    linarith [hx.1]
  have hfreq : (∫ x in Set.Ioi (0 : ℝ), f₀ x * (c₁ / 10)) = (1 / 10) * (c₁ / 10) := by
    unfold f₀
    rw [indIcc_mul, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_const_Icc (by norm_num)]
    ring
  rw [hfreq]
  ring

/-- Helper: if `K x y z ≥ m > 0` on `[1, 11/10] × [0, 1/10] × [d, d + 1/10]`, then `fullK d > 0`. -/
private lemma fullK_pos_of_lower_bound {d m : ℝ} (hm : 0 < m)
    (hK : ∀ x ∈ Set.Icc (1 : ℝ) (11 / 10), ∀ y ∈ Set.Icc (0 : ℝ) (1 / 10),
      ∀ z ∈ Set.Icc d (d + 1 / 10), m ≤ K x y z) :
    0 < fullK d := by
  have hinner : ∀ x ∈ Set.Icc (1 : ℝ) (11 / 10), ∀ y ∈ Set.Icc (0 : ℝ) (1 / 10),
      m / 10 ≤ innerK d x y := by
    intro x hx y hy
    unfold innerK
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
    have hconst : (∫ _z in Set.Icc d (d + 1 / 10), m) = m / 10 := by
      rw [setIntegral_const_Icc (by linarith)]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) ?_ measurableSet_Icc (hK x hx y hy)
    exact (continuous_K.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hmid : ∀ x ∈ Set.Icc (1 : ℝ) (11 / 10), m / 100 ≤ midK d x := by
    intro x hx
    unfold midK g₀
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
    have hconst : (∫ _y in Set.Icc (0 : ℝ) (1 / 10), m / 10) = m / 100 := by
      rw [setIntegral_const_Icc (by norm_num)]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) ?_ measurableSet_Icc (hinner x hx)
    exact ((continuous_innerK d).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hsub : Set.Icc (1 : ℝ) (11 / 10) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx; change 0 < x; linarith [hx.1]
  have hfull : fullK d = ∫ x in Set.Icc (1 : ℝ) (11 / 10), midK d x := by
    change ∫ x in Set.Ioi (0 : ℝ), f₀ x * midK d x = _
    unfold f₀
    rw [indIcc_mul, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
  rw [hfull]
  have hconst : (∫ _x in Set.Icc (1 : ℝ) (11 / 10), m / 100) = m / 1000 := by
    rw [setIntegral_const_Icc (by norm_num)]; ring
  have hle : m / 1000 ≤ ∫ x in Set.Icc (1 : ℝ) (11 / 10), midK d x := by
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((continuous_midK d).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc hmid
  linarith

/-- Helper: if `K x y z ≤ -m < 0` on `[1, 11/10] × [0, 1/10] × [d, d + 1/10]`, then `fullK d < 0`. -/
private lemma fullK_neg_of_upper_bound {d m : ℝ} (hm : 0 < m)
    (hK : ∀ x ∈ Set.Icc (1 : ℝ) (11 / 10), ∀ y ∈ Set.Icc (0 : ℝ) (1 / 10),
      ∀ z ∈ Set.Icc d (d + 1 / 10), K x y z ≤ -m) :
    fullK d < 0 := by
  have hinner : ∀ x ∈ Set.Icc (1 : ℝ) (11 / 10), ∀ y ∈ Set.Icc (0 : ℝ) (1 / 10),
      innerK d x y ≤ -(m / 10) := by
    intro x hx y hy
    unfold innerK
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
    have hconst : (∫ _z in Set.Icc d (d + 1 / 10), (-m)) = -(m / 10) := by
      rw [setIntegral_const_Icc (by linarith)]; ring
    rw [← hconst]
    refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc (hK x hx y hy)
    exact (continuous_K.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hmid : ∀ x ∈ Set.Icc (1 : ℝ) (11 / 10), midK d x ≤ -(m / 100) := by
    intro x hx
    unfold midK g₀
    rw [indIcc_mul, integral_indicator measurableSet_Icc]
    have hconst : (∫ _y in Set.Icc (0 : ℝ) (1 / 10), -(m / 10)) = -(m / 100) := by
      rw [setIntegral_const_Icc (by norm_num)]; ring
    rw [← hconst]
    refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc (hinner x hx)
    exact ((continuous_innerK d).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hsub : Set.Icc (1 : ℝ) (11 / 10) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx; change 0 < x; linarith [hx.1]
  have hfull : fullK d = ∫ x in Set.Icc (1 : ℝ) (11 / 10), midK d x := by
    change ∫ x in Set.Ioi (0 : ℝ), f₀ x * midK d x = _
    unfold f₀
    rw [indIcc_mul, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
  rw [hfull]
  have hconst : (∫ _x in Set.Icc (1 : ℝ) (11 / 10), -(m / 100)) = -(m / 1000) := by
    rw [setIntegral_const_Icc (by norm_num)]; ring
  have hle : ∫ x in Set.Icc (1 : ℝ) (11 / 10), midK d x ≤ -(m / 1000) := by
    rw [← hconst]
    refine setIntegral_mono_on
      ((continuous_midK d).continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (by simp)) measurableSet_Icc hmid
  linarith

/-- At `d = π / 2`, `fullK (π / 2) > 0`. -/
private lemma fullK_pi_div_two_pos : 0 < fullK (Real.pi / 2) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  refine fullK_pos_of_lower_bound (m := 1 / (20 * Real.pi)) (by positivity) ?_
  intro x hx y hy z hz
  have hzy_lo : Real.pi / 2 - 1 / 10 ≤ z - y := by linarith [hz.1, hy.2]
  have hzy_hi : z - y ≤ Real.pi / 2 + 1 / 10 := by linarith [hz.2, hy.1]
  have hθ_lo : Real.pi / 4 ≤ x * (z - y) := by nlinarith [hx.1]
  have hθ_hi : x * (z - y) ≤ 3 * Real.pi / 4 := by nlinarith [hx.1, hx.2]
  have hθ_pos : 0 < x * (z - y) := by linarith
  have hsin_ge : 1 / 2 ≤ Real.sin (x * (z - y)) := by
    have hsq2 : 1 / 2 ≤ Real.sqrt 2 / 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    by_cases hle : x * (z - y) ≤ Real.pi / 2
    · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hθ_lo
      rw [Real.sin_pi_div_four] at h1
      linarith
    · push Not at hle
      have hsub_lo : Real.pi / 4 ≤ Real.pi - x * (z - y) := by linarith
      have hsub_hi : Real.pi - x * (z - y) ≤ Real.pi / 2 := by linarith
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hsub_hi hsub_lo
      rw [Real.sin_pi_sub, Real.sin_pi_div_four] at h1
      linarith
  unfold K
  rw [Real.sinc_of_ne_zero (ne_of_gt hθ_pos)]
  have hθ_le : x * (z - y) ≤ 10 := by linarith
  have hfrac : 1 / 20 ≤ Real.sin (x * (z - y)) / (x * (z - y)) := by
    rw [div_le_div_iff₀ (by norm_num) hθ_pos]
    nlinarith
  have hx_div : 1 / Real.pi ≤ x / Real.pi :=
    div_le_div_of_nonneg_right hx.1 (le_of_lt Real.pi_pos)
  have hx_div_nn : 0 ≤ x / Real.pi := div_nonneg (by linarith [hx.1]) (le_of_lt Real.pi_pos)
  calc 1 / (20 * Real.pi) = (1 / Real.pi) * (1 / 20) := by ring
    _ ≤ (x / Real.pi) * (Real.sin (x * (z - y)) / (x * (z - y))) :=
      mul_le_mul hx_div hfrac (by norm_num) hx_div_nn

/-- At `d = 3 * π / 2`, `fullK (3 * π / 2) < 0`. -/
private lemma fullK_three_pi_div_two_neg : fullK (3 * Real.pi / 2) < 0 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  refine fullK_neg_of_upper_bound (m := 1 / (20 * Real.pi)) (by positivity) ?_
  intro x hx y hy z hz
  have hzy_lo : 3 * Real.pi / 2 - 1 / 10 ≤ z - y := by linarith [hz.1, hy.2]
  have hzy_hi : z - y ≤ 3 * Real.pi / 2 + 1 / 10 := by linarith [hz.2, hy.1]
  have hθ_lo : 5 * Real.pi / 4 ≤ x * (z - y) := by nlinarith [hx.1]
  have hθ_hi : x * (z - y) ≤ 7 * Real.pi / 4 := by nlinarith [hx.1, hx.2]
  have hθ_pos : 0 < x * (z - y) := by linarith
  have hsin_le : Real.sin (x * (z - y)) ≤ -(1 / 2) := by
    have hsq2 : 1 / 2 ≤ Real.sqrt 2 / 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hshift : Real.sin (x * (z - y)) = -Real.sin (x * (z - y) - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [hshift]
    set φ := x * (z - y) - Real.pi
    have hφ_lo : Real.pi / 4 ≤ φ := by dsimp only [φ]; linarith
    have hφ_hi : φ ≤ 3 * Real.pi / 4 := by dsimp only [φ]; linarith
    have hge : 1 / 2 ≤ Real.sin φ := by
      by_cases hle : φ ≤ Real.pi / 2
      · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hφ_lo
        rw [Real.sin_pi_div_four] at h1
        linarith
      · push Not at hle
        have hsub_lo : Real.pi / 4 ≤ Real.pi - φ := by linarith
        have hsub_hi : Real.pi - φ ≤ Real.pi / 2 := by linarith
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hsub_hi hsub_lo
        rw [Real.sin_pi_sub, Real.sin_pi_div_four] at h1
        linarith
    linarith
  unfold K
  rw [Real.sinc_of_ne_zero (ne_of_gt hθ_pos)]
  have hθ_le : x * (z - y) ≤ 10 := by linarith
  have hfrac : Real.sin (x * (z - y)) / (x * (z - y)) ≤ -(1 / 20) := by
    rw [div_le_iff₀ hθ_pos]
    nlinarith
  have hx_div_nn : 0 ≤ x / Real.pi := div_nonneg (by linarith [hx.1]) (le_of_lt Real.pi_pos)
  have h1 : (x / Real.pi) * (Real.sin (x * (z - y)) / (x * (z - y))) ≤
      (x / Real.pi) * (-(1 / 20)) :=
    mul_le_mul_of_nonneg_left hfrac hx_div_nn
  have hx_div : 1 / Real.pi ≤ x / Real.pi :=
    div_le_div_of_nonneg_right hx.1 (le_of_lt Real.pi_pos)
  have h2 : (x / Real.pi) * (-(1 / 20)) ≤ -(1 / (20 * Real.pi)) := by
    have hr : (1 / Real.pi) * (-(1 / 20)) = -(1 / (20 * Real.pi)) := by ring
    linarith
  linarith

private lemma main_proof (s : ℝ) (hs : 0 < s) (v : ℝ) :
    ∃ f g h : ℝ → ℝ,
      Input f ∧ Admissible g ∧ Admissible h ∧ Azero f g h = s ∧ Aone f g h = v := by
  let c₁ : ℝ := 100 * s
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
  by_cases hv : c₁ * fullK 0 ≤ v
  · have hpos := fullK_pi_div_two_pos
    let c₂ : ℝ := (v - c₁ * fullK 0) / fullK (Real.pi / 2)
    have hc₂ : 0 ≤ c₂ := div_nonneg (sub_nonneg.mpr hv) (le_of_lt hpos)
    refine ⟨f₀, g₀, fun z => c₁ * indIcc 0 (1 / 10) z + c₂ * indIcc (Real.pi / 2) (Real.pi / 2 + 1 / 10) z,
      input_indIcc _ _, admissible_indIcc _ _,
      admissible_add (admissible_const_mul hc₁ (admissible_indIcc _ _))
        (admissible_const_mul hc₂ (admissible_indIcc _ _)),
      ?_, ?_⟩
    · rw [Azero_comb c₁ c₂ (Real.pi / 2) (by linarith [Real.pi_gt_three])]
      dsimp only [c₁]; ring
    · rw [Aone_comb c₁ c₂ (Real.pi / 2)]
      dsimp only [c₂]
      field_simp [ne_of_gt hpos]
      ring
  · push Not at hv
    have hneg := fullK_three_pi_div_two_neg
    let c₂ : ℝ := (v - c₁ * fullK 0) / fullK (3 * Real.pi / 2)
    have hc₂ : 0 ≤ c₂ := div_nonneg_of_nonpos (le_of_lt (sub_neg.mpr hv)) (le_of_lt hneg)
    refine ⟨f₀, g₀, fun z => c₁ * indIcc 0 (1 / 10) z +
        c₂ * indIcc (3 * Real.pi / 2) (3 * Real.pi / 2 + 1 / 10) z,
      input_indIcc _ _, admissible_indIcc _ _,
      admissible_add (admissible_const_mul hc₁ (admissible_indIcc _ _))
        (admissible_const_mul hc₂ (admissible_indIcc _ _)),
      ?_, ?_⟩
    · rw [Azero_comb c₁ c₂ (3 * Real.pi / 2) (by linarith [Real.pi_gt_three])]
      dsimp only [c₁]; ring
    · rw [Aone_comb c₁ c₂ (3 * Real.pi / 2)]
      dsimp only [c₂]
      field_simp [ne_of_lt hneg]
      ring

end

end Mo368865Proof

theorem OMA.solution : type_of% @OMA.S_mo_368865.main :=
  Mo368865Proof.main_proof
