import OMAStatements.S_mo_132610

/-!
# Complex (1+)-injective Banach spaces are 1-injective (mo-132610)

Problem: MathOverflow 132610 (F. K. Dashiell, Jr., 2013); Lean statement by @huddster2000.
Mathematical proof architecture inspired by T. Kania and G. Lewicki (arXiv:2610.14121v2),
formalized from scratch via a self-contained Lean 4 proof using bounded weak intersection
properties, 3-ball bipolarity, Milman converse to Krein--Milman, facial descent,
real-form decomposition on the state space, Dedekind completeness, and Hahn--Banach--Kantorovich.
-/

namespace MO132610

/-- Complex norm-squared expansion along a unit direction `u`. -/
lemma complex_norm_sq_add_real_mul (w u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    ‖w + (s : ℂ) * u‖ ^ 2 = ‖w‖ ^ 2 + 2 * s * (u * starRingEnd ℂ w).re + s ^ 2 := by
  have h1 : ‖w + (s : ℂ) * u‖ ^ 2 = Complex.normSq (w + (s : ℂ) * u) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖w‖ ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq _).symm
  have h3 : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [h1, h2, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, h3, mul_one]
  have hre : (w * starRingEnd ℂ ((s : ℂ) * u)).re = s * (u * starRingEnd ℂ w).re := by
    simp only [map_mul, Complex.conj_ofReal]
    have hc : (w * ((s : ℂ) * starRingEnd ℂ u)).re =
        (starRingEnd ℂ (w * ((s : ℂ) * starRingEnd ℂ u))).re := by
      rw [Complex.conj_re]
    rw [hc]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have heq : starRingEnd ℂ w * ((s : ℂ) * u) = (s : ℂ) * (u * starRingEnd ℂ w) := by ring
    rw [heq, Complex.re_ofReal_mul]
  rw [hre]
  ring

/-- Complex norm-squared expansion for `z - s * u` along a unit direction `u`. -/
lemma complex_norm_sq_sub_real_mul (z u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    ‖z - (s : ℂ) * u‖ ^ 2 = ‖z‖ ^ 2 - 2 * s * (z * starRingEnd ℂ u).re + s ^ 2 := by
  have h := complex_norm_sq_add_real_mul z u hu (-s)
  have heq : z + ((-s : ℝ) : ℂ) * u = z - (s : ℂ) * u := by
    push_cast
    ring
  rw [heq] at h
  have hre : (u * starRingEnd ℂ z).re = (z * starRingEnd ℂ u).re := by
    have hc : (u * starRingEnd ℂ z).re = (starRingEnd ℂ (u * starRingEnd ℂ z)).re := by
      rw [Complex.conj_re]
    rw [hc]
    simp only [map_mul, Complex.conj_conj, mul_comm]
  rw [hre] at h
  linarith

/-- Stability of intersections of complex discs with uniformly bounded radii
(Kania--Lewicki Lemma 3.1). -/
theorem disc_stability {ι : Type*} [Nonempty ι] (c : ι → ℂ) (r : ι → ℝ)
    (R η : ℝ) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hr0 : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i ≤ R)
    (hA : (⋂ i, Metric.closedBall (c i) (r i)).Nonempty)
    (z : ℂ) (hz : ∀ i, z ∈ Metric.closedBall (c i) (r i + η)) :
    ∃ a ∈ ⋂ i, Metric.closedBall (c i) (r i),
      ‖z - a‖ ≤ Real.sqrt (2 * R * η + η ^ 2) := by
  set A : Set ℂ := ⋂ i, Metric.closedBall (c i) (r i)
  have hA_closed : IsClosed A := isClosed_iInter fun i => Metric.isClosed_closedBall
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (c i₀) (r i₀)).of_isClosed_subset hA_closed (Set.iInter_subset _ i₀)
  have hcont : ContinuousOn (fun w : ℂ => ‖z - w‖) A :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨a, haA, haMin⟩ := hA_comp.exists_isMinOn hA hcont
  refine ⟨a, haA, ?_⟩
  set d : ℝ := ‖z - a‖
  have hd0 : 0 ≤ d := norm_nonneg _
  by_cases hd : d = 0
  · rw [hd]
    exact Real.sqrt_nonneg _
  have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
  have hdsq : d ^ 2 ≤ 2 * R * η + η ^ 2 := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := d ^ 2 - (2 * R * η + η ^ 2)
    have hε : 0 < ε := sub_pos.mpr hlt
    set t : ℝ := min (d / 2) (min 1 (ε / (2 * (2 * R + d + 1))))
    have ht_pos : 0 < t := by
      refine lt_min (half_pos hd_pos) (lt_min one_pos ?_)
      exact div_pos hε (by nlinarith)
    have ht_lt_d : t < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd_pos)
    have ht_le_one : t ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_le_eps : t ≤ ε / (2 * (2 * R + d + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    set u : ℂ := ((d⁻¹ : ℝ) : ℂ) * (z - a)
    have hu : ‖u‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd0)]
      exact inv_mul_cancel₀ hd
    have hza : z - a = (d : ℂ) * u := by
      simp only [u]
      have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
      push_cast
      field_simp [hdC]
    have hnotA : a + (t : ℂ) * u ∉ A := by
      intro hmem
      have hmin : d ≤ ‖z - (a + (t : ℂ) * u)‖ := haMin hmem
      have hsub : z - (a + (t : ℂ) * u) = ((d - t : ℝ) : ℂ) * u := by
        calc z - (a + (t : ℂ) * u) = (z - a) - (t : ℂ) * u := by ring
          _ = (d : ℂ) * u - (t : ℂ) * u := by rw [hza]
          _ = ((d - t : ℝ) : ℂ) * u := by push_cast; ring
      rw [hsub, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (sub_pos.mpr ht_lt_d))] at hmin
      linarith
    have hex : ∃ i, r i < ‖a + (t : ℂ) * u - c i‖ := by
      by_contra hall
      push Not at hall
      apply hnotA
      exact Set.mem_iInter.mpr fun i => Metric.mem_closedBall.mpr (by
        simpa [dist_eq_norm] using hall i)
    obtain ⟨i, hi⟩ := hex
    set w : ℂ := a - c i
    have hw_le_r : ‖w‖ ≤ r i := by
      have hm := Set.mem_iInter.mp haA i
      simpa [w, Metric.mem_closedBall, dist_eq_norm] using hm
    have hw_le_R : ‖w‖ ≤ R := le_trans hw_le_r (hrR i)
    set v : ℝ := (u * starRingEnd ℂ w).re
    have hv_abs : |v| ≤ R := by
      have h1 : |v| ≤ ‖u * starRingEnd ℂ w‖ := Complex.abs_re_le_norm _
      rw [norm_mul, hu, one_mul, Complex.norm_conj] at h1
      exact le_trans h1 hw_le_R
    have hv_le_R : v ≤ R := (abs_le.mp hv_abs).2
    have hexp_t : (r i) ^ 2 < ‖w‖ ^ 2 + 2 * t * v + t ^ 2 := by
      have h1 : (r i) ^ 2 < ‖w + (t : ℂ) * u‖ ^ 2 := by
        have hrew : a + (t : ℂ) * u - c i = w + (t : ℂ) * u := by simp only [w]; ring
        rw [← hrew]
        exact pow_lt_pow_left₀ hi (hr0 i) (by norm_num)
      rwa [complex_norm_sq_add_real_mul w u hu t] at h1
    have hw_sq_le : ‖w‖ ^ 2 ≤ (r i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le_r 2
    have hv_lb : -(t / 2) < v := by nlinarith
    have hdiff_ub : (r i) ^ 2 - ‖w‖ ^ 2 < 2 * t * R + t ^ 2 := by nlinarith
    have hzc : z - c i = w + (d : ℂ) * u := by
      calc z - c i = (a - c i) + (z - a) := by ring
        _ = w + (d : ℂ) * u := by rw [hza]
    have hzc_lb : (r i) ^ 2 - (2 * t * R + t ^ 2) - d * t + d ^ 2 < ‖z - c i‖ ^ 2 := by
      rw [hzc, complex_norm_sq_add_real_mul w u hu d]
      nlinarith
    have hzc_ub : ‖z - c i‖ ^ 2 ≤ (r i) ^ 2 + 2 * R * η + η ^ 2 := by
      have hm : ‖z - c i‖ ≤ r i + η := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz i
      have hsq : ‖z - c i‖ ^ 2 ≤ (r i + η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
      nlinarith [hrR i]
    have htsq : t ^ 2 ≤ t := by nlinarith
    have hcomb : ε < (2 * R + d + 1) * t := by
      have : d ^ 2 - (2 * R * η + η ^ 2) < (2 * R + d) * t + t ^ 2 := by linarith
      nlinarith
    have hbound : (2 * R + d + 1) * t ≤ ε / 2 := by
      have hpos : 0 < 2 * (2 * R + d + 1) := by linarith
      have hm := mul_le_mul_of_nonneg_left ht_le_eps (le_of_lt hpos)
      rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at hm
      linarith
    linarith
  calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd0).symm
    _ ≤ Real.sqrt (2 * R * η + η ^ 2) := Real.sqrt_le_sqrt hdsq

/-- Radial clipping of a scalar in the closed unit disc to radius `p`. -/
noncomputable def qClip (p : ℝ) (a : ℂ) : ℂ :=
  if ‖a‖ ≤ p then a else ((p / ‖a‖ : ℝ) : ℂ) * a

/-- Rescaled radial clipping `w_p(a) = p⁻¹ q_p(a)`. -/
noncomputable def wClip (p : ℝ) (a : ℂ) : ℂ :=
  ((p⁻¹ : ℝ) : ℂ) * qClip p a

/-- Radial clipping inclusion `D(0, 1) ∩ D(a, √(1 - p^2)) ⊆ D(q_p(a), √(1 - p^2))`
(Kania--Lewicki Lemma 4.1, first part). -/
lemma clipping_mem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a z : ℂ)
    (_ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hza : ‖z - a‖ ≤ Real.sqrt (1 - p ^ 2)) :
    ‖z - qClip p a‖ ≤ Real.sqrt (1 - p ^ 2) := by
  by_cases hap : ‖a‖ ≤ p
  · simp [qClip, hap, hza]
  · push Not at hap
    have hs_pos : 0 < ‖a‖ := lt_trans hp0 hap
    set s : ℝ := ‖a‖
    set u : ℂ := ((s⁻¹ : ℝ) : ℂ) * a
    have hu : ‖u‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs_pos))]
      exact inv_mul_cancel₀ (ne_of_gt hs_pos)
    have ha_eq : a = (s : ℂ) * u := by
      simp only [u]
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      push_cast
      field_simp [hsC]
    have hq_eq : qClip p a = (p : ℂ) * u := by
      simp only [qClip, not_le.mpr hap, ite_false, u, s]
      push_cast
      ring
    set d : ℝ := Real.sqrt (1 - p ^ 2)
    have hd_sq : d ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by nlinarith)
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    by_contra hgt
    push Not at hgt
    have hsq_gt : d ^ 2 < ‖z - (p : ℂ) * u‖ ^ 2 := by
      rw [← hq_eq]
      exact pow_lt_pow_left₀ hgt hd0 (by norm_num)
    have hsq_le : ‖z - (s : ℂ) * u‖ ^ 2 ≤ d ^ 2 := by
      rw [← ha_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hza 2
    set x : ℝ := (z * starRingEnd ℂ u).re
    have hexp_s := complex_norm_sq_sub_real_mul z u hu s
    have hexp_p := complex_norm_sq_sub_real_mul z u hu p
    have hz_sq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hlt_diff : (s - p) * (s + p - 2 * x) < 0 := by nlinarith
    have hx_gt : s + p < 2 * x := by nlinarith
    nlinarith

lemma wClip_norm_le_one (p : ℝ) (hp0 : 0 < p) (a : ℂ) : ‖wClip p a‖ ≤ 1 := by
  simp only [wClip, qClip]
  by_cases hap : ‖a‖ ≤ p
  · simp only [hap, ite_true, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp0))]
    rw [inv_mul_le_iff₀ hp0, mul_one]
    exact hap
  · push Not at hap
    have hs_pos : 0 < ‖a‖ := lt_trans hp0 hap
    simp only [not_le.mpr hap, ite_false, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp0)),
      Real.norm_of_nonneg (div_nonneg (le_of_lt hp0) (le_of_lt hs_pos))]
    field_simp [ne_of_gt hp0, ne_of_gt hs_pos]
    exact le_rfl

lemma wClip_sub_two_mul_norm_le_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a : ℂ)
    (ha : ‖a‖ ≤ 1) : ‖wClip p a - 2 * a‖ ≤ 1 := by
  simp only [wClip, qClip]
  by_cases hap : ‖a‖ ≤ p
  · simp only [hap, ite_true]
    have hrew : ((p⁻¹ : ℝ) : ℂ) * a - 2 * a = (((p⁻¹ - 2 : ℝ) : ℂ)) * a := by
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |p⁻¹ - 2| * ‖a‖ ≤ |p⁻¹ - 2| * p :=
      mul_le_mul_of_nonneg_left hap (abs_nonneg _)
    have h2 : |p⁻¹ - 2| * p = |1 - 2 * p| := by
      calc |p⁻¹ - 2| * p = |p⁻¹ - 2| * |p| := by rw [abs_of_pos hp0]
        _ = |(p⁻¹ - 2) * p| := (abs_mul _ _).symm
        _ = |1 - 2 * p| := by congr 1; field_simp [ne_of_gt hp0]
    rw [h2] at h1
    have h3 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_trans h1 h3
  · push Not at hap
    have hs_pos : 0 < ‖a‖ := lt_trans hp0 hap
    simp only [not_le.mpr hap, ite_false]
    have hrew : ((p⁻¹ : ℝ) : ℂ) * (((p / ‖a‖ : ℝ) : ℂ) * a) - 2 * a =
        (((‖a‖⁻¹ - 2 : ℝ) : ℂ)) * a := by
      have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp0)
      push_cast
      field_simp [hpC]
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |‖a‖⁻¹ - 2| * ‖a‖ = |1 - 2 * ‖a‖| := by
      calc |‖a‖⁻¹ - 2| * ‖a‖ = |‖a‖⁻¹ - 2| * |‖a‖| := by rw [abs_of_pos hs_pos]
        _ = |(‖a‖⁻¹ - 2) * ‖a‖| := (abs_mul _ _).symm
        _ = |1 - 2 * ‖a‖| := by congr 1; field_simp [ne_of_gt hs_pos]
    rw [h2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma wClip_sub_norm_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a : ℂ)
    (ha : ‖a‖ ≤ 1) : ‖wClip p a - a‖ ≤ 1 - p := by
  simp only [wClip, qClip]
  by_cases hap : ‖a‖ ≤ p
  · simp only [hap, ite_true]
    have hrew : ((p⁻¹ : ℝ) : ℂ) * a - a = (((p⁻¹ - 1 : ℝ) : ℂ)) * a := by
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by rw [sub_nonneg]; exact (one_le_inv₀ hp0).mpr (le_of_lt hp1))]
    have h1 : (p⁻¹ - 1) * ‖a‖ ≤ (p⁻¹ - 1) * p :=
      mul_le_mul_of_nonneg_left hap (by rw [sub_nonneg]; exact (one_le_inv₀ hp0).mpr (le_of_lt hp1))
    have h2 : (p⁻¹ - 1) * p = 1 - p := by field_simp [ne_of_gt hp0]
    linarith
  · push Not at hap
    have hs_pos : 0 < ‖a‖ := lt_trans hp0 hap
    simp only [not_le.mpr hap, ite_false]
    have hrew : ((p⁻¹ : ℝ) : ℂ) * (((p / ‖a‖ : ℝ) : ℂ) * a) - a =
        (((‖a‖⁻¹ - 1 : ℝ) : ℂ)) * a := by
      have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp0)
      push_cast
      field_simp [hpC]
    rw [hrew, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by rw [sub_nonneg]; exact (one_le_inv₀ hs_pos).mpr ha)]
    have h2 : (‖a‖⁻¹ - 1) * ‖a‖ = 1 - ‖a‖ := by field_simp [ne_of_gt hs_pos]
    linarith

lemma wClip_sub_div_norm_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a : ℂ)
    (ha : ‖a‖ ≤ 1) : ‖wClip p a - ((p⁻¹ : ℝ) : ℂ) * a‖ ≤ (1 - p) / p := by
  have hrew : wClip p a - ((p⁻¹ : ℝ) : ℂ) * a = ((p⁻¹ : ℝ) : ℂ) * (qClip p a - a) := by
    simp only [wClip]
    ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp0)),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hp0))
  simp only [qClip]
  by_cases hap : ‖a‖ ≤ p
  · simp only [hap, ite_true, sub_self, norm_zero]
    linarith
  · push Not at hap
    have hs_pos : 0 < ‖a‖ := lt_trans hp0 hap
    simp only [not_le.mpr hap, ite_false]
    have hq : ((p / ‖a‖ : ℝ) : ℂ) * a - a = (((p / ‖a‖ - 1 : ℝ) : ℂ)) * a := by
      push_cast
      ring
    rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : |p / ‖a‖ - 1| * ‖a‖ = |p - ‖a‖| := by
      calc |p / ‖a‖ - 1| * ‖a‖ = |p / ‖a‖ - 1| * |‖a‖| := by rw [abs_of_pos hs_pos]
        _ = |(p / ‖a‖ - 1) * ‖a‖| := (abs_mul _ _).symm
        _ = |p - ‖a‖| := by congr 1; field_simp [ne_of_gt hs_pos]
    rw [hmul, abs_of_neg (by linarith)]
    linarith

/-- Two externally tangent complex discs of radius `d` centred at `(r ± i d) θ`
have unique common point `r θ`. -/
lemma tangent_discs_unique (r d : ℝ) (θ w : ℂ) (hθ : ‖θ‖ = 1)
    (hplus : ‖w - ((r : ℂ) + Complex.I * (d : ℂ)) * θ‖ ≤ d)
    (hminus : ‖w - ((r : ℂ) - Complex.I * (d : ℂ)) * θ‖ ≤ d) :
    w = (r : ℂ) * θ := by
  have hd0 : 0 ≤ d := le_trans (norm_nonneg _) hplus
  set z : ℂ := w - (r : ℂ) * θ
  set y : ℂ := Complex.I * (d : ℂ) * θ
  have h1 : w - ((r : ℂ) + Complex.I * (d : ℂ)) * θ = z - y := by simp only [z, y]; ring
  have h2 : w - ((r : ℂ) - Complex.I * (d : ℂ)) * θ = z + y := by simp only [z, y]; ring
  rw [h1] at hplus
  rw [h2] at hminus
  have hy : ‖y‖ = d := by
    simp only [y, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hd0, hθ, mul_one]
  have hpar : ‖z + y‖ ^ 2 + ‖z - y‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_add z y, Complex.normSq_sub z y]
    ring
  have hsq1 : ‖z + y‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hminus 2
  have hsq2 : ‖z - y‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hplus 2
  rw [hy] at hpar
  have hz0 : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz0)

/-- Recursion sequence `m_n` of Kania--Lewicki Lemma 5.2. -/
noncomputable def recM : ℕ → ℝ
  | 0 => 1 / 3
  | n + 1 => (Real.sqrt (1 + 8 * recM n) - 1) / 2

/-- Associated thresholds `p_n = (1 + √(1 + 8 m_n)) / 4`. -/
noncomputable def recP (n : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * recM n)) / 4

lemma recM_bounds (n : ℕ) : 0 < recM n ∧ recM n < 1 := by
  induction n with
  | zero =>
    simp only [recM]
    norm_num
  | succ n ih =>
    simp only [recM]
    have h1 : 1 < 1 + 8 * recM n := by linarith [ih.1]
    have h2 : 1 + 8 * recM n < 9 := by linarith [ih.2]
    have hs1 : 1 < Real.sqrt (1 + 8 * recM n) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 8 * recM n) := Real.sqrt_lt_sqrt (by norm_num) h1
    have hs2 : Real.sqrt (1 + 8 * recM n) < 3 := by
      have : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [this]
      exact Real.sqrt_lt_sqrt (by linarith [ih.1]) h2
    constructor <;> linarith

lemma recP_bounds (n : ℕ) : recM n < recP n ∧ recP n < 1 := by
  have hm := recM_bounds n
  simp only [recP]
  have hnonneg : 0 ≤ 1 + 8 * recM n := by linarith [hm.1]
  have hsq : (4 * recM n - 1) ^ 2 < 1 + 8 * recM n := by nlinarith [hm.1, hm.2]
  have hlt1 : 4 * recM n - 1 < Real.sqrt (1 + 8 * recM n) := by
    by_cases h4 : 4 * recM n - 1 ≤ 0
    · exact lt_of_le_of_lt h4 (Real.sqrt_pos.mpr (by linarith [hm.1]))
    · push Not at h4
      rw [← Real.sqrt_sq (le_of_lt h4)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hs2 : Real.sqrt (1 + 8 * recM n) < 3 := by
    have : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [this]
    exact Real.sqrt_lt_sqrt hnonneg (by linarith [hm.2])
  constructor <;> linarith

lemma recP_pos (n : ℕ) : 0 < recP n :=
  lt_trans (recM_bounds n).1 (recP_bounds n).1

lemma recM_succ_eq_two_mul_sub_one (n : ℕ) : recM (n + 1) = 2 * recP n - 1 := by
  simp only [recM, recP]
  ring

lemma recM_succ_eq_div (n : ℕ) : recM (n + 1) = recM n / recP n := by
  have hp := recP_pos n
  rw [eq_div_iff (ne_of_gt hp)]
  simp only [recM, recP]
  have hsq : Real.sqrt (1 + 8 * recM n) ^ 2 = 1 + 8 * recM n :=
    Real.sq_sqrt (by linarith [(recM_bounds n).1])
  nlinarith

lemma recM_strictMono : StrictMono recM := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [recM_succ_eq_div]
  have hm := (recM_bounds n).1
  have hp := recP_bounds n
  rw [lt_div_iff₀ (recP_pos n)]
  nlinarith

lemma recM_tendsto_one : Filter.Tendsto recM Filter.atTop (nhds 1) := by
  have hbdd : BddAbove (Set.range recM) := ⟨1, by rintro _ ⟨n, rfl⟩; exact le_of_lt (recM_bounds n).2⟩
  have ht := tendsto_atTop_ciSup recM_strictMono.monotone hbdd
  set L : ℝ := ⨆ n, recM n
  have hL0 : 0 < L := lt_of_lt_of_le (recM_bounds 0).1 (le_ciSup hbdd 0)
  have hL1 : L ≤ 1 := ciSup_le fun n => le_of_lt (recM_bounds n).2
  have hshift : Filter.Tendsto (fun n => recM (n + 1)) Filter.atTop (nhds L) :=
    ht.comp (Filter.tendsto_add_atTop_nat 1)
  have hrhs : Filter.Tendsto (fun n => (Real.sqrt (1 + 8 * recM n) - 1) / 2)
      Filter.atTop (nhds ((Real.sqrt (1 + 8 * L) - 1) / 2)) := by
    have hc : Continuous (fun x : ℝ => (Real.sqrt (1 + 8 * x) - 1) / 2) := by
      fun_prop
    exact (hc.tendsto L).comp ht
  have heq : L = (Real.sqrt (1 + 8 * L) - 1) / 2 := tendsto_nhds_unique hshift hrhs
  have hsq : Real.sqrt (1 + 8 * L) ^ 2 = 1 + 8 * L := Real.sq_sqrt (by linarith)
  have hL_eq : L = 1 := by nlinarith
  rwa [hL_eq] at ht

lemma prod_recP (n : ℕ) : ∏ k ∈ Finset.range n, recP k = recM 0 / recM n := by
  induction n with
  | zero =>
    simp [recM]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, recM_succ_eq_div]
    have hm : recM n ≠ 0 := ne_of_gt (recM_bounds n).1
    have hp : recP n ≠ 0 := ne_of_gt (recP_pos n)
    field_simp [hm, hp]

lemma prod_recP_tendsto :
    Filter.Tendsto (fun n => ∏ k ∈ Finset.range n, recP k) Filter.atTop (nhds (1 / 3)) := by
  have hrew : (fun n => ∏ k ∈ Finset.range n, recP k) = (fun n => (1 / 3 : ℝ) / recM n) := by
    ext n
    rw [prod_recP, recM]
  rw [hrew]
  have ht : Filter.Tendsto (fun n => (1 / 3 : ℝ) / recM n) Filter.atTop (nhds ((1 / 3 : ℝ) / 1)) :=
    tendsto_const_nhds.div recM_tendsto_one one_ne_zero
  simpa using ht

lemma summable_one_sub_recP : Summable (fun n => 1 - recP n) := by
  refine summable_of_sum_range_le (c := Real.log 3) (fun n => by linarith [(recP_bounds n).2]) ?_
  intro N
  have hterm : ∀ k ∈ Finset.range N, 1 - recP k ≤ -Real.log (recP k) := by
    intro k _
    have hp := recP_pos k
    have hlog := Real.log_le_sub_one_of_pos hp
    linarith
  calc ∑ k ∈ Finset.range N, (1 - recP k)
      ≤ ∑ k ∈ Finset.range N, (-Real.log (recP k)) := Finset.sum_le_sum hterm
    _ = -∑ k ∈ Finset.range N, Real.log (recP k) := by rw [Finset.sum_neg_distrib]
    _ = -Real.log (∏ k ∈ Finset.range N, recP k) := by
        rw [Real.log_prod (fun k _ => ne_of_gt (recP_pos k))]
    _ = -Real.log ((1 / 3 : ℝ) / recM N) := by rw [prod_recP, recM]
    _ = Real.log (3 * recM N) := by
        have hm := (recM_bounds N).1
        rw [Real.log_div (by norm_num) (ne_of_gt hm), Real.log_div one_ne_zero (by norm_num),
          Real.log_one, zero_sub, Real.log_mul (by norm_num) (ne_of_gt hm)]
        ring
    _ ≤ Real.log 3 := by
        have hm := recM_bounds N
        exact Real.log_le_log (by linarith [hm.1]) (by linarith [hm.2])

end MO132610

namespace MO132610

/-- The weak intersection property (WIP) for a family of closed balls in a complex normed space. -/
def HasWIP {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} (a : ι → E) (r : ι → ℝ) : Prop :=
  ∀ f : StrongDual ℂ E, ‖f‖ ≤ 1 →
    (⋂ i, Metric.closedBall (f (a i)) (r i)).Nonempty

/-- The bounded weak intersection property (BWIP): every WIP family of closed balls
with uniformly bounded radii has a common point. -/
def HasBWIP (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (ι : Type) (a : ι → E) (r : ι → ℝ) (R : ℝ),
    0 ≤ R → (∀ i, 0 ≤ r i) → (∀ i, r i ≤ R) →
    HasWIP a r → (⋂ i, Metric.closedBall (a i) (r i)).Nonempty

/-- Coordinate evaluation functional on `ℓ_∞(Γ, ℂ)` has norm at most `1`. -/
noncomputable def ellInftyEval {Γ : Type} (γ : Γ) :
    StrongDual ℂ (lp (fun _ : Γ => ℂ) ⊤) :=
  LinearMap.mkContinuous
    { toFun := fun z => z γ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by
      change ‖z γ‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero z γ)

lemma ellInftyEval_apply {Γ : Type} (γ : Γ) (z : lp (fun _ : Γ => ℂ) ⊤) :
    ellInftyEval γ z = z γ := rfl

lemma ellInftyEval_norm_le_one {Γ : Type} (γ : Γ) :
    ‖ellInftyEval γ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every nonempty WIP family of balls in `ℓ_∞(Γ, ℂ)` has a common point. -/
lemma ellInfty_hasWIP_nonempty {Γ : Type} {ι : Type} [Nonempty ι]
    (a : ι → lp (fun _ : Γ => ℂ) ⊤) (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i)
    (hwip : HasWIP a r) :
    (⋂ i, Metric.closedBall (a i) (r i)).Nonempty := by
  have hcoord : ∀ γ : Γ, ∃ z : ℂ, ∀ i : ι, ‖z - (a i) γ‖ ≤ r i := by
    intro γ
    obtain ⟨z, hz⟩ := hwip (ellInftyEval γ) (ellInftyEval_norm_le_one γ)
    refine ⟨z, fun i => ?_⟩
    have hm := Set.mem_iInter.mp hz i
    rw [Metric.mem_closedBall, dist_eq_norm, ellInftyEval_apply] at hm
    exact hm
  choose z hz using hcoord
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem : Memℓp z ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨‖a i₀‖ + r i₀, ?_⟩
    rintro _ ⟨γ, rfl⟩
    calc ‖z γ‖ = ‖(z γ - (a i₀) γ) + (a i₀) γ‖ := by ring_nf
      _ ≤ ‖z γ - (a i₀) γ‖ + ‖(a i₀) γ‖ := norm_add_le _ _
      _ ≤ r i₀ + ‖a i₀‖ := add_le_add (hz γ i₀) (lp.norm_apply_le_norm ENNReal.top_ne_zero (a i₀) γ)
      _ = ‖a i₀‖ + r i₀ := add_comm _ _
  refine ⟨⟨z, hmem⟩, Set.mem_iInter.mpr fun i => Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  exact lp.norm_le_of_forall_le (hr0 i) fun γ => hz γ i

/-- Canonical isometric embedding of a complex normed space `E` into `ℓ_∞(B_{E^*}, ℂ)`. -/
noncomputable def embedEllInfty (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    E →ₗᵢ[ℂ] lp (fun _ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => ℂ) ⊤ :=
  { toLinearMap :=
      { toFun := fun x =>
          ⟨fun γ => γ.1 x, by
            change Memℓp (fun γ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => γ.1 x) ⊤
            rw [memℓp_infty_iff]
            refine ⟨‖x‖, ?_⟩
            rintro _ ⟨γ, rfl⟩
            calc ‖γ.1 x‖ ≤ ‖γ.1‖ * ‖x‖ := γ.1.le_opNorm x
              _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right γ.2 (norm_nonneg x)
              _ = ‖x‖ := one_mul _⟩
        map_add' := fun x y => by ext γ; exact map_add γ.1 x y
        map_smul' := fun c x => by ext γ; exact map_smul γ.1 c x }
    norm_map' := fun x => by
      apply le_antisymm
      · exact lp.norm_le_of_forall_le (norm_nonneg x) fun γ => by
          calc ‖γ.1 x‖ ≤ ‖γ.1‖ * ‖x‖ := γ.1.le_opNorm x
            _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right γ.2 (norm_nonneg x)
            _ = ‖x‖ := one_mul _
      · by_cases hx : x = 0
        · simp [hx]
        · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
          let γ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} := ⟨g, le_of_eq hg_norm⟩
          let vx : lp (fun _ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => ℂ) ⊤ :=
            ⟨fun f => f.1 x, by
              change Memℓp (fun f : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => f.1 x) ⊤
              rw [memℓp_infty_iff]
              refine ⟨‖x‖, ?_⟩
              rintro _ ⟨f, rfl⟩
              calc ‖f.1 x‖ ≤ ‖f.1‖ * ‖x‖ := f.1.le_opNorm x
                _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right f.2 (norm_nonneg x)
                _ = ‖x‖ := one_mul _⟩
          have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero vx γ
          simpa [vx, γ, hgx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)] using hle }

/-- From `(1 + ε)`-injectivity, `E` admits a projection from `ℓ_∞(B_{E^*}, ℂ)` of norm `≤ 1 + ε`. -/
lemma exists_proj_from_ellInfty (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε)
    (hinj : OMA.S_mo_132610.IsInjectiveWith (1 + ε) E) :
    ∃ P : lp (fun _ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => ℂ) ⊤ →L[ℂ] E,
      (∀ x : E, P (embedEllInfty E x) = x) ∧ ‖P‖ ≤ 1 + ε := by
  let Z := lp (fun _ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => ℂ) ⊤
  let j : E →ₗᵢ[ℂ] Z := embedEllInfty E
  let X : Submodule ℂ Z := LinearMap.range j.toLinearMap
  let eEquiv : E ≃ₗᵢ[ℂ] X := j.equivRange
  let T : X →L[ℂ] E := eEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨P, hP_comp, hP_norm⟩ := hinj Z X T
  refine ⟨P, fun x => ?_, ?_⟩
  · have hmem : j x ∈ X := ⟨x, rfl⟩
    have hcomp := DFunLike.congr_fun hP_comp ⟨j x, hmem⟩
    have hsymm : eEquiv.symm ⟨j x, hmem⟩ = x := by
      have : (⟨j x, hmem⟩ : X) = eEquiv x := rfl
      rw [this, eEquiv.symm_apply_apply]
    simpa [T, j, hsymm] using hcomp
  · have hT_le : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      have hnorm : ‖T y‖ = ‖y‖ := eEquiv.symm.norm_map y
      linarith
    have hpos : 0 ≤ 1 + ε := by linarith
    calc ‖P‖ ≤ (1 + ε) * ‖T‖ := hP_norm
      _ ≤ (1 + ε) * 1 := mul_le_mul_of_nonneg_left hT_le hpos
      _ = 1 + ε := mul_one _

/-- Pushing forward a WIP family through a linear isometry preserves WIP. -/
lemma hasWIP_comp_isometry {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (j : E →ₗᵢ[ℂ] Z)
    {ι : Type} (a : ι → E) (r : ι → ℝ) (hwip : HasWIP a r) :
    HasWIP (fun i => j (a i)) r := by
  intro g hg
  let f : StrongDual ℂ E := g.comp j.toContinuousLinearMap
  have hf : ‖f‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    calc ‖g (j x)‖ ≤ ‖g‖ * ‖j x‖ := g.le_opNorm (j x)
      _ = ‖g‖ * ‖x‖ := by rw [j.norm_map]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
  exact hwip f hf

/-- Auxiliary step-state for the Cauchy iteration proving Theorem 3.2 (BWIP). -/
structure BWIPState {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} (a : ι → E) (r : ι → ℝ) (δ ρ : ℕ → ℝ) (n : ℕ) where
  pts : Fin n → E
  wip : HasWIP (Sum.elim pts a) (Sum.elim (fun k : Fin n => ρ k.1) r)
  step_dist : ∀ (k : ℕ) (hk : k + 1 < n),
    ‖pts ⟨k + 1, hk⟩ - pts ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤ (1 + δ (k + 1)) * ρ k
  orig_dist : ∀ (k : Fin n) (i : ι), ‖pts k - a i‖ ≤ (1 + δ k.1) * r i

/-- Every complex `(1+)`-injective Banach space has the bounded weak intersection property
(Kania--Lewicki Theorem 3.2 applied to `Z = ℓ_∞(B_{E^*}, ℂ)`). -/
theorem bwip_of_one_plus_injective (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    (hinj : ∀ ε : ℝ, 0 < ε → OMA.S_mo_132610.IsInjectiveWith (1 + ε) E) :
    HasBWIP E := by
  intro ι a r R hR hr0 hrR hwip
  by_cases hι : IsEmpty ι
  · exact ⟨0, Set.mem_iInter.mpr fun i => (hι.false i).elim⟩
  rw [not_isEmpty_iff] at hι
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hrR' : ∀ i, r i ≤ R' := fun i => le_trans (hrR i) (le_max_left R 1)
  let δ : ℕ → ℝ := fun n => (1 / 4 : ℝ) ^ (n + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n => pow_pos (by norm_num) _
  have hδ_le_one : ∀ n, δ n ≤ 1 := fun n =>
    pow_le_one₀ (by norm_num) (by norm_num)
  let ρ : ℕ → ℝ := fun n => R' * Real.sqrt (2 * δ n + (δ n) ^ 2)
  have hρ_nonneg : ∀ n, 0 ≤ ρ n := fun n =>
    mul_nonneg (le_of_lt hR'_pos) (Real.sqrt_nonneg _)
  have hρ_le_halfpow : ∀ n, ρ n ≤ R' * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR'_pos)
    have hsq : 2 * δ n + (δ n) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
      have h1 : (δ n) ^ 2 ≤ δ n := by nlinarith [hδ_pos n, hδ_le_one n]
      have h2 : 2 * δ n + (δ n) ^ 2 ≤ 4 * δ n := by linarith [hδ_pos n]
      have h4 : 4 * δ n = ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
        simp only [δ]
        have hsq_half : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) ^ (n + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [hsq_half, pow_succ']
        ring
      linarith
    calc Real.sqrt (2 * δ n + (δ n) ^ 2)
        ≤ Real.sqrt (((1 / 2 : ℝ) ^ (n + 1)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 2 : ℝ) ^ (n + 1) := Real.sqrt_sq (by positivity)
  have hρ_le_R' : ∀ n, ρ n ≤ R' := by
    intro n
    calc ρ n ≤ R' * (1 / 2 : ℝ) ^ (n + 1) := hρ_le_halfpow n
      _ ≤ R' * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (le_of_lt hR'_pos)
      _ = R' := mul_one _
  have hproj : ∀ n : ℕ, ∃ P : lp (fun _ : {f : StrongDual ℂ E // ‖f‖ ≤ 1} => ℂ) ⊤ →L[ℂ] E,
      (∀ x : E, P (embedEllInfty E x) = x) ∧ ‖P‖ ≤ 1 + δ n :=
    fun n => exists_proj_from_ellInfty E (hδ_pos n) (hinj (δ n) (hδ_pos n))
  choose P hP_fix hP_norm using hproj
  let j := embedEllInfty E
  let init : BWIPState a r δ ρ 0 :=
    { pts := Fin.elim0
      wip := fun f hf => by
        obtain ⟨z, hz⟩ := hwip f hf
        refine ⟨z, Set.mem_iInter.mpr ?_⟩
        rintro (k | i)
        · exact k.elim0
        · exact Set.mem_iInter.mp hz i
      step_dist := fun _ hk => (Nat.not_lt_zero _ hk).elim
      orig_dist := fun k => k.elim0 }
  let step : ∀ (n : ℕ) (st : BWIPState a r δ ρ n),
      { s : BWIPState a r δ ρ (n + 1) //
        ∀ k : Fin n, s.pts ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = st.pts k } := by
    intro n st
    have hwipZ : HasWIP (fun idx => j (Sum.elim st.pts a idx))
        (Sum.elim (fun k : Fin n => ρ k.1) r) :=
      hasWIP_comp_isometry j _ _ st.wip
    have hr0_ext : ∀ idx : Fin n ⊕ ι, 0 ≤ Sum.elim (fun k : Fin n => ρ k.1) r idx := by
      rintro (k | i)
      · exact hρ_nonneg k.1
      · exact hr0 i
    have hrR'_ext : ∀ idx : Fin n ⊕ ι, Sum.elim (fun k : Fin n => ρ k.1) r idx ≤ R' := by
      rintro (k | i)
      · exact hρ_le_R' k.1
      · exact hrR' i
    have _ : Nonempty (Fin n ⊕ ι) := ⟨Sum.inr (Classical.arbitrary ι)⟩
    have hzn_ex := ellInfty_hasWIP_nonempty _ _ hr0_ext hwipZ
    let zn := hzn_ex.choose
    have hzn := hzn_ex.choose_spec
    let pn : E := P n zn
    let pts' : Fin (n + 1) → E := fun k => if hk : k.1 < n then st.pts ⟨k.1, hk⟩ else pn
    have hpts'_cast : ∀ k : Fin n, pts' ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = st.pts k := fun k => by
      simp only [pts', k.2, dif_pos]
    have hpts'_last : pts' ⟨n, Nat.lt_succ_self n⟩ = pn := by
      simp only [pts', lt_irrefl, dif_neg, not_false_eq_true]
    have hpn_dist : ∀ idx : Fin n ⊕ ι,
        ‖pn - Sum.elim st.pts a idx‖ ≤
          (1 + δ n) * Sum.elim (fun k : Fin n => ρ k.1) r idx := by
      intro idx
      have hz_idx : ‖zn - j (Sum.elim st.pts a idx)‖ ≤ Sum.elim (fun k : Fin n => ρ k.1) r idx := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hzn idx
      calc ‖pn - Sum.elim st.pts a idx‖
          = ‖P n (zn - j (Sum.elim st.pts a idx))‖ := by
              rw [map_sub, hP_fix n]
        _ ≤ ‖P n‖ * ‖zn - j (Sum.elim st.pts a idx)‖ := (P n).le_opNorm _
        _ ≤ (1 + δ n) * Sum.elim (fun k : Fin n => ρ k.1) r idx :=
            mul_le_mul (hP_norm n) hz_idx (norm_nonneg _) (by linarith [hδ_pos n])
    have hwip' : HasWIP (Sum.elim pts' a) (Sum.elim (fun k : Fin (n + 1) => ρ k.1) r) := by
      intro f hf
      have hA_ne := st.wip f hf
      have hz_f : ∀ idx : Fin n ⊕ ι,
          f pn ∈ Metric.closedBall (f (Sum.elim st.pts a idx))
            (Sum.elim (fun k : Fin n => ρ k.1) r idx + δ n * R') := by
        intro idx
        rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
        have hd := hpn_dist idx
        have hr_le := hrR'_ext idx
        calc ‖f (pn - Sum.elim st.pts a idx)‖
            ≤ ‖f‖ * ‖pn - Sum.elim st.pts a idx‖ := f.le_opNorm _
          _ ≤ 1 * ‖pn - Sum.elim st.pts a idx‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
          _ = ‖pn - Sum.elim st.pts a idx‖ := one_mul _
          _ ≤ (1 + δ n) * Sum.elim (fun k : Fin n => ρ k.1) r idx := hd
          _ ≤ Sum.elim (fun k : Fin n => ρ k.1) r idx + δ n * R' := by
              nlinarith [hδ_pos n]
      obtain ⟨qf, hqfA, hqf_dist⟩ := disc_stability
        (fun idx => f (Sum.elim st.pts a idx))
        (Sum.elim (fun k : Fin n => ρ k.1) r)
        R' (δ n * R') (le_of_lt hR'_pos) (mul_nonneg (le_of_lt (hδ_pos n)) (le_of_lt hR'_pos))
        hr0_ext hrR'_ext hA_ne (f pn) hz_f
      have hsqrt_eq : Real.sqrt (2 * R' * (δ n * R') + (δ n * R') ^ 2) = ρ n := by
        simp only [ρ]
        have hfac : 2 * R' * (δ n * R') + (δ n * R') ^ 2 = R' ^ 2 * (2 * δ n + (δ n) ^ 2) := by
          ring
        rw [hfac, Real.sqrt_mul (sq_nonneg R'), Real.sqrt_sq (le_of_lt hR'_pos)]
      rw [hsqrt_eq] at hqf_dist
      refine ⟨qf, Set.mem_iInter.mpr ?_⟩
      rintro (k | i)
      · by_cases hk : k.1 < n
        · have hk' : k = ⟨k.1, Nat.lt_succ_of_lt hk⟩ := by ext; rfl
          rw [hk', Sum.elim_inl, hpts'_cast ⟨k.1, hk⟩]
          exact Set.mem_iInter.mp hqfA (Sum.inl ⟨k.1, hk⟩)
        · have hkn : k.1 = n := by omega
          have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := by ext; exact hkn
          rw [hk', Sum.elim_inl, hpts'_last]
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          exact hqf_dist
      · exact Set.mem_iInter.mp hqfA (Sum.inr i)
    refine ⟨{
      pts := pts'
      wip := hwip'
      step_dist := fun k hk => by
        by_cases hkn : k + 1 < n
        · rw [hpts'_cast ⟨k + 1, hkn⟩, hpts'_cast ⟨k, Nat.lt_of_succ_lt hkn⟩]
          exact st.step_dist k hkn
        · have heq : k + 1 = n := by omega
          have hk_lt : k < n := by omega
          have h1 : (⟨k + 1, hk⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by ext; exact heq
          rw [h1, hpts'_last, hpts'_cast ⟨k, hk_lt⟩, heq]
          simpa using hpn_dist (Sum.inl ⟨k, hk_lt⟩)
      orig_dist := fun k i => by
        by_cases hk : k.1 < n
        · have hk' : k = ⟨k.1, Nat.lt_succ_of_lt hk⟩ := by ext; rfl
          rw [hk', hpts'_cast ⟨k.1, hk⟩]
          exact st.orig_dist ⟨k.1, hk⟩ i
        · have hkn : k.1 = n := by omega
          have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := by ext; exact hkn
          rw [hk', hpts'_last]
          simpa using hpn_dist (Sum.inr i)
    }, hpts'_cast⟩
  let build : (n : ℕ) → BWIPState a r δ ρ n :=
    Nat.rec init (fun n st => (step n st).1)
  have hbuild_agree : ∀ (n m : ℕ) (k : Fin n) (hnm : n ≤ m),
      (build m).pts ⟨k.1, lt_of_lt_of_le k.2 hnm⟩ = (build n).pts k := by
    intro n m k hnm
    induction m with
    | zero =>
      have : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst this
      exact k.elim0
    | succ m ih =>
      by_cases hle : n ≤ m
      · calc (build (m + 1)).pts ⟨k.1, lt_of_lt_of_le k.2 hnm⟩
            = (build m).pts ⟨k.1, lt_of_lt_of_le k.2 hle⟩ :=
              (step m (build m)).2 ⟨k.1, lt_of_lt_of_le k.2 hle⟩
          _ = (build n).pts k := ih hle
      · have heq : n = m + 1 := by omega
        subst heq
        rfl
  let pSeq : ℕ → E := fun k => (build (k + 1)).pts ⟨k, Nat.lt_succ_self k⟩
  have hpSeq_step : ∀ k : ℕ, ‖pSeq (k + 1) - pSeq k‖ ≤ (1 + δ (k + 1)) * ρ k := by
    intro k
    have hprev : pSeq k = (build (k + 2)).pts ⟨k, by omega⟩ :=
      (hbuild_agree (k + 1) (k + 2) ⟨k, Nat.lt_succ_self k⟩ (Nat.le_succ _)).symm
    rw [hprev]
    exact (build (k + 2)).step_dist k (Nat.lt_succ_self (k + 1))
  have hpSeq_orig : ∀ k : ℕ, ∀ i : ι, ‖pSeq k - a i‖ ≤ (1 + δ k) * r i := fun k i =>
    (build (k + 1)).orig_dist ⟨k, Nat.lt_succ_self k⟩ i
  have hdist_geom : ∀ k : ℕ, dist (pSeq k) (pSeq (k + 1)) ≤ (R' * (1 / 2 : ℝ) ^ k) := by
    intro k
    rw [dist_comm, dist_eq_norm]
    calc ‖pSeq (k + 1) - pSeq k‖
        ≤ (1 + δ (k + 1)) * ρ k := hpSeq_step k
      _ ≤ 2 * (R' * (1 / 2 : ℝ) ^ (k + 1)) :=
          mul_le_mul (by linarith [hδ_le_one (k + 1)]) (hρ_le_halfpow k) (hρ_nonneg k) (by norm_num)
      _ = R' * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
  have hcauchy : CauchySeq pSeq :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) R' (by norm_num) fun k => hdist_geom k
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, Set.mem_iInter.mpr fun i => Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  have hlim_lhs : Filter.Tendsto (fun k => ‖pSeq k - a i‖) Filter.atTop (nhds ‖p - a i‖) :=
    (hp_lim.sub tendsto_const_nhds).norm
  have hlim_δ : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hpow.comp (Filter.tendsto_add_atTop_nat 2)
  have hlim_rhs : Filter.Tendsto (fun k => (1 + δ k) * r i) Filter.atTop (nhds (r i)) := by
    have h1 : Filter.Tendsto (fun k => (1 + δ k) * r i) Filter.atTop (nhds ((1 + 0) * r i)) :=
      (tendsto_const_nhds.add hlim_δ).mul tendsto_const_nhds
    simpa using h1
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun k => hpSeq_orig k i)

end MO132610

namespace MO132610

section WeakDualTools

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluation map from `WeakDual ℂ E` to `E → ℂ` as an `ℝ`-linear map. -/
noncomputable def weakDualToPiR (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    WeakDual ℂ E →ₗ[ℝ] (E → ℂ) where
  toFun g x := g x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weak-* topology on `WeakDual ℂ E` is locally convex over `ℝ`. -/
lemma locallyConvexSpace_weakDual (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    LocallyConvexSpace ℝ (WeakDual ℂ E) :=
  LocallyConvexSpace.induced (weakDualToPiR E)

/-- The product weak-* topology on `(WeakDual ℂ E)^3` is locally convex over `ℝ`. -/
lemma locallyConvexSpace_weakDual_triple (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    LocallyConvexSpace ℝ (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) := by
  let f : (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) →ₗ[ℝ]
      ((E → ℂ) × (E → ℂ) × (E → ℂ)) :=
    { toFun := fun p => (weakDualToPiR E p.1, weakDualToPiR E p.2.1, weakDualToPiR E p.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htop : (inferInstance : TopologicalSpace (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E)) =
      TopologicalSpace.induced f inferInstance := by
    have hp1 : (inferInstance : TopologicalSpace (WeakDual ℂ E × WeakDual ℂ E)) =
        TopologicalSpace.induced (Prod.map (weakDualToPiR E) (weakDualToPiR E)) inferInstance :=
      prod_induced_induced _ _
    calc @instTopologicalSpaceProd _ _ inferInstance inferInstance
        = @instTopologicalSpaceProd _ _
            (TopologicalSpace.induced (weakDualToPiR E) inferInstance)
            (TopologicalSpace.induced (Prod.map (weakDualToPiR E) (weakDualToPiR E)) inferInstance) := by
          rw [← hp1]; rfl
      _ = TopologicalSpace.induced f inferInstance := prod_induced_induced _ _
  have hloc := LocallyConvexSpace.induced f
  convert hloc

/-- The unit ball in `WeakDual ℂ E`. -/
def weakDualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Set (WeakDual ℂ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1

lemma isCompact_weakDualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsCompact (weakDualBall E) :=
  WeakDual.isCompact_closedBall 0 1

lemma mem_weakDualBall_iff {g : WeakDual ℂ E} :
    g ∈ weakDualBall E ↔ ‖WeakDual.toStrongDual g‖ ≤ 1 := by
  simp [weakDualBall, Metric.mem_closedBall, dist_zero_right]

lemma toStrongDual_smul_real (a : ℝ) (g : WeakDual ℂ E) :
    WeakDual.toStrongDual (a • g) = a • WeakDual.toStrongDual g := rfl

lemma toStrongDual_symm_smul_real (a : ℝ) (g : StrongDual ℂ E) :
    WeakDual.toStrongDual.symm (a • g) = a • WeakDual.toStrongDual.symm g := rfl

lemma convex_weakDualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Convex ℝ (weakDualBall E) := by
  intro x hx y hy a b ha hb hab
  rw [mem_weakDualBall_iff, map_add, toStrongDual_smul_real, toStrongDual_smul_real]
  have hx' : ‖WeakDual.toStrongDual x‖ ≤ 1 := mem_weakDualBall_iff.mp hx
  have hy' : ‖WeakDual.toStrongDual y‖ ≤ 1 := mem_weakDualBall_iff.mp hy
  calc ‖a • WeakDual.toStrongDual x + b • WeakDual.toStrongDual y‖
      ≤ ‖a • WeakDual.toStrongDual x‖ + ‖b • WeakDual.toStrongDual y‖ := norm_add_le _ _
    _ = a * ‖WeakDual.toStrongDual x‖ + b * ‖WeakDual.toStrongDual y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
        (mul_le_mul_of_nonneg_left hy' hb)
    _ = 1 := by linarith

lemma extremePoints_weakDualBall_iff {e : StrongDual ℂ E} :
    WeakDual.toStrongDual.symm e ∈ Set.extremePoints ℝ (weakDualBall E) ↔
      e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1) := by
  rw [mem_extremePoints_iff_left, mem_extremePoints_iff_left]
  constructor
  · intro he
    refine ⟨by simpa [weakDualBall] using he.1, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hseg
    have hmem : WeakDual.toStrongDual.symm e ∈
        openSegment ℝ (WeakDual.toStrongDual.symm x₁) (WeakDual.toStrongDual.symm x₂) := by
      rcases hseg with ⟨a, b, ha, hb, hab, hsum⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← toStrongDual_symm_smul_real, ← toStrongDual_symm_smul_real, ← map_add, hsum]
    have hx₁' : WeakDual.toStrongDual.symm x₁ ∈ weakDualBall E := by
      simpa [weakDualBall] using hx₁
    have hx₂' : WeakDual.toStrongDual.symm x₂ ∈ weakDualBall E := by
      simpa [weakDualBall] using hx₂
    have hres := he.2 (WeakDual.toStrongDual.symm x₁) hx₁' (WeakDual.toStrongDual.symm x₂) hx₂' hmem
    simpa using congr_arg WeakDual.toStrongDual hres
  · intro he
    refine ⟨by simpa [weakDualBall] using he.1, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hseg
    have hmem : e ∈ openSegment ℝ (WeakDual.toStrongDual x₁) (WeakDual.toStrongDual x₂) := by
      rcases hseg with ⟨a, b, ha, hb, hab, hsum⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have h := congr_arg WeakDual.toStrongDual hsum
      simpa [map_add, toStrongDual_smul_real] using h
    have hx₁' : WeakDual.toStrongDual x₁ ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := hx₁
    have hx₂' : WeakDual.toStrongDual x₂ ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := hx₂
    have hres := he.2 (WeakDual.toStrongDual x₁) hx₁' (WeakDual.toStrongDual x₂) hx₂' hmem
    exact WeakDual.toStrongDual.injective (by simpa using hres)

/-- Every continuous `ℝ`-linear functional on `WeakDual ℂ E` is evaluation of the real part
at some `x : E`. -/
lemma weakDual_continuous_linear_eq_re_eval (φ : WeakDual ℂ E →L[ℝ] ℝ) :
    ∃ x : E, ∀ g : WeakDual ℂ E, φ g = (g x).re := by
  classical
  have hcont : ContinuousAt φ 0 := φ.continuous.continuousAt
  have hmem : φ ⁻¹' Metric.ball (0 : ℝ) 1 ∈ nhds (0 : WeakDual ℂ E) := by
    apply hcont.preimage_mem_nhds
    simpa [map_zero] using Metric.ball_mem_nhds (0 : ℝ) one_pos
  have htop_nhds : nhds (0 : WeakDual ℂ E) = Filter.comap (weakDualToPiR E) (nhds 0) := by
    change nhds (0 : WeakDual ℂ E) = Filter.comap (weakDualToPiR E) (nhds (weakDualToPiR E 0))
    exact nhds_induced _ _
  rw [htop_nhds, Filter.mem_comap] at hmem
  rcases hmem with ⟨V, hV, hVsub⟩
  rw [nhds_pi, Filter.mem_pi'] at hV
  rcases hV with ⟨s, t, ht, htsub⟩
  have hker : ∀ g : WeakDual ℂ E, (∀ x ∈ s, g x = 0) → φ g = 0 := by
    intro g hg
    by_contra hne
    have habs : 0 < |φ g| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |φ g|)
    let c : ℝ := (n : ℝ)
    have hcg : (c • g) ∈ φ ⁻¹' Metric.ball (0 : ℝ) 1 := by
      apply hVsub
      apply htsub
      intro x hx
      change (c • g) x ∈ t x
      have h0 : (c • g) x = 0 := by
        change c • g x = 0
        rw [hg x hx, smul_zero]
      rw [h0]
      exact mem_of_mem_nhds (ht x)
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      map_smul, smul_eq_mul, abs_mul] at hcg
    have hc_abs : |c| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)
    rw [hc_abs] at hcg
    have hlt : 1 < (n : ℝ) * |φ g| := by rwa [div_lt_iff₀ habs] at hn
    linarith
  let T : WeakDual ℂ E →ₗ[ℝ] (s → ℂ) :=
    { toFun := fun g x => g x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_le : LinearMap.ker T ≤ LinearMap.ker φ.toLinearMap := by
    intro g hg
    rw [LinearMap.mem_ker] at hg ⊢
    apply hker g
    intro x hx
    exact congr_fun hg ⟨x, hx⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range T)
  let proj : (s → ℂ) →ₗ[ℝ] LinearMap.range T := Submodule.projectionOnto _ W hW
  let liftRange : LinearMap.range T →ₗ[ℝ] ℝ :=
    { toFun := fun y => φ y.2.choose
      map_add' := fun y₁ y₂ => by
        have hdiff : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ LinearMap.ker T := by
          rw [LinearMap.mem_ker, map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec,
            (y₁ + y₂).2.choose_spec]
          simp [Submodule.coe_add]
        have hφ := hker_le hdiff
        rw [LinearMap.mem_ker, map_sub, map_add] at hφ
        change φ (y₁ + y₂).2.choose - (φ y₁.2.choose + φ y₂.2.choose) = 0 at hφ
        linarith
      map_smul' := fun r y => by
        have hdiff : (r • y).2.choose - r • y.2.choose ∈ LinearMap.ker T := by
          rw [LinearMap.mem_ker, map_sub, map_smul, y.2.choose_spec, (r • y).2.choose_spec]
          simp
        have hφ := hker_le hdiff
        rw [LinearMap.mem_ker, map_sub, map_smul] at hφ
        change φ (r • y).2.choose - r * φ y.2.choose = 0 at hφ
        change φ (r • y).2.choose = r * φ y.2.choose
        linarith }
  let ψ : (s → ℂ) →ₗ[ℝ] ℝ := liftRange.comp proj
  have hφ_eq : ∀ g : WeakDual ℂ E, φ g = ψ (T g) := by
    intro g
    have hproj : proj (T g) = ⟨T g, ⟨g, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨T g, ⟨g, rfl⟩⟩
    change φ g = liftRange (proj (T g))
    rw [hproj]
    have hdiff : (⟨T g, ⟨g, rfl⟩⟩ : LinearMap.range T).2.choose - g ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, (⟨T g, ⟨g, rfl⟩⟩ : LinearMap.range T).2.choose_spec, sub_self]
    have hφ := hker_le hdiff
    rw [LinearMap.mem_ker, map_sub] at hφ
    change φ (⟨T g, ⟨g, rfl⟩⟩ : LinearMap.range T).2.choose - φ g = 0 at hφ
    change φ g = φ (⟨T g, ⟨g, rfl⟩⟩ : LinearMap.range T).2.choose
    linarith
  let c : s → ℂ := fun y =>
    ⟨ψ (Pi.single (M := fun _ : s => ℂ) y (1 : ℂ)),
     -ψ (Pi.single (M := fun _ : s => ℂ) y Complex.I)⟩
  refine ⟨∑ y : s, c y • y.1, fun g => ?_⟩
  rw [hφ_eq g, map_sum]
  have hdecomp : T g = ∑ y : s,
      ((g y.1).re • Pi.single (M := fun _ : s => ℂ) y (1 : ℂ) +
       (g y.1).im • Pi.single (M := fun _ : s => ℂ) y Complex.I) := by
    ext z
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Complex.real_smul, mul_one]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (Complex.re_add_im (g z.1)).symm
  rw [hdecomp, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_smul, smul_eq_mul]
  simp only [c, Complex.mul_re]
  ring

/-- Every continuous `ℝ`-linear functional on `(WeakDual ℂ E)^3` is evaluation of the real part
against some triple `(a₁, a₂, a₃) : E × E × E`. -/
lemma weakDual_triple_continuous_linear_eq_re_eval
    (φ : (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) →L[ℝ] ℝ) :
    ∃ a₁ a₂ a₃ : E, ∀ g₁ g₂ g₃ : WeakDual ℂ E,
      φ (g₁, g₂, g₃) = (g₁ a₁ + g₂ a₂ + g₃ a₃).re := by
  let φ₁ : WeakDual ℂ E →L[ℝ] ℝ :=
    φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℂ E) (WeakDual ℂ E × WeakDual ℂ E))
  let φ₂ : WeakDual ℂ E →L[ℝ] ℝ :=
    φ.comp ((ContinuousLinearMap.inr ℝ (WeakDual ℂ E) (WeakDual ℂ E × WeakDual ℂ E)).comp
      (ContinuousLinearMap.inl ℝ (WeakDual ℂ E) (WeakDual ℂ E)))
  let φ₃ : WeakDual ℂ E →L[ℝ] ℝ :=
    φ.comp ((ContinuousLinearMap.inr ℝ (WeakDual ℂ E) (WeakDual ℂ E × WeakDual ℂ E)).comp
      (ContinuousLinearMap.inr ℝ (WeakDual ℂ E) (WeakDual ℂ E)))
  obtain ⟨a₁, ha₁⟩ := weakDual_continuous_linear_eq_re_eval φ₁
  obtain ⟨a₂, ha₂⟩ := weakDual_continuous_linear_eq_re_eval φ₂
  obtain ⟨a₃, ha₃⟩ := weakDual_continuous_linear_eq_re_eval φ₃
  refine ⟨a₁, a₂, a₃, fun g₁ g₂ g₃ => ?_⟩
  have hsplit : (g₁, g₂, g₃) = ((g₁, (0, 0)) + ((0, (g₂, 0)) + (0, (0, g₃))) :
      WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) := by
    ext <;> simp
  rw [hsplit, map_add, map_add]
  have h1 : φ (g₁, (0, 0)) = (g₁ a₁).re := ha₁ g₁
  have h2 : φ (0, (g₂, 0)) = (g₂ a₂).re := ha₂ g₂
  have h3 : φ (0, (0, g₃)) = (g₃ a₃).re := ha₃ g₃
  rw [h1, h2, h3]
  simp only [Complex.add_re]
  ring

/-- Extreme points of the dual unit ball form a norming set (Krein--Milman). -/
lemma norm_le_of_extreme_dual {x : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1), ‖e x‖ ≤ C) :
    ‖x‖ ≤ C := by
  by_cases hx : x = 0
  · simpa [hx] using hC
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  let gw : WeakDual ℂ E := WeakDual.toStrongDual.symm g
  have hgw_mem : gw ∈ weakDualBall E := by
    rw [mem_weakDualBall_iff]
    simpa [gw] using le_of_eq hg_norm
  have hKM : closure (convexHull ℝ (Set.extremePoints ℝ (weakDualBall E))) = weakDualBall E :=
    @closure_convexHull_extremePoints (WeakDual ℂ E) _ _ _ _ _ _
      (locallyConvexSpace_weakDual E) (weakDualBall E)
      (isCompact_weakDualBall E) (convex_weakDualBall E)
  rw [← hKM] at hgw_mem
  let S : Set (WeakDual ℂ E) := {f : WeakDual ℂ E | ‖f x‖ ≤ C}
  have hS_closed : IsClosed S :=
    isClosed_le (WeakDual.eval_continuous x).norm continuous_const
  have hS_conv : Convex ℝ S := by
    intro f₁ hf₁ f₂ hf₂ a b ha hb hab
    change ‖(a • f₁ + b • f₂) x‖ ≤ C
    calc ‖a • f₁ x + b • f₂ x‖
        ≤ ‖a • f₁ x‖ + ‖b • f₂ x‖ := norm_add_le _ _
      _ = a * ‖f₁ x‖ + b * ‖f₂ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left hf₁ ha)
          (mul_le_mul_of_nonneg_left hf₂ hb)
      _ = C := by nlinarith
  have hext_sub : Set.extremePoints ℝ (weakDualBall E) ⊆ S := by
    intro f hf
    have hf' : WeakDual.toStrongDual f ∈
        Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1) := by
      rw [← extremePoints_weakDualBall_iff]
      simpa using hf
    exact h (WeakDual.toStrongDual f) hf'
  have hclos_sub : closure (convexHull ℝ (Set.extremePoints ℝ (weakDualBall E))) ⊆ S :=
    closure_minimal (convexHull_min hext_sub hS_conv) hS_closed
  have hgw_S : ‖gw x‖ ≤ C := hclos_sub hgw_mem
  have hgx_norm : ‖gw x‖ = ‖x‖ := by
    change ‖g x‖ = ‖x‖
    rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
  linarith

lemma exists_extreme_dual_ne_zero {x : E} (hx : x ≠ 0) :
    ∃ e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1), e x ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ‖x‖ ≤ 0 := norm_le_of_extreme_dual le_rfl fun e he => by simp [hall e he]
  exact hx (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg x)))

/-- In a nontrivial complex normed space, every extreme point of the closed dual unit ball
has norm `1`. -/
lemma norm_eq_one_of_mem_extremePoints_closedBall [Nontrivial E]
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1)) :
    ‖e‖ = 1 := by
  have hle : ‖e‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using he.1
  by_contra hne
  have hlt : ‖e‖ < 1 := lt_of_le_of_ne hle hne
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, hg_norm, _⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  set r : ℝ := 1 - ‖e‖
  have hr : 0 < r := sub_pos.mpr hlt
  have hplus : e + (r : ℂ) • g ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖e + (r : ℂ) • g‖ ≤ ‖e‖ + ‖(r : ℂ) • g‖ := norm_add_le _ _
      _ = ‖e‖ + r * ‖g‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
      _ = 1 := by rw [hg_norm]; ring
  have hminus : e - (r : ℂ) • g ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖e - (r : ℂ) • g‖ ≤ ‖e‖ + ‖(r : ℂ) • g‖ := norm_sub_le _ _
      _ = ‖e‖ + r * ‖g‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
      _ = 1 := by rw [hg_norm]; ring
  have hseg : e ∈ openSegment ℝ (e + (r : ℂ) • g) (e - (r : ℂ) • g) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add, smul_sub]
    ext y
    simp only [add_apply, sub_apply, smul_apply, Complex.real_smul]
    push_cast
    ring
  have heq : e + (r : ℂ) • g = e := (mem_extremePoints_iff_left.mp he).2 _ hplus _ hminus hseg
  have hzero : (r : ℂ) • g = 0 := by
    have := sub_eq_zero.mpr heq
    simpa using this
  have hnorm0 : ‖(r : ℂ) • g‖ = 0 := by rw [hzero, norm_zero]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr), hg_norm, mul_one] at hnorm0
  linarith

/-- Helper: convex hull of finitely many nonempty compact convex sets in a real TVS is compact. -/
lemma isCompact_convexHull_iUnion_finset {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {ι : Type*} [Fintype ι] [Nonempty ι] (K : ι → Set V)
    (hcomp : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i))
    (hne : ∀ i, (K i).Nonempty) :
    IsCompact (convexHull ℝ (⋃ i, K i)) := by
  let Δ : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
      have : {w : ι → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w : ι → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : ι → ℝ | ∑ i, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2]
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let P : Set (ι → V) := Set.pi Set.univ K
  have hP_comp : IsCompact P := isCompact_univ_pi hcomp
  let Φ : (ι → ℝ) × (ι → V) → V := fun p => ∑ i, p.1 i • p.2 i
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : convexHull ℝ (⋃ i, K i) = Φ '' (Δ ×ˢ P) := by
    apply le_antisymm
    · refine convexHull_min ?_ ?_
      · rintro v ⟨_, ⟨i₀, rfl⟩, hv⟩
        classical
        let f : ι → V := fun i => if _ : i = i₀ then v else (hne i).choose
        refine ⟨(Pi.single i₀ (1 : ℝ), f), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
        · by_cases hi : i = i₀ <;> simp [hi]
        · simp
        · by_cases hi : i = i₀
          · subst hi; simpa [f] using hv
          · simp [f, hi, (hne i).choose_spec]
        · simp [Φ, f]
      · rintro _ ⟨⟨w₁, f₁⟩, ⟨hw₁, hf₁⟩, rfl⟩ _ ⟨⟨w₂, f₂⟩, ⟨hw₂, hf₂⟩, rfl⟩ a b ha hb hab
        let w : ι → ℝ := fun i => a * w₁ i + b * w₂ i
        let f : ι → V := fun i =>
          if _ : w i = 0 then (hne i).choose
          else ((a * w₁ i) / w i) • f₁ i + ((b * w₂ i) / w i) • f₂ i
        have hw_mem : w ∈ Δ := by
          refine ⟨fun i => by nlinarith [hw₁.1 i, hw₂.1 i], ?_⟩
          simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2, hw₂.2]
          linarith
        have hf_mem : f ∈ P := by
          intro i _
          by_cases hwi : w i = 0
          · simp [f, hwi, (hne i).choose_spec]
          · simp only [f, hwi, dif_neg, not_false_eq_true]
            have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_mem.1 i) (Ne.symm hwi)
            refine hconv i (hf₁ i trivial) (hf₂ i trivial)
              (div_nonneg (mul_nonneg ha (hw₁.1 i)) (le_of_lt hwi_pos))
              (div_nonneg (mul_nonneg hb (hw₂.1 i)) (le_of_lt hwi_pos)) ?_
            rw [← add_div, div_self hwi]
        refine ⟨(w, f), ⟨hw_mem, hf_mem⟩, ?_⟩
        simp only [Φ, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hwi : w i = 0
        · have h1 : a * w₁ i = 0 := by nlinarith [hw₁.1 i, hw₂.1 i]
          have h2 : b * w₂ i = 0 := by nlinarith [hw₁.1 i, hw₂.1 i]
          simp [hwi, smul_smul, h1, h2]
        · simp only [f, hwi, dif_neg, not_false_eq_true, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hwi, mul_div_cancel₀ _ hwi]
    · rintro _ ⟨⟨w, f⟩, ⟨hw, hf⟩, rfl⟩
      have hcm := Finset.centerMass_mem_convexHull (s := ⋃ i, K i) Finset.univ
        (fun i _ => hw.1 i) (by linarith [hw.2])
        (fun i _ => Set.mem_iUnion.mpr ⟨i, hf i trivial⟩)
      simpa [Finset.centerMass, hw.2, Φ] using hcm
  rw [heq]
  exact (hΔ_comp.prod hP_comp).image hΦ_cont

/-- Milman's converse to Krein--Milman for an extreme point of the closed dual unit ball:
`e` does not belong to `closure (convexHull ℝ (B_{E^*} \ U))` for any weak-* open neighborhood `U` of `e`. -/
lemma milman_converse_weakDual
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1))
    {U : Set (WeakDual ℂ E)} (hU_open : IsOpen U)
    (heU : WeakDual.toStrongDual.symm e ∈ U) :
    WeakDual.toStrongDual.symm e ∉ closure (convexHull ℝ (weakDualBall E \ U)) := by
  let ew : WeakDual ℂ E := WeakDual.toStrongDual.symm e
  have hew : ew ∈ Set.extremePoints ℝ (weakDualBall E) :=
    extremePoints_weakDualBall_iff.mpr he
  let A : Set (WeakDual ℂ E) := weakDualBall E \ U
  by_cases hA_empty : A = ∅
  · simp [A, hA_empty]
  have hA_comp : IsCompact A := (isCompact_weakDualBall E).diff hU_open
  have hsep : ∀ a ∈ A, ∃ (y : E) (c : ℝ),
      0 < c ∧ c < (a y - ew y).re := by
    intro a ha
    have hne : a ≠ ew := fun heq => ha.2 (heq ▸ heU)
    have hex : ∃ z : E, a z ≠ ew z := by
      by_contra hall
      push Not at hall
      apply hne
      exact WeakDual.toStrongDual.injective (by ext z; exact hall z)
    obtain ⟨z, hz⟩ := hex
    have hsub : a z - ew z ≠ 0 := sub_ne_zero.mpr hz
    let θ : ℂ := starRingEnd ℂ (a z - ew z)
    refine ⟨θ • z, ((a (θ • z) - ew (θ • z)).re) / 2, ?_, ?_⟩
    · have hre : (a (θ • z) - ew (θ • z)).re = Complex.normSq (a z - ew z) := by
        have h1 : a (θ • z) - ew (θ • z) = θ * (a z - ew z) := by
          simp only [map_smul, smul_eq_mul]; ring
        rw [h1, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hpos : 0 < Complex.normSq (a z - ew z) := Complex.normSq_pos.mpr hsub
      linarith
    · have hre : (a (θ • z) - ew (θ • z)).re = Complex.normSq (a z - ew z) := by
        have h1 : a (θ • z) - ew (θ • z) = θ * (a z - ew z) := by
          simp only [map_smul, smul_eq_mul]; ring
        rw [h1, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hpos : 0 < Complex.normSq (a z - ew z) := Complex.normSq_pos.mpr hsub
      linarith
  choose y c hc_pos hc_lt using fun (a : A) => hsep a.1 a.2
  let W : A → Set (WeakDual ℂ E) := fun a => {g | c a < (g (y a) - ew (y a)).re}
  have hW_open : ∀ a : A, IsOpen (W a) := fun a =>
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((WeakDual.eval_continuous (y a)).sub continuous_const))
  have hA_cov : A ⊆ ⋃ a : A, W a := fun g hg => Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hc_lt ⟨g, hg⟩⟩
  obtain ⟨t, ht⟩ := hA_comp.elim_finite_subcover W hW_open hA_cov
  have ht_ne : t.Nonempty := by
    obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.mpr hA_empty
    obtain ⟨a, ha_t, _⟩ := Set.mem_iUnion₂.mp (ht hg)
    exact ⟨a, ha_t⟩
  let K : t → Set (WeakDual ℂ E) :=
    fun a => weakDualBall E ∩ {g | c a.1 ≤ (g (y a.1) - ew (y a.1)).re}
  have hK_comp : ∀ a : t, IsCompact (K a) := fun a =>
    (isCompact_weakDualBall E).inter_right
      (isClosed_le continuous_const
        (Complex.continuous_re.comp ((WeakDual.eval_continuous (y a.1)).sub continuous_const)))
  have hK_conv : ∀ a : t, Convex ℝ (K a) := by
    intro a
    refine (convex_weakDualBall E).inter ?_
    intro g₁ hg₁ g₂ hg₂ r s hr hs hrs
    change c a.1 ≤ ((r • g₁ + s • g₂) (y a.1) - ew (y a.1)).re
    have hrew : ((r • g₁ + s • g₂) (y a.1) - ew (y a.1)).re =
        r * (g₁ (y a.1) - ew (y a.1)).re + s * (g₂ (y a.1) - ew (y a.1)).re := by
      have : (r • g₁ + s • g₂) (y a.1) - ew (y a.1) =
          (r : ℂ) * (g₁ (y a.1) - ew (y a.1)) + (s : ℂ) * (g₂ (y a.1) - ew (y a.1)) := by
        have h1 : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
        change (r : ℂ) * g₁ (y a.1) + (s : ℂ) * g₂ (y a.1) - ew (y a.1) = _
        linear_combination ew (y a.1) * h1
      rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [hrew]
    have hg₁' : c a.1 ≤ (g₁ (y a.1) - ew (y a.1)).re := hg₁
    have hg₂' : c a.1 ≤ (g₂ (y a.1) - ew (y a.1)).re := hg₂
    calc c a.1 = (r + s) * c a.1 := by rw [hrs, one_mul]
      _ = r * c a.1 + s * c a.1 := add_mul r s (c a.1)
      _ ≤ r * (g₁ (y a.1) - ew (y a.1)).re + s * (g₂ (y a.1) - ew (y a.1)).re :=
          add_le_add (mul_le_mul_of_nonneg_left hg₁' hr) (mul_le_mul_of_nonneg_left hg₂' hs)
  have hK_ne : ∀ a : t, (K a).Nonempty := fun a =>
    ⟨a.1.1, a.1.2.1, le_of_lt (hc_lt a.1)⟩
  have hK_not_ew : ∀ a : t, ew ∉ K a := by
    intro a hmem
    have hle : c a.1 ≤ (ew (y a.1) - ew (y a.1)).re := hmem.2
    simp only [sub_self, Complex.zero_re] at hle
    linarith [hc_pos a.1]
  have ht_sub : Nonempty t := ht_ne.to_subtype
  have hS_comp : IsCompact (convexHull ℝ (⋃ a : t, K a)) :=
    isCompact_convexHull_iUnion_finset K hK_comp hK_conv hK_ne
  have hA_sub : A ⊆ ⋃ a : t, K a := by
    intro g hg
    obtain ⟨a, ha_t, hgW⟩ := Set.mem_iUnion₂.mp (ht hg)
    have hlt : c a < (g (y a) - ew (y a)).re := hgW
    exact Set.mem_iUnion.mpr ⟨⟨a, ha_t⟩, hg.1, le_of_lt hlt⟩
  have hclos_sub : closure (convexHull ℝ A) ⊆ convexHull ℝ (⋃ a : t, K a) :=
    closure_minimal (convexHull_mono hA_sub) hS_comp.isClosed
  intro hew_mem
  have hmem_hull := hclos_sub hew_mem
  rw [mem_convexHull_iff_exists_fintype] at hmem_hull
  rcases hmem_hull with ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩
  classical
  have hsum' : ∑ i, w i • z i = ew := hsum
  have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw0 i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hzi₀_K : z i₀ ∈ ⋃ a : t, K a := hz i₀
  obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp hzi₀_K
  have hzeq : z i₀ = ew := by
    by_cases h1 : w i₀ = 1
    · have hrest : ∀ i ≠ i₀, w i = 0 := by
        intro i hi
        by_contra hne
        have hpos : 0 < w i := lt_of_le_of_ne (hw0 i) (Ne.symm hne)
        have hle : w i₀ + w i ≤ ∑ j, w j := by
          have hpair : ({i₀, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun j _ _ => hw0 j)
          rw [Finset.sum_pair (Ne.symm hi)] at hsum_le
          exact hsum_le
        linarith
      rw [← hsum']
      symm
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrest i hi]; exact zero_smul ℝ (z i))
        (fun h => (h (Finset.mem_univ i₀)).elim), h1]
      exact one_smul ℝ (z i₀)
    · have hlt1 : w i₀ < 1 := by
        have hle : w i₀ ≤ ∑ j, w j :=
          Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i₀)
        exact lt_of_le_of_ne (by linarith) h1
      set s_rem : ℝ := 1 - w i₀
      have hs_pos : 0 < s_rem := sub_pos.mpr hlt1
      let z_rem : WeakDual ℂ E := s_rem⁻¹ • ∑ i ∈ Finset.univ.erase i₀, w i • z i
      have hz_rem_mem : z_rem ∈ weakDualBall E := by
        have hsum_rem : ∑ i ∈ Finset.univ.erase i₀, w i = s_rem := by
          have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
          linarith
        have hcm : (Finset.univ.erase i₀).centerMass w z ∈ weakDualBall E :=
          (convex_weakDualBall E).centerMass_mem (fun i _ => hw0 i) (by linarith)
            (fun i _ => by
              obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hz i)
              exact ha.1)
        simpa [Finset.centerMass, hsum_rem, z_rem] using hcm
      have hseg : ew ∈ openSegment ℝ (z i₀) z_rem := by
        refine ⟨w i₀, s_rem, hi₀, hs_pos, by ring, ?_⟩
        have hcancel : s_rem • z_rem = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
          apply WeakDual.toStrongDual.injective
          simp only [z_rem, toStrongDual_smul_real, smul_inv_smul₀ (ne_of_gt hs_pos)]
        rw [hcancel, ← hsum', ← Finset.add_sum_erase Finset.univ (fun i => w i • z i) (Finset.mem_univ i₀)]
      exact (mem_extremePoints_iff_left.mp hew).2 _ ha₀.1 _ hz_rem_mem hseg
  rw [hzeq] at ha₀
  exact hK_not_ew a₀ ha₀

end WeakDualTools

end MO132610

namespace MO132610

section Lifts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Helper: real-linear functional on `ℂ` represented as `w ↦ (c * w).re`. -/
lemma re_mul_of_real_linear (φ : ℂ →L[ℝ] ℝ) :
    ∃ c : ℂ, ∀ w : ℂ, φ w = (c * w).re := by
  let c : ℂ := ⟨φ 1, -φ Complex.I⟩
  refine ⟨c, fun w => ?_⟩
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simp [Complex.real_smul]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [c, Complex.mul_re]
  ring

/-- Helper: for any `c : ℂ` and `r, ε > 0`, there is `w : ℂ` with `‖w‖ < r + ε` and
`(c * w).re = (r + ε / 2) * ‖c‖`. -/
lemma exists_ball_re_mul_ge (c : ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ w : ℂ, ‖w‖ < r + ε ∧ (r + ε / 2) * ‖c‖ = (c * w).re := by
  by_cases hc : c = 0
  · refine ⟨0, by simp; linarith, by simp [hc]⟩
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let w : ℂ := (((r + ε / 2) / ‖c‖ : ℝ) : ℂ) * starRingEnd ℂ c
    refine ⟨w, ?_, ?_⟩
    · simp only [w, norm_mul, Complex.norm_real, Complex.norm_conj]
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) (le_of_lt hc_pos)),
        div_mul_cancel₀ _ (ne_of_gt hc_pos)]
      linarith
    · have hrew : c * w = (((r + ε / 2) / ‖c‖ : ℝ) : ℂ) * (c * starRingEnd ℂ c) := by
        simp only [w]; ring
      rw [hrew, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
      field_simp [ne_of_gt hc_pos]

/-- Finite-dimensional Hahn--Banach criterion for three complex discs to intersect. -/
lemma complex_three_discs_nonempty_of_dual (z₁ z₂ z₃ : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hdual : ∀ c₁ c₂ c₃ : ℂ, c₁ + c₂ + c₃ = 0 →
      (c₁ * z₁ + c₂ * z₂ + c₃ * z₃).re ≤ r₁ * ‖c₁‖ + r₂ * ‖c₂‖ + r₃ * ‖c₃‖) :
    (Metric.closedBall z₁ r₁ ∩ Metric.closedBall z₂ r₂ ∩ Metric.closedBall z₃ r₃).Nonempty := by
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ w : ℂ, ‖w - z₁‖ < r₁ + ε ∧ ‖w - z₂‖ < r₂ + ε ∧ ‖w - z₃‖ < r₃ + ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    let s : Set (ℂ × ℂ × ℂ) :=
      Metric.ball z₁ (r₁ + ε) ×ˢ (Metric.ball z₂ (r₂ + ε) ×ˢ Metric.ball z₃ (r₃ + ε))
    let t : Set (ℂ × ℂ × ℂ) := {p | p.1 = p.2.1 ∧ p.1 = p.2.2}
    have hs_conv : Convex ℝ s :=
      (convex_ball z₁ (r₁ + ε)).prod ((convex_ball z₂ (r₂ + ε)).prod (convex_ball z₃ (r₃ + ε)))
    have hs_open : IsOpen s :=
      Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have ht_conv : Convex ℝ t := by
      intro p hp q hq a b _ _ _
      exact ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
    have hdisj : Disjoint s t := by
      rw [Set.disjoint_left]
      rintro ⟨w₁, w₂, w₃⟩ ⟨h1, h2, h3⟩ ⟨he1, he2⟩
      dsimp only at h1 h2 h3 he1 he2
      subst he1 he2
      have hb1 : ‖w₁ - z₁‖ < r₁ + ε := by simpa [Metric.mem_ball, dist_eq_norm] using h1
      have hb2 : ‖w₁ - z₂‖ < r₂ + ε := by simpa [Metric.mem_ball, dist_eq_norm] using h2
      have hb3 : ‖w₁ - z₃‖ < r₃ + ε := by simpa [Metric.mem_ball, dist_eq_norm] using h3
      exact not_lt_of_ge (hno w₁ hb1 hb2) hb3
    obtain ⟨φ, u, hφs, hφt⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
    have hu0 : u ≤ 0 := by simpa [map_zero] using hφt 0 ⟨rfl, rfl⟩
    have ht_zero : ∀ p ∈ t, φ p = 0 := by
      intro p hp
      by_contra hne
      have hneg : ∀ k : ℝ, u ≤ k * φ p := by
        intro k
        have hkp : k • p ∈ t := ⟨by simp [hp.1], by simp [hp.2]⟩
        simpa [map_smul, smul_eq_mul] using hφt (k • p) hkp
      have := hneg ((u - 1) / φ p)
      rw [div_mul_cancel₀ _ hne] at this
      linarith
    have hφs_neg : ∀ p ∈ s, φ p < 0 := fun p hp => lt_of_lt_of_le (hφs p hp) hu0
    obtain ⟨c₁, hc₁⟩ := re_mul_of_real_linear (φ.comp (ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)))
    obtain ⟨c₂, hc₂⟩ := re_mul_of_real_linear
      (φ.comp ((ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)))
    obtain ⟨c₃, hc₃⟩ := re_mul_of_real_linear
      (φ.comp ((ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)))
    have hφ_eq : ∀ w₁ w₂ w₃ : ℂ, φ (w₁, w₂, w₃) = (c₁ * w₁ + c₂ * w₂ + c₃ * w₃).re := by
      intro w₁ w₂ w₃
      have hsp : (w₁, w₂, w₃) = ((w₁, (0, 0)) + ((0, (w₂, 0)) + (0, (0, w₃))) : ℂ × ℂ × ℂ) := by
        ext <;> simp
      rw [hsp, map_add, map_add]
      have h1 : φ (w₁, (0, 0)) = (c₁ * w₁).re := hc₁ w₁
      have h2 : φ (0, (w₂, 0)) = (c₂ * w₂).re := hc₂ w₂
      have h3 : φ (0, (0, w₃)) = (c₃ * w₃).re := hc₃ w₃
      rw [h1, h2, h3]
      simp only [Complex.add_re]
      ring
    have hcsum : c₁ + c₂ + c₃ = 0 := by
      have h1 : φ (1, 1, 1) = 0 := ht_zero (1, 1, 1) ⟨rfl, rfl⟩
      have hI : φ (Complex.I, Complex.I, Complex.I) = 0 := ht_zero _ ⟨rfl, rfl⟩
      rw [hφ_eq] at h1 hI
      apply Complex.ext
      · simpa [Complex.add_re] using h1
      · have hI' : ((c₁ + c₂ + c₃) * Complex.I).re = 0 := by
          simpa [add_mul] using hI
        simp only [Complex.mul_I_re] at hI'
        simp only [Complex.zero_im]
        linarith
    obtain ⟨w₁, hw₁_norm, hw₁_re⟩ := exists_ball_re_mul_ge c₁ hr₁ hε
    obtain ⟨w₂, hw₂_norm, hw₂_re⟩ := exists_ball_re_mul_ge c₂ hr₂ hε
    obtain ⟨w₃, hw₃_norm, hw₃_re⟩ := exists_ball_re_mul_ge c₃ hr₃ hε
    have hp_s : (z₁ + w₁, z₂ + w₂, z₃ + w₃) ∈ s :=
      ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hw₁_norm,
       by simpa [Metric.mem_ball, dist_eq_norm] using hw₂_norm,
       by simpa [Metric.mem_ball, dist_eq_norm] using hw₃_norm⟩
    have hlt := hφs_neg _ hp_s
    rw [hφ_eq] at hlt
    have hexp : (c₁ * (z₁ + w₁) + c₂ * (z₂ + w₂) + c₃ * (z₃ + w₃)).re =
        (c₁ * z₁ + c₂ * z₂ + c₃ * z₃).re + (c₁ * w₁).re + (c₂ * w₂).re + (c₃ * w₃).re := by
      have : c₁ * (z₁ + w₁) + c₂ * (z₂ + w₂) + c₃ * (z₃ + w₃) =
          (c₁ * z₁ + c₂ * z₂ + c₃ * z₃) + c₁ * w₁ + c₂ * w₂ + c₃ * w₃ := by ring
      rw [this]
      simp [Complex.add_re]
    rw [hexp, ← hw₁_re, ← hw₂_re, ← hw₃_re] at hlt
    have hdual_neg := hdual (-c₁) (-c₂) (-c₃) (by linear_combination -hcsum)
    have hneg_re : ((-c₁) * z₁ + (-c₂) * z₂ + (-c₃) * z₃).re =
        -(c₁ * z₁ + c₂ * z₂ + c₃ * z₃).re := by
      have : (-c₁) * z₁ + (-c₂) * z₂ + (-c₃) * z₃ = -(c₁ * z₁ + c₂ * z₂ + c₃ * z₃) := by ring
      rw [this, Complex.neg_re]
    rw [hneg_re, norm_neg, norm_neg, norm_neg] at hdual_neg
    have h1 : 0 ≤ (ε / 2) * ‖c₁‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have h2 : 0 ≤ (ε / 2) * ‖c₂‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have h3 : 0 ≤ (ε / 2) * ‖c₃‖ := mul_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hseq : ∀ n : ℕ, ∃ w : ℂ,
      ‖w - z₁‖ < r₁ + (1 : ℝ) / ((n : ℝ) + 1) ∧
      ‖w - z₂‖ < r₂ + (1 : ℝ) / ((n : ℝ) + 1) ∧
      ‖w - z₃‖ < r₃ + (1 : ℝ) / ((n : ℝ) + 1) :=
    fun n => happrox ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  choose w hw₁ hw₂ hw₃ using hseq
  have hw_comp : ∀ n : ℕ, w n ∈ Metric.closedBall z₁ (r₁ + 1) := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hw₁ n]
  obtain ⟨a, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall z₁ (r₁ + 1)).tendsto_subseq hw_comp
  have hinv_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((ψ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hlhs := (hψ_lim.sub (tendsto_const_nhds (x := z₁))).norm
    have hrhs : Filter.Tendsto (fun n : ℕ => r₁ + (1 : ℝ) / ((ψ n : ℝ) + 1)) Filter.atTop (nhds r₁) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => le_of_lt (hw₁ (ψ n)))
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hlhs := (hψ_lim.sub (tendsto_const_nhds (x := z₂))).norm
    have hrhs : Filter.Tendsto (fun n : ℕ => r₂ + (1 : ℝ) / ((ψ n : ℝ) + 1)) Filter.atTop (nhds r₂) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => le_of_lt (hw₂ (ψ n)))
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hlhs := (hψ_lim.sub (tendsto_const_nhds (x := z₃))).norm
    have hrhs : Filter.Tendsto (fun n : ℕ => r₃ + (1 : ℝ) / ((ψ n : ℝ) + 1)) Filter.atTop (nhds r₃) := by
      simpa using tendsto_const_nhds.add hinv_lim
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => le_of_lt (hw₃ (ψ n)))

/-- The rank-1 triples `(c₁ • g, c₂ • g, c₃ • g)` in `(WeakDual ℂ E)^3` with `c₁ + c₂ + c₃ = 0`
and weighted `ℓ_1`-norm `r₁ ‖c₁‖ + r₂ ‖c₂‖ + r₃ ‖c₃‖ ≤ 1`. -/
def rankOneTriples (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r₁ r₂ r₃ : ℝ) : Set (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) :=
  { p | ∃ (g : StrongDual ℂ E) (c₁ c₂ c₃ : ℂ),
      ‖g‖ ≤ 1 ∧ c₁ + c₂ + c₃ = 0 ∧
      r₁ * ‖c₁‖ + r₂ * ‖c₂‖ + r₃ * ‖c₃‖ ≤ 1 ∧
      p = (WeakDual.toStrongDual.symm (c₁ • g),
           WeakDual.toStrongDual.symm (c₂ • g),
           WeakDual.toStrongDual.symm (c₃ • g)) }

/-- Bipolar characterization of 3-ball WIP: every triple `(f₁, f₂, f₃)` with `f₁ + f₂ + f₃ = 0`
and `r₁ ‖f₁‖ + r₂ ‖f₂‖ + r₃ ‖f₃‖ ≤ 1` lies in the weak-* closed convex hull of rank-1 triples. -/
lemma three_ball_bipolar (hbwip : HasBWIP E) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    {f₁ f₂ f₃ : StrongDual ℂ E}
    (hsum : f₁ + f₂ + f₃ = 0)
    (hnorm : r₁ * ‖f₁‖ + r₂ * ‖f₂‖ + r₃ * ‖f₃‖ ≤ 1) :
    (WeakDual.toStrongDual.symm f₁,
     WeakDual.toStrongDual.symm f₂,
     WeakDual.toStrongDual.symm f₃) ∈
      closure (convexHull ℝ (rankOneTriples E r₁ r₂ r₃)) := by
  by_contra hnot
  let C : Set (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) :=
    closure (convexHull ℝ (rankOneTriples E r₁ r₂ r₃))
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ _).closure
  have hC_closed : IsClosed C := isClosed_closure
  obtain ⟨φ, γ, hφC, hφf⟩ :=
    @geometric_hahn_banach_closed_point
      (WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) _ _ _ _ _ _ _
      (locallyConvexSpace_weakDual_triple E) hC_conv hC_closed hnot
  obtain ⟨a₁, a₂, a₃, hφ_eq⟩ := weakDual_triple_continuous_linear_eq_re_eval φ
  have h0_mem : (0 : WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E) ∈ C := by
    apply subset_closure
    apply subset_convexHull
    refine ⟨0, 0, 0, 0, by simp, by ring, by simp, ?_⟩
    ext <;> simp
  have hγ_pos : 0 < γ := by
    have h0 := hφC 0 h0_mem
    simpa [map_zero] using h0
  let b₁ : E := ((γ⁻¹ : ℝ) : ℂ) • a₁
  let b₂ : E := ((γ⁻¹ : ℝ) : ℂ) • a₂
  let b₃ : E := ((γ⁻¹ : ℝ) : ℂ) • a₃
  let centers : Fin 3 → E := ![b₁, b₂, b₃]
  let radii : Fin 3 → ℝ := ![r₁, r₂, r₃]
  have hwip : HasWIP centers radii := by
    intro g hg
    have hdual : ∀ c₁ c₂ c₃ : ℂ, c₁ + c₂ + c₃ = 0 →
        (c₁ * g b₁ + c₂ * g b₂ + c₃ * g b₃).re ≤ r₁ * ‖c₁‖ + r₂ * ‖c₂‖ + r₃ * ‖c₃‖ := by
      intro c₁ c₂ c₃ hc
      set M : ℝ := r₁ * ‖c₁‖ + r₂ * ‖c₂‖ + r₃ * ‖c₃‖
      have hM0 : 0 ≤ M := by
        have := norm_nonneg c₁; have := norm_nonneg c₂; have := norm_nonneg c₃
        nlinarith
      by_cases hM : M = 0
      · have h1 : c₁ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c₁, norm_nonneg c₂, norm_nonneg c₃])
        have h2 : c₂ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c₁, norm_nonneg c₂, norm_nonneg c₃])
        have h3 : c₃ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c₁, norm_nonneg c₂, norm_nonneg c₃])
        simp [h1, h2, h3, hM]
      · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM)
        let p : WeakDual ℂ E × WeakDual ℂ E × WeakDual ℂ E :=
          (WeakDual.toStrongDual.symm ((((M⁻¹ : ℝ) : ℂ) * c₁) • g),
           WeakDual.toStrongDual.symm ((((M⁻¹ : ℝ) : ℂ) * c₂) • g),
           WeakDual.toStrongDual.symm ((((M⁻¹ : ℝ) : ℂ) * c₃) • g))
        have hp_mem : p ∈ C := by
          apply subset_closure
          apply subset_convexHull
          refine ⟨g, ((M⁻¹ : ℝ) : ℂ) * c₁, ((M⁻¹ : ℝ) : ℂ) * c₂, ((M⁻¹ : ℝ) : ℂ) * c₃,
            hg, by linear_combination ((M⁻¹ : ℝ) : ℂ) * hc, ?_, rfl⟩
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hM_pos))]
          have : r₁ * (M⁻¹ * ‖c₁‖) + r₂ * (M⁻¹ * ‖c₂‖) + r₃ * (M⁻¹ * ‖c₃‖) = M⁻¹ * M := by
            simp only [M]; ring
          rw [this, inv_mul_cancel₀ hM]
        have hlt := hφC p hp_mem
        rw [hφ_eq] at hlt
        have hval : ((WeakDual.toStrongDual.symm ((((M⁻¹ : ℝ) : ℂ) * c₁) • g)) a₁ +
            (WeakDual.toStrongDual.symm ((((M⁻¹ : ℝ) : ℂ) * c₂) • g)) a₂ +
            (WeakDual.toStrongDual.symm ((((M⁻¹ : ℝ) : ℂ) * c₃) • g)) a₃).re =
            (γ / M) * (c₁ * g b₁ + c₂ * g b₂ + c₃ * g b₃).re := by
          have hb1 : g b₁ = ((γ⁻¹ : ℝ) : ℂ) * g a₁ := map_smul g _ a₁
          have hb2 : g b₂ = ((γ⁻¹ : ℝ) : ℂ) * g a₂ := map_smul g _ a₂
          have hb3 : g b₃ = ((γ⁻¹ : ℝ) : ℂ) * g a₃ := map_smul g _ a₃
          have hrew : ((((M⁻¹ : ℝ) : ℂ) * c₁) * g a₁ +
              (((M⁻¹ : ℝ) : ℂ) * c₂) * g a₂ +
              (((M⁻¹ : ℝ) : ℂ) * c₃) * g a₃) =
              (((γ / M : ℝ) : ℂ)) * (c₁ * g b₁ + c₂ * g b₂ + c₃ * g b₃) := by
            rw [hb1, hb2, hb3]
            have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hγ_pos)
            have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
            push_cast
            field_simp [hγC, hMC]
          change ((((M⁻¹ : ℝ) : ℂ) * c₁) * g a₁ + (((M⁻¹ : ℝ) : ℂ) * c₂) * g a₂ +
              (((M⁻¹ : ℝ) : ℂ) * c₃) * g a₃).re = _
          rw [hrew, Complex.re_ofReal_mul]
        rw [hval] at hlt
        have hdiv_pos : 0 < γ / M := div_pos hγ_pos hM_pos
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (inv_pos.mpr hdiv_pos))
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hdiv_pos), one_mul] at hmul
        have hrhs : (γ / M)⁻¹ * γ = M := by field_simp [ne_of_gt hγ_pos, hM]
        linarith
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := complex_three_discs_nonempty_of_dual (g b₁) (g b₂) (g b₃) hr₁ hr₂ hr₃ hdual
    refine ⟨w, Set.mem_iInter.mpr fun i => ?_⟩
    fin_cases i
    · exact hw1
    · exact hw2
    · exact hw3
  let Rmax : ℝ := max r₁ (max r₂ r₃)
  have hRmax : 0 ≤ Rmax := le_trans (le_of_lt hr₁) (le_max_left _ _)
  have hr0_fin : ∀ i : Fin 3, 0 ≤ radii i := by
    intro i; fin_cases i <;> simp [radii, le_of_lt hr₁, le_of_lt hr₂, le_of_lt hr₃]
  have hrR_fin : ∀ i : Fin 3, radii i ≤ Rmax := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨v, hv⟩ := hbwip (Fin 3) centers radii Rmax hRmax hr0_fin hrR_fin hwip
  have hv1 : ‖b₁ - v‖ ≤ r₁ := by
    have := Set.mem_iInter.mp hv 0
    simpa [centers, radii, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hv2 : ‖b₂ - v‖ ≤ r₂ := by
    have := Set.mem_iInter.mp hv 1
    simpa [centers, radii, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hv3 : ‖b₃ - v‖ ≤ r₃ := by
    have := Set.mem_iInter.mp hv 2
    simpa [centers, radii, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hfv : f₁ v + f₂ v + f₃ v = 0 := by
    have := congr_arg (fun f : StrongDual ℂ E => f v) hsum
    simpa using this
  have hle1 : (f₁ b₁ + f₂ b₂ + f₃ b₃).re ≤ 1 := by
    have hdiff : f₁ b₁ + f₂ b₂ + f₃ b₃ = f₁ (b₁ - v) + f₂ (b₂ - v) + f₃ (b₃ - v) := by
      simp only [map_sub]
      linear_combination hfv
    rw [hdiff]
    calc (f₁ (b₁ - v) + f₂ (b₂ - v) + f₃ (b₃ - v)).re
        = (f₁ (b₁ - v)).re + (f₂ (b₂ - v)).re + (f₃ (b₃ - v)).re := by simp [Complex.add_re]
      _ ≤ ‖f₁ (b₁ - v)‖ + ‖f₂ (b₂ - v)‖ + ‖f₃ (b₃ - v)‖ :=
          add_le_add (add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)) (Complex.re_le_norm _)
      _ ≤ ‖f₁‖ * ‖b₁ - v‖ + ‖f₂‖ * ‖b₂ - v‖ + ‖f₃‖ * ‖b₃ - v‖ :=
          add_le_add (add_le_add (f₁.le_opNorm _) (f₂.le_opNorm _)) (f₃.le_opNorm _)
      _ ≤ ‖f₁‖ * r₁ + ‖f₂‖ * r₂ + ‖f₃‖ * r₃ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hv2 (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hv3 (norm_nonneg _))
      _ = r₁ * ‖f₁‖ + r₂ * ‖f₂‖ + r₃ * ‖f₃‖ := by ring
      _ ≤ 1 := hnorm
  rw [hφ_eq] at hφf
  have hval_f : (f₁ b₁ + f₂ b₂ + f₃ b₃).re =
      γ⁻¹ * ((WeakDual.toStrongDual.symm f₁) a₁ + (WeakDual.toStrongDual.symm f₂) a₂ +
        (WeakDual.toStrongDual.symm f₃) a₃).re := by
    have h1 : f₁ b₁ = ((γ⁻¹ : ℝ) : ℂ) * f₁ a₁ := map_smul f₁ _ a₁
    have h2 : f₂ b₂ = ((γ⁻¹ : ℝ) : ℂ) * f₂ a₂ := map_smul f₂ _ a₂
    have h3 : f₃ b₃ = ((γ⁻¹ : ℝ) : ℂ) * f₃ a₃ := map_smul f₃ _ a₃
    have hrew : f₁ b₁ + f₂ b₂ + f₃ b₃ = ((γ⁻¹ : ℝ) : ℂ) * (f₁ a₁ + f₂ a₂ + f₃ a₃) := by
      rw [h1, h2, h3]; ring
    rw [hrew, Complex.re_ofReal_mul]
    rfl
  have hgt1 : 1 < (f₁ b₁ + f₂ b₂ + f₃ b₃).re := by
    rw [hval_f]
    have hmul := mul_lt_mul_of_pos_left hφf (inv_pos.mpr hγ_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt hγ_pos)] at hmul
  linarith

/-- Helper: real scalar multiplication on `WeakDual ℂ E` is continuous. -/
lemma continuous_real_smul_weakDual {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → WeakDual ℂ E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x • g x) := by
  change @Continuous X (WeakDual ℂ E) _ (TopologicalSpace.induced (weakDualToPiR E) inferInstance) _
  rw [continuous_induced_rng, continuous_pi_iff]
  intro y
  have hgy : Continuous (fun x => g x y) := (WeakDual.eval_continuous y).comp hg
  change Continuous (fun x => (f x : ℂ) * g x y)
  exact (Complex.continuous_ofReal.comp hf).mul hgy

/-- Helper: given an extreme functional `e` of norm `1`, an open weak-* neighborhood `U` of `e`,
and `L > 0, τ > 0`, there exist `σ₀ ∈ (0, 1]` and an open weak-* neighborhood `W` of `L • e`
such that no point of `W` can be written as `(L + σ) • (s • a + t • b)` with `0 ≤ σ ≤ σ₀`,
`s ≥ 0, t ≥ τ, s + t ≤ 1`, `a ∈ B_{E^*}`, `b ∈ closure (convexHull ℝ (B_{E^*} \ U))`. -/
lemma exists_bad_mass_nbhd [Nontrivial E]
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1))
    {U : Set (WeakDual ℂ E)} (hU_open : IsOpen U)
    (heU : WeakDual.toStrongDual.symm e ∈ U)
    {L τ : ℝ} (hL_pos : 0 < L) (hτ_pos : 0 < τ) :
    ∃ (σ₀ : ℝ) (W : Set (WeakDual ℂ E)),
      0 < σ₀ ∧ σ₀ ≤ 1 ∧ IsOpen W ∧ L • WeakDual.toStrongDual.symm e ∈ W ∧
      ∀ (σ s t : ℝ) (a b : WeakDual ℂ E),
        0 ≤ σ → σ ≤ σ₀ → 0 ≤ s → τ ≤ t → s + t ≤ 1 →
        a ∈ weakDualBall E → b ∈ closure (convexHull ℝ (weakDualBall E \ U)) →
        (L + σ) • (s • a + t • b) ∉ W := by
  let ew : WeakDual ℂ E := WeakDual.toStrongDual.symm e
  have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he
  let Cbad : Set (WeakDual ℂ E) := closure (convexHull ℝ (weakDualBall E \ U))
  have hew_not_Cbad : ew ∉ Cbad := milman_converse_weakDual he hU_open heU
  have hCbad_sub : Cbad ⊆ weakDualBall E :=
    closure_minimal (convexHull_min Set.sdiff_subset (convex_weakDualBall E))
      (isCompact_weakDualBall E).isClosed
  have hCbad_comp : IsCompact Cbad :=
    (isCompact_weakDualBall E).of_isClosed_subset isClosed_closure hCbad_sub
  let P_τ : Set ((ℝ × ℝ) × (WeakDual ℂ E × WeakDual ℂ E)) :=
    { q | 0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ τ ≤ q.1.2 ∧ q.1.2 ≤ 1 ∧ q.1.1 + q.1.2 ≤ 1 ∧
          q.2.1 ∈ weakDualBall E ∧ q.2.2 ∈ Cbad }
  have hP_comp : IsCompact P_τ := by
    let Box : Set ((ℝ × ℝ) × (WeakDual ℂ E × WeakDual ℂ E)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc τ 1) ×ˢ (weakDualBall E ×ˢ Cbad)
    have hBox_comp : IsCompact Box :=
      (isCompact_Icc.prod isCompact_Icc).prod ((isCompact_weakDualBall E).prod hCbad_comp)
    have hP_eq : P_τ = Box ∩ {q | q.1.1 + q.1.2 ≤ 1} := by
      ext ⟨⟨s, t⟩, ⟨a, b⟩⟩
      simp [P_τ, Box, Set.mem_Icc]
      tauto
    rw [hP_eq]
    exact hBox_comp.inter_right
      (isClosed_le ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))
        continuous_const)
  let Φ : ((ℝ × ℝ) × (WeakDual ℂ E × WeakDual ℂ E)) → WeakDual ℂ E :=
    fun q => q.1.1 • q.2.1 + q.1.2 • q.2.2
  have hΦ_cont : Continuous Φ :=
    (continuous_real_smul_weakDual (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).add
      (continuous_real_smul_weakDual (continuous_snd.comp continuous_fst)
        (continuous_snd.comp continuous_snd))
  have hΦP_closed : IsClosed (Φ '' P_τ) := (hP_comp.image hΦ_cont).isClosed
  have hew_not_ΦP : ew ∉ Φ '' P_τ := by
    rintro ⟨⟨⟨s, t⟩, ⟨a, b⟩⟩, ⟨hs0, _, htτ, _, hst1, ha, hb⟩, hEq⟩
    have ha_norm : ‖WeakDual.toStrongDual a‖ ≤ 1 := mem_weakDualBall_iff.mp ha
    have hb_norm : ‖WeakDual.toStrongDual b‖ ≤ 1 := mem_weakDualBall_iff.mp (hCbad_sub hb)
    have hst_eq : s + t = 1 := by
      have h1 : ‖WeakDual.toStrongDual (s • a + t • b)‖ = 1 := by
        change ‖WeakDual.toStrongDual (Φ ((s, t), (a, b)))‖ = 1
        rw [hEq]
        simpa [ew] using he_norm
      have hle : ‖WeakDual.toStrongDual (s • a + t • b)‖ ≤ s + t := by
        rw [map_add, toStrongDual_smul_real, toStrongDual_smul_real]
        calc ‖s • WeakDual.toStrongDual a + t • WeakDual.toStrongDual b‖
            ≤ ‖s • WeakDual.toStrongDual a‖ + ‖t • WeakDual.toStrongDual b‖ := norm_add_le _ _
          _ = s * ‖WeakDual.toStrongDual a‖ + t * ‖WeakDual.toStrongDual b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0,
                Real.norm_of_nonneg (le_trans (le_of_lt hτ_pos) htτ)]
          _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left ha_norm hs0)
              (mul_le_mul_of_nonneg_left hb_norm (le_trans (le_of_lt hτ_pos) htτ))
          _ = s + t := by ring
      linarith
    have hew_ext : ew ∈ Set.extremePoints ℝ (weakDualBall E) :=
      extremePoints_weakDualBall_iff.mpr he
    by_cases hs : s = 0
    · have ht_one : t = 1 := by linarith
      have hbeq : b = ew := by
        apply WeakDual.toStrongDual.injective
        ext x
        change s • a + t • b = ew at hEq
        have hx := DFunLike.congr_fun (congr_arg WeakDual.toStrongDual hEq) x
        simpa [hs, ht_one, map_add, toStrongDual_smul_real, Complex.real_smul] using hx
      exact hew_not_Cbad (hbeq ▸ hb)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have ht_pos : 0 < t := lt_of_lt_of_le hτ_pos htτ
      have hseg : ew ∈ openSegment ℝ b a := by
        refine ⟨t, s, ht_pos, hs_pos, by linarith, ?_⟩
        change s • a + t • b = ew at hEq
        rw [add_comm] at hEq
        exact hEq
      have hbeq : b = ew := (mem_extremePoints_iff_left.mp hew_ext).2 _ (hCbad_sub hb) _ ha hseg
      exact hew_not_Cbad (hbeq ▸ hb)
  let V : Set (WeakDual ℂ E) := (Φ '' P_τ)ᶜ
  have hV_open : IsOpen V := hΦP_closed.isOpen_compl
  have hew_V : ew ∈ V := hew_not_ΦP
  let ψ : ℝ × WeakDual ℂ E → WeakDual ℂ E := fun p => (L + p.1)⁻¹ • p.2
  have hψ_contAt : ContinuousAt ψ (0, L • ew) := by
    let S : Set (ℝ × WeakDual ℂ E) := Set.Ioi (-L / 2) ×ˢ Set.univ
    have hS_open : IsOpen S := isOpen_Ioi.prod isOpen_univ
    have hcont_on : ContinuousOn ψ S := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_real_smul_weakDual ?_ (continuous_snd.comp continuous_subtype_val)
      refine Continuous.inv₀ (continuous_const.add (continuous_fst.comp continuous_subtype_val)) ?_
      rintro ⟨⟨t, _⟩, ht, _⟩
      dsimp only
      have ht' : -L / 2 < t := ht
      linarith
    have hmemS : ((0 : ℝ), L • ew) ∈ S := ⟨Set.mem_Ioi.mpr (by linarith), trivial⟩
    exact (hcont_on (0, L • ew) hmemS).continuousAt (hS_open.mem_nhds hmemS)
  have hψ_val : ψ (0, L • ew) = ew := by
    apply WeakDual.toStrongDual.injective
    simp only [ψ, add_zero, toStrongDual_smul_real, inv_smul_smul₀ (ne_of_gt hL_pos)]
  have hpre : ψ ⁻¹' V ∈ nhds ((0 : ℝ), L • ew) :=
    hψ_contAt.preimage_mem_nhds (by rw [hψ_val]; exact hV_open.mem_nhds hew_V)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨I₀, hI₀, W₀, hW₀, hIW⟩
  rw [Metric.mem_nhds_iff] at hI₀
  rcases hI₀ with ⟨σ₁, hσ₁_pos, hball_I₀⟩
  rcases mem_nhds_iff.mp hW₀ with ⟨W, hWW₀, hW_open, hLew_W⟩
  set σ₀ : ℝ := min (1 : ℝ) (σ₁ / 2)
  refine ⟨σ₀, W, lt_min one_pos (half_pos hσ₁_pos), min_le_left _ _, hW_open, hLew_W, ?_⟩
  intro σ s t a b hσ0 hσ_le hs0 htτ hst1 ha hb hmemW
  have hσ_mem : σ ∈ I₀ := hball_I₀ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hσ0]
    exact lt_of_le_of_lt hσ_le (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hσ₁_pos)))
  have hV_mem : (L + σ)⁻¹ • ((L + σ) • (s • a + t • b)) ∈ V :=
    hIW (Set.mk_mem_prod hσ_mem (hWW₀ hmemW))
  have hcancel : (L + σ)⁻¹ • ((L + σ) • (s • a + t • b)) = s • a + t • b := by
    apply WeakDual.toStrongDual.injective
    simp only [toStrongDual_smul_real, inv_smul_smul₀ (show L + σ ≠ 0 by linarith)]
  rw [hcancel] at hV_mem
  have hs1 : s ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by linarith
  exact hV_mem ⟨((s, t), (a, b)), ⟨hs0, hs1, htτ, ht1, hst1, ha, hb⟩, rfl⟩

/-- Helper: from a finite convex representation of `D • p.2.2` inside the good neighborhood `W`,
the total bad mass `∑ k ∈ B, w k * ‖d₃ k‖` is strictly less than `τ * (L + σ)`. -/
lemma bad_mass_lt_of_nbhd {ι : Type} [Fintype ι] [DecidableEq ι]
    {U W : Set (WeakDual ℂ E)} {L σ τ : ℝ}
    (hL_pos : 0 < L) (hσ_nonneg : 0 ≤ σ) (hτ_pos : 0 < τ)
    {w : ι → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    {d₃ : ι → ℂ} {g : ι → StrongDual ℂ E} (hg_norm : ∀ k, ‖g k‖ ≤ 1)
    {α : ι → ℂ} (hα_norm : ∀ k, ‖α k‖ = 1) (hd3_eq : ∀ k, d₃ k = (‖d₃ k‖ : ℂ) * α k)
    {G B : Finset ι} (hGB_union : G ∪ B = Finset.univ) (hGB_disj : Disjoint G B)
    (hB_notU : ∀ k ∈ B, WeakDual.toStrongDual.symm (α k • g k) ∉ U)
    (hsum3_ub : ∑ k, w k * ‖d₃ k‖ ≤ L + σ)
    {q : WeakDual ℂ E} (hqW : q ∈ W)
    (hq_eval : ∀ x : E, q x = ∑ k, ((w k : ℝ) : ℂ) * (d₃ k * g k x))
    (hW_bad : ∀ (s t : ℝ) (a b : WeakDual ℂ E),
      0 ≤ s → τ ≤ t → s + t ≤ 1 →
      a ∈ weakDualBall E → b ∈ closure (convexHull ℝ (weakDualBall E \ U)) →
      (L + σ) • (s • a + t • b) ∉ W) :
    ∑ k ∈ B, w k * ‖d₃ k‖ < τ * (L + σ) := by
  let h : ι → WeakDual ℂ E := fun k => WeakDual.toStrongDual.symm (α k • g k)
  have hh_ball : ∀ k, h k ∈ weakDualBall E := by
    intro k
    rw [mem_weakDualBall_iff]
    simp only [h, LinearEquiv.apply_symm_apply, norm_smul, hα_norm k, one_mul]
    exact hg_norm k
  set M_G : ℝ := ∑ k ∈ G, w k * ‖d₃ k‖
  set M_B : ℝ := ∑ k ∈ B, w k * ‖d₃ k‖
  have hMG_nonneg : 0 ≤ M_G := Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (norm_nonneg _)
  have hMGB : M_G + M_B = ∑ k, w k * ‖d₃ k‖ := by
    rw [← Finset.sum_union hGB_disj, hGB_union]
  have hLσ_pos : 0 < L + σ := by linarith
  by_contra hge
  push Not at hge
  have hMB_pos : 0 < M_B := lt_of_lt_of_le (mul_pos hτ_pos hLσ_pos) hge
  let b_pt : WeakDual ℂ E := M_B⁻¹ • ∑ k ∈ B, (w k * ‖d₃ k‖) • h k
  have hb_Cbad : b_pt ∈ closure (convexHull ℝ (weakDualBall E \ U)) := by
    apply subset_closure
    exact Finset.centerMass_mem_convexHull (s := weakDualBall E \ U) B
      (fun k _ => mul_nonneg (hw0 k) (norm_nonneg (d₃ k))) hMB_pos
      (fun k hk => ⟨hh_ball k, hB_notU k hk⟩)
  let a_pt : WeakDual ℂ E :=
    if hMG0 : M_G = 0 then 0 else M_G⁻¹ • ∑ k ∈ G, (w k * ‖d₃ k‖) • h k
  have ha_ball : a_pt ∈ weakDualBall E := by
    by_cases hMG0 : M_G = 0
    · simp [a_pt, hMG0, mem_weakDualBall_iff]
    · simp only [a_pt, hMG0, ↓reduceDIte]
      have hMG_pos : 0 < M_G := lt_of_le_of_ne hMG_nonneg (Ne.symm hMG0)
      exact (convex_weakDualBall E).centerMass_mem
        (t := G) (w := fun k => w k * ‖d₃ k‖) (z := h)
        (fun k _ => mul_nonneg (hw0 k) (norm_nonneg (d₃ k))) hMG_pos
        (fun k _ => hh_ball k)
  have hsum_eval : ∀ (S : Finset ι) (x : E),
      (∑ k ∈ S, (w k * ‖d₃ k‖) • h k) x = ∑ k ∈ S, ((w k : ℝ) : ℂ) * (d₃ k * g k x) := by
    intro S x
    change WeakDual.toStrongDual (∑ k ∈ S, (w k * ‖d₃ k‖) • h k) x = _
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [h, toStrongDual_smul_real, LinearEquiv.apply_symm_apply,
      smul_apply, Complex.real_smul, smul_eq_mul]
    conv_rhs => rw [hd3_eq k]
    push_cast
    ring
  have hq_eq : q = (L + σ) • ((M_G / (L + σ)) • a_pt + (M_B / (L + σ)) • b_pt) := by
    apply WeakDual.toStrongDual.injective
    ext x
    have hLσC : (L : ℂ) + (σ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hLσ_pos
    have hMBC : (M_B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hMB_pos)
    have ha_ev : (M_G : ℂ) * a_pt x = ∑ k ∈ G, ((w k : ℝ) : ℂ) * (d₃ k * g k x) := by
      by_cases hMG0 : M_G = 0
      · simp only [a_pt, hMG0, ↓reduceDIte, Complex.ofReal_zero, zero_mul]
        change (0 : ℂ) = _
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have h0 : w k * ‖d₃ k‖ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw0 j) (norm_nonneg _))).mp
            hMG0 k hk
        have h0C : ((w k : ℝ) : ℂ) * (‖d₃ k‖ : ℂ) = 0 := by exact_mod_cast h0
        rw [hd3_eq k]
        calc ((w k : ℝ) : ℂ) * ((‖d₃ k‖ : ℂ) * α k * g k x)
            = (((w k : ℝ) : ℂ) * (‖d₃ k‖ : ℂ)) * (α k * g k x) := by ring
          _ = 0 := by rw [h0C, zero_mul]
      · simp only [a_pt, hMG0, ↓reduceDIte]
        have hMGC : (M_G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMG0
        change (M_G : ℂ) * (((M_G⁻¹ : ℝ) : ℂ) * (∑ k ∈ G, (w k * ‖d₃ k‖) • h k) x) = _
        rw [hsum_eval G x]
        push_cast
        field_simp [hMGC]
    have hb_ev : (M_B : ℂ) * b_pt x = ∑ k ∈ B, ((w k : ℝ) : ℂ) * (d₃ k * g k x) := by
      change (M_B : ℂ) * (((M_B⁻¹ : ℝ) : ℂ) * (∑ k ∈ B, (w k * ‖d₃ k‖) • h k) x) = _
      rw [hsum_eval B x]
      push_cast
      field_simp [hMBC]
    change q x = ((L + σ : ℝ) : ℂ) * (((M_G / (L + σ) : ℝ) : ℂ) * a_pt x +
      ((M_B / (L + σ) : ℝ) : ℂ) * b_pt x)
    have hrhs : ((L + σ : ℝ) : ℂ) * (((M_G / (L + σ) : ℝ) : ℂ) * a_pt x +
        ((M_B / (L + σ) : ℝ) : ℂ) * b_pt x) = (M_G : ℂ) * a_pt x + (M_B : ℂ) * b_pt x := by
      push_cast
      field_simp [hLσC]
    rw [hrhs, ha_ev, hb_ev, ← Finset.sum_union hGB_disj, hGB_union, hq_eval x]
  have hnotW := hW_bad (M_G / (L + σ)) (M_B / (L + σ)) a_pt b_pt
    (div_nonneg hMG_nonneg (le_of_lt hLσ_pos))
    ((le_div_iff₀ hLσ_pos).mpr hge)
    (by rw [← add_div, div_le_one hLσ_pos]; linarith)
    ha_ball hb_Cbad
  exact hnotW (hq_eq ▸ hqW)

/-- Pointwise estimate on a good index `k ∈ G`. -/
lemma term_good_bound {e' g : StrongDual ℂ E} {a₁ a₂ : E} {r₁ r₂ δ : ℝ}
    {ζ' d₁ d₂ d₃ α : ℂ}
    (hζ₁' : ‖ζ' - e' a₁‖ ≤ r₁) (hζ₂' : ‖ζ' - e' a₂‖ ≤ r₂)
    (hd_sum : d₁ + d₂ + d₃ = 0) (hα_norm : ‖α‖ = 1) (hd3_eq : d₃ = (‖d₃‖ : ℂ) * α)
    (ha1_close : ‖α * g a₁ - e' a₁‖ < δ) (ha2_close : ‖α * g a₂ - e' a₂‖ < δ) :
    (d₁ * g a₁ + d₂ * g a₂ + (‖d₃‖ : ℂ) * ζ').re ≤
      r₁ * ‖d₁‖ + r₂ * ‖d₂‖ + δ * (‖d₁‖ + ‖d₂‖) := by
  have hα_conj : starRingEnd ℂ α * α = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]
    norm_num
  have hα_conj_norm : ‖starRingEnd ℂ α‖ = 1 := by rw [Complex.norm_conj, hα_norm]
  have hd_rel : d₁ * starRingEnd ℂ α + d₂ * starRingEnd ℂ α + (‖d₃‖ : ℂ) = 0 := by
    have h1 : (d₁ + d₂ + d₃) * starRingEnd ℂ α = 0 := by rw [hd_sum, zero_mul]
    rw [hd3_eq] at h1
    have h2 : (‖d₃‖ : ℂ) * α * starRingEnd ℂ α = (‖d₃‖ : ℂ) := by
      calc (‖d₃‖ : ℂ) * α * starRingEnd ℂ α
          = (‖d₃‖ : ℂ) * (starRingEnd ℂ α * α) := by ring
        _ = (‖d₃‖ : ℂ) := by rw [hα_conj, mul_one]
    linear_combination h1 - h2
  have hident : d₁ * g a₁ + d₂ * g a₂ + (‖d₃‖ : ℂ) * ζ' =
      (d₁ * starRingEnd ℂ α) * (α * g a₁ - ζ') +
      (d₂ * starRingEnd ℂ α) * (α * g a₂ - ζ') := by
    calc d₁ * g a₁ + d₂ * g a₂ + (‖d₃‖ : ℂ) * ζ'
        = d₁ * ((starRingEnd ℂ α * α) * g a₁) +
          d₂ * ((starRingEnd ℂ α * α) * g a₂) + (‖d₃‖ : ℂ) * ζ' := by
            rw [hα_conj, one_mul, one_mul]
      _ = (d₁ * starRingEnd ℂ α) * (α * g a₁ - ζ') +
          (d₂ * starRingEnd ℂ α) * (α * g a₂ - ζ') +
          (d₁ * starRingEnd ℂ α + d₂ * starRingEnd ℂ α + (‖d₃‖ : ℂ)) * ζ' := by ring
      _ = _ := by rw [hd_rel, zero_mul, add_zero]
  rw [hident]
  have hb1 : ‖α * g a₁ - ζ'‖ ≤ r₁ + δ := by
    calc ‖α * g a₁ - ζ'‖ = ‖(α * g a₁ - e' a₁) - (ζ' - e' a₁)‖ := by ring_nf
      _ ≤ ‖α * g a₁ - e' a₁‖ + ‖ζ' - e' a₁‖ := norm_sub_le _ _
      _ ≤ δ + r₁ := add_le_add (le_of_lt ha1_close) hζ₁'
      _ = r₁ + δ := add_comm _ _
  have hb2 : ‖α * g a₂ - ζ'‖ ≤ r₂ + δ := by
    calc ‖α * g a₂ - ζ'‖ = ‖(α * g a₂ - e' a₂) - (ζ' - e' a₂)‖ := by ring_nf
      _ ≤ ‖α * g a₂ - e' a₂‖ + ‖ζ' - e' a₂‖ := norm_sub_le _ _
      _ ≤ δ + r₂ := add_le_add (le_of_lt ha2_close) hζ₂'
      _ = r₂ + δ := add_comm _ _
  calc ((d₁ * starRingEnd ℂ α) * (α * g a₁ - ζ') +
        (d₂ * starRingEnd ℂ α) * (α * g a₂ - ζ')).re
      ≤ ‖(d₁ * starRingEnd ℂ α) * (α * g a₁ - ζ') +
         (d₂ * starRingEnd ℂ α) * (α * g a₂ - ζ')‖ := Complex.re_le_norm _
    _ ≤ ‖(d₁ * starRingEnd ℂ α) * (α * g a₁ - ζ')‖ +
        ‖(d₂ * starRingEnd ℂ α) * (α * g a₂ - ζ')‖ := norm_add_le _ _
    _ = ‖d₁‖ * ‖α * g a₁ - ζ'‖ + ‖d₂‖ * ‖α * g a₂ - ζ'‖ := by
        simp only [norm_mul, hα_conj_norm, mul_one]
    _ ≤ ‖d₁‖ * (r₁ + δ) + ‖d₂‖ * (r₂ + δ) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _))
    _ = r₁ * ‖d₁‖ + r₂ * ‖d₂‖ + δ * (‖d₁‖ + ‖d₂‖) := by ring

/-- Pointwise estimate on a bad index `k ∈ B`. -/
lemma term_bad_bound {g : StrongDual ℂ E} {a₁ a₂ : E} {r₁ r₂ : ℝ} {d₁ d₂ d₃ : ℂ}
    (hr₁ : 0 < r₁) (hdist : ‖a₁ - a₂‖ ≤ r₁ + r₂) (hg_norm : ‖g‖ ≤ 1)
    (hd_sum : d₁ + d₂ + d₃ = 0) :
    (d₁ * g a₁ + d₂ * g a₂).re ≤ r₁ * ‖d₁‖ + r₂ * ‖d₂‖ + (r₁ + ‖a₁‖) * ‖d₃‖ := by
  have hd1 : d₁ = -(d₂ + d₃) := eq_neg_of_add_eq_zero_left (by linear_combination hd_sum)
  have hident : d₁ * g a₁ + d₂ * g a₂ = d₂ * g (a₂ - a₁) - d₃ * g a₁ := by
    rw [hd1, map_sub]; ring
  have hd2_le : ‖d₂‖ ≤ ‖d₁‖ + ‖d₃‖ := by
    have : d₂ = -(d₁ + d₃) := eq_neg_of_add_eq_zero_left (by linear_combination hd_sum)
    rw [this, norm_neg]
    exact norm_add_le _ _
  have hga12 : ‖g (a₂ - a₁)‖ ≤ r₁ + r₂ := by
    calc ‖g (a₂ - a₁)‖ ≤ ‖g‖ * ‖a₂ - a₁‖ := g.le_opNorm _
      _ ≤ 1 * ‖a₁ - a₂‖ := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ ≤ r₁ + r₂ := by linarith
  have hga1 : ‖g a₁‖ ≤ ‖a₁‖ := by
    calc ‖g a₁‖ ≤ ‖g‖ * ‖a₁‖ := g.le_opNorm _
      _ ≤ 1 * ‖a₁‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = ‖a₁‖ := one_mul _
  rw [hident]
  calc (d₂ * g (a₂ - a₁) - d₃ * g a₁).re
      ≤ ‖d₂ * g (a₂ - a₁) - d₃ * g a₁‖ := Complex.re_le_norm _
    _ ≤ ‖d₂ * g (a₂ - a₁)‖ + ‖d₃ * g a₁‖ := norm_sub_le _ _
    _ = ‖d₂‖ * ‖g (a₂ - a₁)‖ + ‖d₃‖ * ‖g a₁‖ := by rw [norm_mul d₂, norm_mul d₃]
    _ ≤ ‖d₂‖ * (r₁ + r₂) + ‖d₃‖ * ‖a₁‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hga12 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hga1 (norm_nonneg _))
    _ ≤ (‖d₁‖ + ‖d₃‖) * r₁ + ‖d₂‖ * r₂ + ‖d₃‖ * ‖a₁‖ := by nlinarith [hr₁]
    _ = r₁ * ‖d₁‖ + r₂ * ‖d₂‖ + (r₁ + ‖a₁‖) * ‖d₃‖ := by ring

/-- Helper: given a unit-norm functional `e'` and `t < 1`, there is `u_e ∈ B_E` with `(e' u_e).re > t`. -/
lemma exists_unit_re_gt {e' : StrongDual ℂ E} (he'_norm : ‖e'‖ = 1)
    {target : ℝ} (ht_pos : 0 < target) (ht_lt : target < 1) :
    ∃ u_e : E, ‖u_e‖ ≤ 1 ∧ target < (e' u_e).re := by
  have hex : ∃ x : E, x ≠ 0 ∧ target * ‖x‖ < ‖e' x‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖e'‖ ≤ target := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt ht_pos) fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      · exact hall x hx
    linarith
  obtain ⟨x, hx, hxt⟩ := hex
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hex_pos : 0 < ‖e' x‖ := lt_trans (mul_pos ht_pos hx_pos) hxt
  let α : ℂ := starRingEnd ℂ (e' x) / (‖e' x‖ : ℂ)
  let u_e : E := (α / (‖x‖ : ℂ)) • x
  refine ⟨u_e, ?_, ?_⟩
  · have hα_norm : ‖α‖ = 1 := by
      simp only [α, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hex_pos)]
      exact div_self (ne_of_gt hex_pos)
    rw [norm_smul, norm_div, hα_norm, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hx_pos), one_div, inv_mul_cancel₀ (ne_of_gt hx_pos)]
  · have heu : e' u_e = ((‖e' x‖ / ‖x‖ : ℝ) : ℂ) := by
      simp only [u_e, α, map_smul, smul_eq_mul]
      have h1 : starRingEnd ℂ (e' x) * e' x = ((‖e' x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne1 : (‖e' x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hex_pos)
      have hne2 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
      calc (starRingEnd ℂ (e' x) / ↑‖e' x‖ / ↑‖x‖) * e' x
          = (starRingEnd ℂ (e' x) * e' x) / (↑‖e' x‖ * ↑‖x‖) := by ring
        _ = ((‖e' x‖ ^ 2 : ℝ) : ℂ) / (↑‖e' x‖ * ↑‖x‖) := by rw [h1]
        _ = ((‖e' x‖ / ‖x‖ : ℝ) : ℂ) := by push_cast; field_simp [hne1, hne2]
    rw [heu, Complex.ofReal_re, lt_div_iff₀ hx_pos]
    exact hxt

/-- Helper: combine good and bad index bounds over `G ∪ B = Finset.univ`. -/
lemma sum_comb_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {a₁ a₂ : E} {r₁ r₂ δ L : ℝ} (hδ_pos : 0 < δ) {ζ' : ℂ}
    {w : ι → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    {d₁ d₂ d₃ : ι → ℂ} {g : ι → StrongDual ℂ E}
    {G B : Finset ι} (hGB_union : G ∪ B = Finset.univ) (hGB_disj : Disjoint G B)
    (hterm_G : ∀ k ∈ G,
      (d₁ k * g k a₁ + d₂ k * g k a₂ + (‖d₃ k‖ : ℂ) * ζ').re ≤
        r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + δ * (‖d₁ k‖ + ‖d₂ k‖))
    (hterm_B : ∀ k : ι,
      (d₁ k * g k a₁ + d₂ k * g k a₂).re ≤
        r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + (r₁ + ‖a₁‖) * ‖d₃ k‖) :
    ((∑ k, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁)) +
      (∑ k, ((w k : ℝ) : ℂ) * (d₂ k * g k a₂)) + (L : ℂ) * ζ').re ≤
      (∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) +
      δ * (∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖)) +
      (r₁ + ‖a₁‖) * (∑ k ∈ B, w k * ‖d₃ k‖) +
      |L - ∑ k ∈ G, w k * ‖d₃ k‖| * ‖ζ'‖ := by
  set M_G : ℝ := ∑ k ∈ G, w k * ‖d₃ k‖
  set M_B : ℝ := ∑ k ∈ B, w k * ‖d₃ k‖
  have hsplit : (∑ k, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁)) +
      (∑ k, ((w k : ℝ) : ℂ) * (d₂ k * g k a₂)) + (L : ℂ) * ζ' =
      (∑ k ∈ G, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂ + (‖d₃ k‖ : ℂ) * ζ')) +
      (∑ k ∈ B, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂)) +
      ((L - M_G : ℝ) : ℂ) * ζ' := by
    have h12 : (∑ k, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁)) +
        (∑ k, ((w k : ℝ) : ℂ) * (d₂ k * g k a₂)) =
        (∑ k ∈ G, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂)) +
        (∑ k ∈ B, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_union hGB_disj, hGB_union]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hG_add : ∑ k ∈ G, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂ + (‖d₃ k‖ : ℂ) * ζ') =
        (∑ k ∈ G, ((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂)) + (M_G : ℂ) * ζ' := by
      simp only [mul_add, Finset.sum_add_distrib, M_G, Complex.ofReal_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [h12, hG_add]
    push_cast
    ring
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum]
  have hG_le : ∑ k ∈ G, (((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂ + (‖d₃ k‖ : ℂ) * ζ')).re ≤
      ∑ k ∈ G, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + δ * (‖d₁ k‖ + ‖d₂ k‖)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hterm_G k hk) (hw0 k)
  have hB_le : ∑ k ∈ B, (((w k : ℝ) : ℂ) * (d₁ k * g k a₁ + d₂ k * g k a₂)).re ≤
      ∑ k ∈ B, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + (r₁ + ‖a₁‖) * ‖d₃ k‖) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hterm_B k) (hw0 k)
  have hζ_le : (((L - M_G : ℝ) : ℂ) * ζ').re ≤ |L - M_G| * ‖ζ'‖ := by
    calc (((L - M_G : ℝ) : ℂ) * ζ').re ≤ ‖((L - M_G : ℝ) : ℂ) * ζ'‖ := Complex.re_le_norm _
      _ = |L - M_G| * ‖ζ'‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hGB_12 : (∑ k ∈ G, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) +
      (∑ k ∈ B, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) =
      ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖) := by
    rw [← Finset.sum_union hGB_disj, hGB_union]
  have hG_δ : ∑ k ∈ G, w k * (δ * (‖d₁ k‖ + ‖d₂ k‖)) ≤ δ * ∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ G, w k * (δ * (‖d₁ k‖ + ‖d₂ k‖))
        = ∑ k ∈ G, δ * (w k * (‖d₁ k‖ + ‖d₂ k‖)) := Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, δ * (w k * (‖d₁ k‖ + ‖d₂ k‖)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
            fun k _ _ => mul_nonneg (le_of_lt hδ_pos)
              (mul_nonneg (hw0 k) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hB_3 : ∑ k ∈ B, w k * ((r₁ + ‖a₁‖) * ‖d₃ k‖) = (r₁ + ‖a₁‖) * M_B := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hG_exp : ∑ k ∈ G, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + δ * (‖d₁ k‖ + ‖d₂ k‖)) =
      (∑ k ∈ G, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) +
      (∑ k ∈ G, w k * (δ * (‖d₁ k‖ + ‖d₂ k‖))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hB_exp : ∑ k ∈ B, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + (r₁ + ‖a₁‖) * ‖d₃ k‖) =
      (∑ k ∈ B, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) +
      (∑ k ∈ B, w k * ((r₁ + ‖a₁‖) * ‖d₃ k‖)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Helper: evaluate a real convex combination of rank-one functionals scaled by `D`. -/
lemma weakDual_convex_eval {ι : Type} [Fintype ι] (D : ℝ) (w : ι → ℝ)
    (c : ι → ℂ) (g : ι → StrongDual ℂ E) (q : WeakDual ℂ E)
    (hq : q = ∑ k, w k • WeakDual.toStrongDual.symm (c k • g k)) (x : E) :
    (D : ℂ) * q x = ∑ k, ((w k : ℝ) : ℂ) * (((D : ℂ) * c k) * g k x) := by
  rw [hq]
  have hev : (∑ k, w k • WeakDual.toStrongDual.symm (c k • g k)) x =
      ∑ k, ((w k : ℝ) : ℂ) * (c k * g k x) := by
    change WeakDual.toStrongDual (∑ k, w k • WeakDual.toStrongDual.symm (c k • g k)) x = _
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toStrongDual_smul_real]
    simp [Complex.real_smul]
  rw [hev, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Helper: recover scaled real-part approximation error from a weak-* neighborhood bound. -/
lemma scaled_re_diff_le {f : StrongDual ℂ E} {q : WeakDual ℂ E} {a : E} {D η : ℝ}
    (hD_pos : 0 < D) (hclose : |(q a - (((D⁻¹ : ℝ) : ℂ) • f) a).re| < η / (8 * D)) :
    (f a - (D : ℂ) * q a).re ≤ η / 8 := by
  have hrew : (f a - (D : ℂ) * q a).re = -D * (q a - (((D⁻¹ : ℝ) : ℂ) • f) a).re := by
    have hf : (((D⁻¹ : ℝ) : ℂ) • f) a = ((D⁻¹ : ℝ) : ℂ) * f a := rfl
    have : f a - (D : ℂ) * q a = ((-D : ℝ) : ℂ) * (q a - (((D⁻¹ : ℝ) : ℂ) • f) a) := by
      rw [hf]
      have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD_pos)
      push_cast
      field_simp [hDC]
      ring
    rw [this, Complex.re_ofReal_mul]
  rw [hrew]
  have hle := (abs_le.mp (le_of_lt hclose)).1
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hD_pos)
  have hrhs : D * (η / (8 * D)) = η / 8 := by field_simp [ne_of_gt hD_pos]
  linarith

/-- Helper: extract the three sum bounds from the total budget and `u_e` test vector. -/
lemma budget_sum_bounds {ι : Type} [Fintype ι]
    {e' : StrongDual ℂ E} {u_e : E} {r₁ r₂ M₀ L R : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (_hM₀ : 0 ≤ M₀) (hL_pos : 0 < L) (hR_pos : 0 < R)
    (hue_norm : ‖u_e‖ ≤ 1) (hue_re : 1 - 1 / (2 * R ^ 2 * (L + 1)) < (e' u_e).re)
    {w : ι → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    {d₁ d₂ d₃ : ι → ℂ} {g : ι → StrongDual ℂ E} (hg_norm : ∀ k, ‖g k‖ ≤ 1)
    {q : WeakDual ℂ E} (hq_close : ‖q u_e - (L • e') u_e‖ < 1 / (2 * R ^ 2))
    (hq_eval : q u_e = ∑ k, ((w k : ℝ) : ℂ) * (d₃ k * g k u_e))
    (htotal : ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + R * ‖d₃ k‖) ≤ M₀ + R * L) :
    (L - 1 / R ^ 2 ≤ ∑ k, w k * ‖d₃ k‖) ∧
    (∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖) ≤ M₀ + 1 / R) ∧
    (∑ k, w k * ‖d₃ k‖ ≤ L + (M₀ + 1) / R) := by
  have hre_diff : L * (e' u_e).re - 1 / (2 * R ^ 2) ≤ (q u_e).re := by
    have h1 : |(q u_e - (L • e') u_e).re| ≤ ‖q u_e - (L • e') u_e‖ := Complex.abs_re_le_norm _
    have h3 := (abs_le.mp (le_trans h1 (le_of_lt hq_close))).1
    simp only [Complex.sub_re] at h3
    have h4 : ((L • e') u_e).re = L * (e' u_e).re := by
      change ((L : ℂ) * e' u_e).re = _; rw [Complex.re_ofReal_mul]
    linarith
  have hL_lb : L - 1 / R ^ 2 ≤ (q u_e).re := by
    have h1 : L * (1 - 1 / (2 * R ^ 2 * (L + 1))) ≤ L * (e' u_e).re :=
      mul_le_mul_of_nonneg_left (le_of_lt hue_re) (le_of_lt hL_pos)
    have h2 : L / (2 * R ^ 2 * (L + 1)) ≤ 1 / (2 * R ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : L * (1 - 1 / (2 * R ^ 2 * (L + 1))) = L - L / (2 * R ^ 2 * (L + 1)) := by ring
    have h5 : 1 / (2 * R ^ 2) + 1 / (2 * R ^ 2) = 1 / R ^ 2 := by ring
    linarith
  have hre_ub : (q u_e).re ≤ ∑ k, w k * ‖d₃ k‖ := by
    rw [hq_eval, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
    calc (d₃ k * g k u_e).re ≤ ‖d₃ k * g k u_e‖ := Complex.re_le_norm _
      _ = ‖d₃ k‖ * ‖g k u_e‖ := norm_mul _ _
      _ ≤ ‖d₃ k‖ * (‖g k‖ * ‖u_e‖) := mul_le_mul_of_nonneg_left ((g k).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖d₃ k‖ * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hg_norm k) hue_norm (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = ‖d₃ k‖ := by ring
  have hsum3_lb : L - 1 / R ^ 2 ≤ ∑ k, w k * ‖d₃ k‖ := le_trans hL_lb hre_ub
  have hsplit : ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + R * ‖d₃ k‖) =
      (∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) + R * (∑ k, w k * ‖d₃ k‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsum12_ub : ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖) ≤ M₀ + 1 / R := by
    have hmulR : R * (L - 1 / R ^ 2) = R * L - 1 / R := by field_simp [ne_of_gt hR_pos]
    have hleR : R * (L - 1 / R ^ 2) ≤ R * (∑ k, w k * ‖d₃ k‖) :=
      mul_le_mul_of_nonneg_left hsum3_lb (le_of_lt hR_pos)
    linarith
  have hsum3_ub : ∑ k, w k * ‖d₃ k‖ ≤ L + (M₀ + 1) / R := by
    have h12_nonneg : 0 ≤ ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k)
        (add_nonneg (mul_nonneg (le_of_lt hr₁) (norm_nonneg _))
          (mul_nonneg (le_of_lt hr₂) (norm_nonneg _)))
    have hR3 : R * (∑ k, w k * ‖d₃ k‖) ≤ M₀ + R * L := by linarith
    have hdiv := (le_div_iff₀' hR_pos).mpr hR3
    have hrhs : (M₀ + R * L) / R = L + M₀ / R := by field_simp [ne_of_gt hR_pos]; ring
    linarith [show M₀ / R ≤ (M₀ + 1) / R by exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hR_pos)]
  exact ⟨hsum3_lb, hsum12_ub, hsum3_ub⟩

/-- Core dual inequality when `lam = L > 0` is a positive real scalar. -/
lemma two_ball_dual_ineq_pos [Nontrivial E] (hbwip : HasBWIP E)
    {e' : StrongDual ℂ E}
    (he'_ext : e' ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1))
    {a₁ a₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdist : ‖a₁ - a₂‖ ≤ r₁ + r₂)
    {ζ' : ℂ} (hζ₁' : ‖ζ' - e' a₁‖ ≤ r₁) (hζ₂' : ‖ζ' - e' a₂‖ ≤ r₂)
    {f₁ f₂ : StrongDual ℂ E} {L : ℝ} (hL_pos : 0 < L)
    (hsum' : f₁ + f₂ + (L : ℂ) • e' = 0) :
    (f₁ a₁ + f₂ a₂ + (L : ℂ) * ζ').re ≤ r₁ * ‖f₁‖ + r₂ * ‖f₂‖ := by
  have he'_norm : ‖e'‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he'_ext
  refine le_of_forall_pos_le_add fun η hη => ?_
  set M₀ : ℝ := r₁ * ‖f₁‖ + r₂ * ‖f₂‖
  have hM₀_nonneg : 0 ≤ M₀ := by
    have := norm_nonneg f₁; have := norm_nonneg f₂; nlinarith
  set rmin : ℝ := min r₁ r₂
  have hrmin_pos : 0 < rmin := lt_min hr₁ hr₂
  set δ : ℝ := (η / 8) / ((M₀ + 2) / rmin + 1)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let ew : WeakDual ℂ E := WeakDual.toStrongDual.symm e'
  let U : Set (WeakDual ℂ E) := {g | ‖g a₁ - e' a₁‖ < δ ∧ ‖g a₂ - e' a₂‖ < δ}
  have hU_open : IsOpen U :=
    (isOpen_lt ((WeakDual.eval_continuous a₁).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((WeakDual.eval_continuous a₂).sub continuous_const).norm continuous_const)
  have hew_U : ew ∈ U := by refine ⟨?_, ?_⟩ <;> simp [ew, hδ_pos]
  set Kbad : ℝ := (r₁ + ‖a₁‖) + ‖ζ'‖ + 1
  have hKbad_pos : 0 < Kbad := by linarith [norm_nonneg a₁, norm_nonneg ζ']
  set τ : ℝ := min (1 / 2 : ℝ) ((η / 8) / ((L + 1) * Kbad))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  obtain ⟨σ₀, W, hσ₀_pos, hσ₀_le_one, hW_open, hLew_W, hW_bad⟩ :=
    exists_bad_mass_nbhd he'_ext hU_open hew_U hL_pos hτ_pos
  set R : ℝ := max 2 (max ((M₀ + 1) / σ₀)
    (max ((8 / η) * (1 + (M₀ + 1) * (‖ζ'‖ + 1))) (2 * (L + 1))))
  have hR_ge_2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_sig : (M₀ + 1) / R ≤ σ₀ := by
    have hle : (M₀ + 1) / σ₀ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [div_le_iff₀ hR_pos]
    rw [div_le_iff₀ hσ₀_pos] at hle
    linarith
  have hR_err : (1 + (M₀ + 1) * (‖ζ'‖ + 1)) / R ≤ η / 8 := by
    have hle : (8 / η) * (1 + (M₀ + 1) * (‖ζ'‖ + 1)) ≤ R :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [div_le_iff₀ hR_pos]
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (div_pos hη (by norm_num : (0 : ℝ) < 8)))
    have hcancel : (η / 8) * (8 / η) = 1 := by field_simp [ne_of_gt hη]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    linarith
  -- Pick `u_e ∈ B_E` almost attaining `‖e'‖ = 1`.
  have htar_pos : 0 < 1 - 1 / (2 * R ^ 2 * (L + 1)) := by
    have h1 : 1 ≤ 2 * R ^ 2 * (L + 1) := by nlinarith
    have h2 : 1 / (2 * R ^ 2 * (L + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have htar_lt : 1 - 1 / (2 * R ^ 2 * (L + 1)) < 1 := by
    have : 0 < 1 / (2 * R ^ 2 * (L + 1)) := by positivity
    linarith
  obtain ⟨u_e, hue_norm, hue_re⟩ := exists_unit_re_gt he'_norm htar_pos htar_lt
  set D : ℝ := M₀ + R * L
  have hD_pos : 0 < D := by nlinarith
  let f₁' : StrongDual ℂ E := ((D⁻¹ : ℝ) : ℂ) • f₁
  let f₂' : StrongDual ℂ E := ((D⁻¹ : ℝ) : ℂ) • f₂
  let f₃' : StrongDual ℂ E := ((D⁻¹ : ℝ) : ℂ) • ((L : ℂ) • e')
  have hsum_scaled : f₁' + f₂' + f₃' = 0 := by
    ext x
    have hx := DFunLike.congr_fun hsum' x
    simp only [f₁', f₂', f₃', add_apply, smul_apply, smul_eq_mul, zero_apply] at hx ⊢
    linear_combination ((D⁻¹ : ℝ) : ℂ) * hx
  have hnorm_scaled : r₁ * ‖f₁'‖ + r₂ * ‖f₂'‖ + R * ‖f₃'‖ ≤ 1 := by
    simp only [f₁', f₂', f₃', norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hD_pos)),
      Real.norm_of_nonneg (le_of_lt hL_pos), he'_norm, mul_one]
    have hrew : r₁ * (D⁻¹ * ‖f₁‖) + r₂ * (D⁻¹ * ‖f₂‖) + R * (D⁻¹ * L) = D⁻¹ * D := by
      simp only [D, M₀]; ring
    rw [hrew, inv_mul_cancel₀ (ne_of_gt hD_pos)]
  have hmem_clos := three_ball_bipolar hbwip hr₁ hr₂ hR_pos hsum_scaled hnorm_scaled
  let N₁ : Set (WeakDual ℂ E) := {g | |(g a₁ - f₁' a₁).re| < η / (8 * D)}
  let N₂ : Set (WeakDual ℂ E) := {g | |(g a₂ - f₂' a₂).re| < η / (8 * D)}
  let N₃ : Set (WeakDual ℂ E) :=
    {g | D • g ∈ W ∧ ‖(D • g) u_e - (L • e') u_e‖ < 1 / (2 * R ^ 2)}
  have hN₁_open : IsOpen N₁ :=
    isOpen_lt (Complex.continuous_re.comp ((WeakDual.eval_continuous a₁).sub continuous_const)).abs
      continuous_const
  have hN₂_open : IsOpen N₂ :=
    isOpen_lt (Complex.continuous_re.comp ((WeakDual.eval_continuous a₂).sub continuous_const)).abs
      continuous_const
  have hcont_smulD : Continuous (fun g : WeakDual ℂ E => D • g) :=
    continuous_real_smul_weakDual continuous_const continuous_id
  have hN₃_open : IsOpen N₃ := by
    refine IsOpen.inter (hW_open.preimage hcont_smulD) ?_
    exact isOpen_lt
      (((WeakDual.eval_continuous u_e).comp hcont_smulD).sub continuous_const).norm
      continuous_const
  have hN_open : IsOpen (N₁ ×ˢ (N₂ ×ˢ N₃)) := hN₁_open.prod (hN₂_open.prod hN₃_open)
  have hf'_N : (WeakDual.toStrongDual.symm f₁',
      WeakDual.toStrongDual.symm f₂',
      WeakDual.toStrongDual.symm f₃') ∈ N₁ ×ˢ (N₂ ×ˢ N₃) := by
    refine ⟨?_, ?_, ?_⟩
    · change |(f₁' a₁ - f₁' a₁).re| < η / (8 * D)
      simp only [sub_self, Complex.zero_re, abs_zero]
      positivity
    · change |(f₂' a₂ - f₂' a₂).re| < η / (8 * D)
      simp only [sub_self, Complex.zero_re, abs_zero]
      positivity
    · have hD_f₃' : D • WeakDual.toStrongDual.symm f₃' = L • ew := by
        apply WeakDual.toStrongDual.injective
        ext x
        simp only [ew, f₃', toStrongDual_smul_real, LinearEquiv.apply_symm_apply,
          smul_apply, Complex.real_smul, smul_eq_mul]
        have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD_pos)
        push_cast
        field_simp [hDC]
      refine ⟨by rwa [hD_f₃'], ?_⟩
      change ‖(D • WeakDual.toStrongDual.symm f₃') u_e - (L • e') u_e‖ < 1 / (2 * R ^ 2)
      rw [hD_f₃']
      have heq : (L • ew) u_e = (L • e') u_e := rfl
      rw [heq, sub_self, norm_zero]
      positivity
  obtain ⟨p, hpN, hpHull⟩ := mem_closure_iff.mp hmem_clos (N₁ ×ˢ (N₂ ×ˢ N₃)) hN_open hf'_N
  rw [mem_convexHull_iff_exists_fintype] at hpHull
  rcases hpHull with ⟨ι, _, w, z, hw0, hw1, hz, hpsum⟩
  classical
  choose g c₁ c₂ c₃ hg_norm hcsum hc_norm hz_eq using hz
  let d₁ : ι → ℂ := fun k => (D : ℂ) * c₁ k
  let d₂ : ι → ℂ := fun k => (D : ℂ) * c₂ k
  let d₃ : ι → ℂ := fun k => (D : ℂ) * c₃ k
  have hd_sum : ∀ k, d₁ k + d₂ k + d₃ k = 0 := fun k => by
    simp only [d₁, d₂, d₃, ← mul_add, hcsum k, mul_zero]
  have hd_norm : ∀ k, r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + R * ‖d₃ k‖ ≤ D := by
    intro k
    simp only [d₁, d₂, d₃, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hD_pos)]
    have hmul := mul_le_mul_of_nonneg_left (hc_norm k) (le_of_lt hD_pos)
    linarith
  have htotal_budget : ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + R * ‖d₃ k‖) ≤ D := by
    calc ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + R * ‖d₃ k‖)
        ≤ ∑ k, w k * D := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hd_norm k) (hw0 k)
      _ = (∑ k, w k) * D := (Finset.sum_mul _ _ _).symm
      _ = D := by rw [hw1, one_mul]
  have hp1_eval : ∀ x : E, (D : ℂ) * p.1 x = ∑ k, ((w k : ℝ) : ℂ) * (d₁ k * g k x) := by
    have h1 : p.1 = ∑ k, w k • WeakDual.toStrongDual.symm (c₁ k • g k) := by
      have := congr_arg Prod.fst hpsum
      have h1' : p.1 = ∑ k, w k • (z k).1 := by simpa [Prod.fst_sum] using this.symm
      rw [h1']; exact Finset.sum_congr rfl fun k _ => by rw [hz_eq k]
    exact weakDual_convex_eval D w c₁ g p.1 h1
  have hp2_eval : ∀ x : E, (D : ℂ) * p.2.1 x = ∑ k, ((w k : ℝ) : ℂ) * (d₂ k * g k x) := by
    have h2 : p.2.1 = ∑ k, w k • WeakDual.toStrongDual.symm (c₂ k • g k) := by
      have := congr_arg (fun q => q.2.1) hpsum
      have h2' : p.2.1 = ∑ k, w k • (z k).2.1 := by simpa [Prod.snd_sum, Prod.fst_sum] using this.symm
      rw [h2']; exact Finset.sum_congr rfl fun k _ => by rw [hz_eq k]
    exact weakDual_convex_eval D w c₂ g p.2.1 h2
  have hp3_eval : ∀ x : E, (D • p.2.2) x = ∑ k, ((w k : ℝ) : ℂ) * (d₃ k * g k x) := by
    have h3 : p.2.2 = ∑ k, w k • WeakDual.toStrongDual.symm (c₃ k • g k) := by
      have := congr_arg (fun q => q.2.2) hpsum
      have h3' : p.2.2 = ∑ k, w k • (z k).2.2 := by simpa [Prod.snd_sum] using this.symm
      rw [h3']; exact Finset.sum_congr rfl fun k _ => by rw [hz_eq k]
    intro x
    change (D : ℂ) * p.2.2 x = _
    exact weakDual_convex_eval D w c₃ g p.2.2 h3 x
  obtain ⟨hsum3_lb, hsum12_ub, hsum3_ub⟩ :=
    budget_sum_bounds hr₁ hr₂ hM₀_nonneg hL_pos hR_pos hue_norm hue_re hw0 hg_norm
      hpN.2.2.2 (hp3_eval u_e) htotal_budget
  let α : ι → ℂ := fun k => if d₃ k = 0 then 1 else d₃ k / (‖d₃ k‖ : ℂ)
  have hα_norm : ∀ k, ‖α k‖ = 1 := by
    intro k
    by_cases h : d₃ k = 0
    · simp [α, h]
    · simp only [α, h, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
  have hd3_eq : ∀ k, d₃ k = (‖d₃ k‖ : ℂ) * α k := by
    intro k
    by_cases h : d₃ k = 0
    · simp [h]
    · simp only [α, h, ↓reduceIte]
      have hne : (‖d₃ k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      field_simp [hne]
  let h : ι → WeakDual ℂ E := fun k => WeakDual.toStrongDual.symm (α k • g k)
  let G : Finset ι := Finset.univ.filter fun k => h k ∈ U
  let B : Finset ι := Finset.univ.filter fun k => h k ∉ U
  have hGB_union : G ∪ B = Finset.univ := by
    ext k
    simp only [G, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hGB_disj : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro k hkG hkB
    exact (Finset.mem_filter.mp hkB).2 (Finset.mem_filter.mp hkG).2
  set M_G : ℝ := ∑ k ∈ G, w k * ‖d₃ k‖
  set M_B : ℝ := ∑ k ∈ B, w k * ‖d₃ k‖
  have hMB_nonneg : 0 ≤ M_B := Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (norm_nonneg _)
  have hMGB : M_G + M_B = ∑ k, w k * ‖d₃ k‖ := by
    rw [← Finset.sum_union hGB_disj, hGB_union]
  set σ : ℝ := (M₀ + 1) / R
  have hσ_nonneg : 0 ≤ σ := div_nonneg (by linarith) (le_of_lt hR_pos)
  have hMB_lt : M_B < τ * (L + σ) :=
    bad_mass_lt_of_nbhd hL_pos hσ_nonneg hτ_pos hw0 hg_norm hα_norm hd3_eq hGB_union hGB_disj
      (fun k hk => (Finset.mem_filter.mp hk).2) hsum3_ub hpN.2.2.1 hp3_eval
      (fun s t a b => hW_bad σ s t a b hσ_nonneg hR_sig)
  have hterm_G : ∀ k ∈ G,
      (d₁ k * g k a₁ + d₂ k * g k a₂ + (‖d₃ k‖ : ℂ) * ζ').re ≤
        r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + δ * (‖d₁ k‖ + ‖d₂ k‖) := by
    intro k hk
    have hkU : h k ∈ U := (Finset.mem_filter.mp hk).2
    exact term_good_bound hζ₁' hζ₂' (hd_sum k) (hα_norm k) (hd3_eq k) hkU.1 hkU.2
  have hterm_B : ∀ k : ι,
      (d₁ k * g k a₁ + d₂ k * g k a₂).re ≤
        r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ + (r₁ + ‖a₁‖) * ‖d₃ k‖ := fun k =>
    term_bad_bound hr₁ hdist (hg_norm k) (hd_sum k)
  have hsum_comb :
      ((D : ℂ) * p.1 a₁ + (D : ℂ) * p.2.1 a₂ + (L : ℂ) * ζ').re ≤
        (∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖)) +
        δ * (∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖)) +
        (r₁ + ‖a₁‖) * M_B + |L - M_G| * ‖ζ'‖ := by
    rw [hp1_eval a₁, hp2_eval a₂]
    exact sum_comb_bound hδ_pos hw0 hGB_union hGB_disj hterm_G hterm_B
  have herr_f1 : (f₁ a₁ - (D : ℂ) * p.1 a₁).re ≤ η / 8 := scaled_re_diff_le hD_pos hpN.1
  have herr_f2 : (f₂ a₂ - (D : ℂ) * p.2.1 a₂).re ≤ η / 8 := scaled_re_diff_le hD_pos hpN.2.1
  have herr_δ : δ * (∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖)) ≤ η / 8 := by
    have hle : ∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖) ≤ (M₀ + 2) / rmin := by
      have h1 : rmin * (∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖)) ≤ ∑ k, w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hr1 : rmin ≤ r₁ := min_le_left _ _
        have hr2 : rmin ≤ r₂ := min_le_right _ _
        have hinner : rmin * (‖d₁ k‖ + ‖d₂ k‖) ≤ r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hr1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hr2 (norm_nonneg _))
        calc rmin * (w k * (‖d₁ k‖ + ‖d₂ k‖)) = w k * (rmin * (‖d₁ k‖ + ‖d₂ k‖)) := by ring
          _ ≤ w k * (r₁ * ‖d₁ k‖ + r₂ * ‖d₂ k‖) := mul_le_mul_of_nonneg_left hinner (hw0 k)
      have h1R : 1 / R ≤ 1 := by rw [div_le_one hR_pos]; linarith
      rw [le_div_iff₀' hrmin_pos]
      linarith
    calc δ * (∑ k, w k * (‖d₁ k‖ + ‖d₂ k‖))
        ≤ δ * ((M₀ + 2) / rmin + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
      _ = η / 8 := div_mul_cancel₀ (η / 8) (by positivity)
  have hLMG_abs : |L - M_G| ≤ (M₀ + 1) / R + M_B := by
    have h1R2 : 1 / R ^ 2 ≤ (M₀ + 1) / R := by
      rw [div_le_div_iff₀ (by positivity) hR_pos]
      have h1 : 1 * R ≤ (M₀ + 1) * R ^ 2 := by
        calc 1 * R = R := one_mul R
          _ ≤ 1 * (R * R) := by rw [one_mul]; exact le_mul_of_one_le_left (le_of_lt hR_pos) (by linarith)
          _ ≤ (M₀ + 1) * (R * R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (M₀ + 1) * R ^ 2 := by ring
      exact h1
    rw [abs_le]
    constructor <;> linarith
  have herr_MB_ζ : (r₁ + ‖a₁‖) * M_B + |L - M_G| * ‖ζ'‖ ≤ η / 4 := by
    have hMB_K : M_B * Kbad ≤ η / 8 := by
      have h1 : L + σ ≤ L + 1 := by linarith
      have h2 : M_B ≤ τ * (L + 1) := le_trans (le_of_lt hMB_lt) (mul_le_mul_of_nonneg_left h1 (le_of_lt hτ_pos))
      have h3 : τ * ((L + 1) * Kbad) ≤ η / 8 := by
        have hτle : τ ≤ (η / 8) / ((L + 1) * Kbad) := min_le_right _ _
        have hpos : 0 < (L + 1) * Kbad := by positivity
        exact (le_div_iff₀ hpos).mp hτle
      calc M_B * Kbad ≤ (τ * (L + 1)) * Kbad := mul_le_mul_of_nonneg_right h2 (le_of_lt hKbad_pos)
        _ = τ * ((L + 1) * Kbad) := mul_assoc _ _ _
        _ ≤ η / 8 := h3
    have h1 : (r₁ + ‖a₁‖) * M_B + M_B * ‖ζ'‖ ≤ M_B * Kbad := by
      have hle : r₁ + ‖a₁‖ + ‖ζ'‖ ≤ Kbad := by simp only [Kbad]; linarith
      calc (r₁ + ‖a₁‖) * M_B + M_B * ‖ζ'‖ = M_B * (r₁ + ‖a₁‖ + ‖ζ'‖) := by ring
        _ ≤ M_B * Kbad := mul_le_mul_of_nonneg_left hle hMB_nonneg
    have h2 : ((M₀ + 1) / R) * ‖ζ'‖ ≤ (1 + (M₀ + 1) * (‖ζ'‖ + 1)) / R := by
      rw [show ((M₀ + 1) / R) * ‖ζ'‖ = ((M₀ + 1) * ‖ζ'‖) / R by ring]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hR_pos)
      have : (M₀ + 1) * ‖ζ'‖ ≤ (M₀ + 1) * (‖ζ'‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h3 : |L - M_G| * ‖ζ'‖ ≤ ((M₀ + 1) / R + M_B) * ‖ζ'‖ :=
      mul_le_mul_of_nonneg_right hLMG_abs (norm_nonneg _)
    have h4 : ((M₀ + 1) / R + M_B) * ‖ζ'‖ = ((M₀ + 1) / R) * ‖ζ'‖ + M_B * ‖ζ'‖ := add_mul _ _ _
    linarith
  have herr_1R : 1 / R ≤ η / 8 := by
    have h1 : 1 / R ≤ (1 + (M₀ + 1) * (‖ζ'‖ + 1)) / R :=
      div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith [norm_nonneg ζ'])))
        (le_of_lt hR_pos)
    linarith
  have hmain_split : (f₁ a₁ + f₂ a₂ + (L : ℂ) * ζ').re =
      (f₁ a₁ - (D : ℂ) * p.1 a₁).re + (f₂ a₂ - (D : ℂ) * p.2.1 a₂).re +
      ((D : ℂ) * p.1 a₁ + (D : ℂ) * p.2.1 a₂ + (L : ℂ) * ζ').re := by
    simp only [Complex.add_re, Complex.sub_re]
    ring
  linarith

/-- Core dual inequality for two-ball lifts at an extreme dual functional `e`. -/
lemma two_ball_dual_ineq [Nontrivial E] (hbwip : HasBWIP E)
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1))
    {a₁ a₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdist : ‖a₁ - a₂‖ ≤ r₁ + r₂)
    {ζ : ℂ} (hζ₁ : ‖ζ - e a₁‖ ≤ r₁) (hζ₂ : ‖ζ - e a₂‖ ≤ r₂)
    {f₁ f₂ : StrongDual ℂ E} {lam : ℂ}
    (hsum : f₁ + f₂ + lam • e = 0) :
    (f₁ a₁ + f₂ a₂ + lam * ζ).re ≤ r₁ * ‖f₁‖ + r₂ * ‖f₂‖ := by
  by_cases hlam : lam = 0
  · subst hlam
    have hsum0 : f₁ + f₂ = 0 := by
      ext x
      have hx := DFunLike.congr_fun hsum x
      simpa using hx
    have hf2 : f₂ = -f₁ := eq_neg_of_add_eq_zero_right hsum0
    rw [hf2, zero_mul, add_zero, norm_neg]
    have hrew : f₁ a₁ + (-f₁) a₂ = f₁ (a₁ - a₂) := by
      simp [sub_eq_add_neg]
    rw [hrew]
    calc (f₁ (a₁ - a₂)).re ≤ ‖f₁ (a₁ - a₂)‖ := Complex.re_le_norm _
      _ ≤ ‖f₁‖ * ‖a₁ - a₂‖ := f₁.le_opNorm _
      _ ≤ ‖f₁‖ * (r₁ + r₂) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ = r₁ * ‖f₁‖ + r₂ * ‖f₁‖ := by ring
  set L : ℝ := ‖lam‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hlam
  let θ : ℂ := lam / (L : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by
    simp only [θ, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hL_pos)]
    exact div_self (ne_of_gt hL_pos)
  have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ_norm]; exact one_ne_zero)
  let e' : StrongDual ℂ E := θ • e
  let ζ' : ℂ := θ * ζ
  have he'_ext : e' ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1) := by
    rw [mem_extremePoints_iff_left] at he ⊢
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hθ_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using he.1
    · intro x₁ hx₁ x₂ hx₂ hseg
      have hx₁' : θ⁻¹ • x₁ ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, hθ_norm, inv_one, one_mul]
        simpa [Metric.mem_closedBall, dist_zero_right] using hx₁
      have hx₂' : θ⁻¹ • x₂ ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, hθ_norm, inv_one, one_mul]
        simpa [Metric.mem_closedBall, dist_zero_right] using hx₂
      have hseg' : e ∈ openSegment ℝ (θ⁻¹ • x₁) (θ⁻¹ • x₂) := by
        rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        have h1 : θ⁻¹ • (a • x₁ + b • x₂) = θ⁻¹ • e' := congr_arg (fun g => θ⁻¹ • g) hcomb
        simp only [smul_add, smul_comm θ⁻¹] at h1
        have h2 : θ⁻¹ • e' = e := by simp [e', inv_smul_smul₀ hθ_ne]
        rwa [h2] at h1
      have heq := he.2 _ hx₁' _ hx₂' hseg'
      have := congr_arg (fun g => θ • g) heq
      simpa [e', smul_inv_smul₀ hθ_ne] using this
  have hsum' : f₁ + f₂ + (L : ℂ) • e' = 0 := by
    have h1 : (L : ℂ) • e' = lam • e := by
      simp only [e', θ, smul_smul]
      congr 1
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
      field_simp [hLC]
    rwa [h1]
  have hlamζ : lam * ζ = (L : ℂ) * ζ' := by
    simp only [ζ', θ]
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
    field_simp [hLC]
  have hζ₁' : ‖ζ' - e' a₁‖ ≤ r₁ := by
    have hrew : ζ' - e' a₁ = θ * (ζ - e a₁) := by simp [ζ', e', mul_sub]
    rw [hrew, norm_mul, hθ_norm, one_mul]
    exact hζ₁
  have hζ₂' : ‖ζ' - e' a₂‖ ≤ r₂ := by
    have hrew : ζ' - e' a₂ = θ * (ζ - e a₂) := by simp [ζ', e', mul_sub]
    rw [hrew, norm_mul, hθ_norm, one_mul]
    exact hζ₂
  rw [hlamζ]
  exact two_ball_dual_ineq_pos hbwip he'_ext hr₁ hr₂ hdist hζ₁' hζ₂' hL_pos hsum'

/-- Two-ball approximate lift at an extreme dual functional `e`, proved directly from `HasBWIP`. -/
theorem general_two_ball_lift [Nontrivial E] (hbwip : HasBWIP E)
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1))
    (a₁ a₂ : E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdist : ‖a₁ - a₂‖ ≤ r₁ + r₂)
    (ζ : ℂ) (hζ₁ : ‖ζ - e a₁‖ ≤ r₁) (hζ₂ : ‖ζ - e a₂‖ ≤ r₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, e v = ζ ∧ ‖v - a₁‖ ≤ r₁ + ε ∧ ‖v - a₂‖ ≤ r₂ + ε := by
  have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have hex_u : ∃ u₀ : E, e u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply he_ne
    ext x
    exact hall x
  obtain ⟨u₀, hu₀⟩ := hex_u
  let v₀ : E := (ζ / e u₀) • u₀
  have hv₀ : e v₀ = ζ := by
    simp only [v₀, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ ζ hu₀
  by_contra hno
  push Not at hno
  let s : Set (E × E) := Metric.ball (a₁ - v₀) (r₁ + ε) ×ˢ Metric.ball (a₂ - v₀) (r₂ + ε)
  let t : Set (E × E) := {p | p.1 = p.2 ∧ e p.1 = 0}
  have hs_conv : Convex ℝ s :=
    (convex_ball (a₁ - v₀) (r₁ + ε)).prod (convex_ball (a₂ - v₀) (r₂ + ε))
  have hs_open : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
  have ht_conv : Convex ℝ t := by
    intro p hp q hq a b _ _ _
    refine ⟨by simp [hp.1, hq.1], ?_⟩
    change e (((a : ℂ) • p.1) + ((b : ℂ) • q.1)) = 0
    rw [map_add, map_smul, map_smul, hp.2, hq.2, smul_zero, smul_zero, add_zero]
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro ⟨j₁, j₂⟩ ⟨h1, h2⟩ ⟨hjeq, hje0⟩
    dsimp only at h1 h2 hjeq hje0
    subst hjeq
    let v : E := v₀ + j₁
    have hev : e v = ζ := by simp [v, map_add, hv₀, hje0]
    have hv1 : ‖v - a₁‖ ≤ r₁ + ε := by
      have h1' : ‖j₁ - (a₁ - v₀)‖ < r₁ + ε := by simpa [Metric.mem_ball, dist_eq_norm] using h1
      have hrew : v - a₁ = j₁ - (a₁ - v₀) := by simp only [v]; abel
      rw [hrew]
      exact le_of_lt h1'
    have hv2 : ‖v - a₂‖ ≤ r₂ + ε := by
      have h2' : ‖j₁ - (a₂ - v₀)‖ < r₂ + ε := by simpa [Metric.mem_ball, dist_eq_norm] using h2
      have hrew : v - a₂ = j₁ - (a₂ - v₀) := by simp only [v]; abel
      rw [hrew]
      exact le_of_lt h2'
    exact not_le_of_gt (hno v hev hv1) hv2
  obtain ⟨φ, u, hφs, hφt⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  have hu0 : u ≤ 0 := by simpa [map_zero] using hφt 0 ⟨rfl, map_zero e⟩
  have ht_zero : ∀ p ∈ t, φ p = 0 := by
    intro p hp
    by_contra hne
    have hneg : ∀ k : ℝ, u ≤ k * φ p := by
      intro k
      have hkp : k • p ∈ t := ⟨by simp [hp.1], by
        change e ((k : ℂ) • p.1) = 0; rw [map_smul, hp.2, smul_zero]⟩
      simpa [map_smul, smul_eq_mul] using hφt (k • p) hkp
    have := hneg ((u - 1) / φ p)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have hφs_neg : ∀ p ∈ s, φ p < 0 := fun p hp => lt_of_lt_of_le (hφs p hp) hu0
  let φ₁ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E E)
  let φ₂ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inr ℝ E E)
  let mkC : (E →L[ℝ] ℝ) → StrongDual ℂ E := fun ψ =>
    LinearMap.mkContinuous
      { toFun := fun x => ⟨ψ x, -ψ (Complex.I • x)⟩
        map_add' := fun x y => by
          apply Complex.ext <;> simp [smul_add, map_add]
          ring
        map_smul' := fun c x => by
          have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by
            simp [Complex.real_smul]
          have hcx : c • x = c.re • x + c.im • (Complex.I • x) := by
            conv_lhs => rw [hc]
            rw [add_smul, smul_assoc, smul_assoc, one_smul]
          have hIcx : Complex.I • (c • x) = (-c.im) • x + c.re • (Complex.I • x) := by
            rw [hcx, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im,
              smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul, add_comm]
          apply Complex.ext
          · simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_re]
            rw [hcx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            ring
          · simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_im]
            rw [hIcx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            ring }
      (‖ψ‖ + ‖ψ‖)
      (fun x => by
        change ‖(⟨ψ x, -ψ (Complex.I • x)⟩ : ℂ)‖ ≤ (‖ψ‖ + ‖ψ‖) * ‖x‖
        have h1 : ‖(⟨ψ x, -ψ (Complex.I • x)⟩ : ℂ)‖ ≤ |ψ x| + |-ψ (Complex.I • x)| := by
          have : (⟨ψ x, -ψ (Complex.I • x)⟩ : ℂ) = (ψ x : ℂ) + ((-ψ (Complex.I • x) : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [this]
          calc ‖(ψ x : ℂ) + ((-ψ (Complex.I • x) : ℝ) : ℂ) * Complex.I‖
              ≤ ‖(ψ x : ℂ)‖ + ‖((-ψ (Complex.I • x) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |ψ x| + |-ψ (Complex.I • x)| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : |ψ x| ≤ ‖ψ‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using ψ.le_opNorm x
        have h3 : |-ψ (Complex.I • x)| ≤ ‖ψ‖ * ‖x‖ := by
          rw [abs_neg]
          have h := ψ.le_opNorm (Complex.I • x)
          rw [norm_smul, Complex.norm_I, one_mul] at h
          simpa [Real.norm_eq_abs] using h
        linarith)
  let g₁ : StrongDual ℂ E := mkC φ₁
  let g₂ : StrongDual ℂ E := mkC φ₂
  have hφ_eq : ∀ x y : E, φ (x, y) = (g₁ x + g₂ y).re := by
    intro x y
    have hsp : (x, y) = ((x, 0) + (0, y) : E × E) := by ext <;> simp
    rw [hsp, map_add]
    change φ₁ x + φ₂ y = (g₁ x + g₂ y).re
    simp [g₁, g₂, mkC, Complex.add_re]
  have hker : ∀ j : E, e j = 0 → (g₁ + g₂) j = 0 := by
    intro j hj
    have hre : ((g₁ + g₂) j).re = 0 := by
      have := ht_zero (j, j) ⟨rfl, hj⟩
      rw [hφ_eq] at this
      simpa [add_apply] using this
    have him : ((g₁ + g₂) j).im = 0 := by
      have hjI : e (Complex.I • j) = 0 := by rw [map_smul, hj, smul_zero]
      have h0 := ht_zero (Complex.I • j, Complex.I • j) ⟨rfl, hjI⟩
      rw [hφ_eq] at h0
      have hreI : ((g₁ + g₂) (Complex.I • j)).re = 0 := by
        rw [add_apply]
        exact h0
      rw [map_smul, smul_eq_mul, Complex.I_mul_re] at hreI
      linarith
    exact Complex.ext hre him
  let lam : ℂ := ((g₁ + g₂) u₀) / (e u₀)
  have hsum_neg : (-g₁) + (-g₂) + lam • e = 0 := by
    ext x
    have hker_x : e (x - (e x / e u₀) • u₀) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀, sub_self]
    have h0 := hker _ hker_x
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, zero_apply]
    simp only [add_apply, map_sub, map_smul, smul_eq_mul] at h0
    have hlin : g₁ x + g₂ x = (e x / e u₀) * (g₁ u₀ + g₂ u₀) := sub_eq_zero.mp h0
    simp only [lam, add_apply]
    linear_combination -hlin
  have hnorm_lb : ∀ (g : StrongDual ℂ E) (R : ℝ), 0 < R →
      ∀ δ > 0, ∃ w : E, ‖w‖ < R ∧ R * ‖g‖ - δ < (g w).re := by
    intro g R hR δ hδ
    by_cases hg : g = 0
    · refine ⟨0, by simpa using hR, by simp [hg]; linarith⟩
    by_cases hneg : ‖g‖ - δ / (2 * R) ≤ 0
    · refine ⟨0, by simpa using hR, ?_⟩
      simp only [map_zero, Complex.zero_re]
      have h1 : R * ‖g‖ ≤ δ / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt hR)
        have h2 : R * (δ / (2 * R)) = δ / 2 := by field_simp [ne_of_gt hR]
        linarith
      linarith
    push Not at hneg
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    set ρ : ℝ := min (R / 2) (δ / (2 * ‖g‖))
    have hρ_pos : 0 < ρ := lt_min (half_pos hR) (div_pos hδ (by positivity))
    set R' : ℝ := R - ρ
    have hR'_pos : 0 < R' := by have : ρ ≤ R / 2 := min_le_left _ _; linarith
    have hR'_lt : R' < R := by linarith
    have hex : ∃ x : E, x ≠ 0 ∧ (‖g‖ - δ / (2 * R)) * ‖x‖ < ‖g x‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖g‖ ≤ ‖g‖ - δ / (2 * R) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hneg) fun x => ?_
        by_cases hx : x = 0
        · simp [hx]
        · exact hall x hx
      have : 0 < δ / (2 * R) := by positivity
      linarith
    obtain ⟨x, hx, hxt⟩ := hex
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hgx_pos : 0 < ‖g x‖ := lt_trans (mul_pos hneg hx_pos) hxt
    let α : ℂ := starRingEnd ℂ (g x) / (‖g x‖ : ℂ)
    let w : E := ((R' : ℂ) * α / (‖x‖ : ℂ)) • x
    refine ⟨w, ?_, ?_⟩
    · have hα : ‖α‖ = 1 := by
        simp only [α, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hgx_pos)]
        exact div_self (ne_of_gt hgx_pos)
      rw [norm_smul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR'_pos), Real.norm_of_nonneg (le_of_lt hx_pos),
        hα, mul_one, div_mul_cancel₀ _ (ne_of_gt hx_pos)]
      exact hR'_lt
    · have hgw : g w = ((R' * (‖g x‖ / ‖x‖) : ℝ) : ℂ) := by
        simp only [w, α, map_smul, smul_eq_mul]
        have h1 : starRingEnd ℂ (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hne1 : (‖g x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hgx_pos)
        have hne2 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
        calc ((R' : ℂ) * (starRingEnd ℂ (g x) / ↑‖g x‖) / ↑‖x‖) * g x
            = (R' : ℂ) * (starRingEnd ℂ (g x) * g x) / (↑‖g x‖ * ↑‖x‖) := by ring
          _ = (R' : ℂ) * ((‖g x‖ ^ 2 : ℝ) : ℂ) / (↑‖g x‖ * ↑‖x‖) := by rw [h1]
          _ = ((R' * (‖g x‖ / ‖x‖) : ℝ) : ℂ) := by push_cast; field_simp [hne1, hne2]
      rw [hgw, Complex.ofReal_re]
      have hdiv : ‖g‖ - δ / (2 * R) < ‖g x‖ / ‖x‖ := (lt_div_iff₀ hx_pos).mpr hxt
      have hρ_le : ρ * ‖g‖ ≤ δ / 2 := by
        have hle : ρ ≤ δ / (2 * ‖g‖) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hg_pos)
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hg_pos)] at hmul
      have hR'_mul : R' * (δ / (2 * R)) ≤ δ / 2 := by
        have h1 : R' / R ≤ 1 := (div_le_one hR).mpr (le_of_lt hR'_lt)
        have : R' * (δ / (2 * R)) = (R' / R) * (δ / 2) := by ring
        rw [this]
        nlinarith
      nlinarith
  have hsep_ge : (r₁ + ε) * ‖g₁‖ + (r₂ + ε) * ‖g₂‖ ≤ ((-g₁) a₁ + (-g₂) a₂ + lam * ζ).re := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨w₁, hw₁, hg₁w⟩ := hnorm_lb g₁ (r₁ + ε) (by linarith) (δ / 2) (half_pos hδ)
    obtain ⟨w₂, hw₂, hg₂w⟩ := hnorm_lb g₂ (r₂ + ε) (by linarith) (δ / 2) (half_pos hδ)
    have hmem_s : (a₁ - v₀ + w₁, a₂ - v₀ + w₂) ∈ s :=
      ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hw₁,
       by simpa [Metric.mem_ball, dist_eq_norm] using hw₂⟩
    have hneg := hφs_neg _ hmem_s
    rw [hφ_eq] at hneg
    have hsum_v₀ : (-g₁) v₀ + (-g₂) v₀ + lam * ζ = 0 := by
      have := congr_arg (fun f : StrongDual ℂ E => f v₀) hsum_neg
      simpa [hv₀] using this
    have hrew : (g₁ (a₁ - v₀ + w₁) + g₂ (a₂ - v₀ + w₂)).re =
        -((-g₁) a₁ + (-g₂) a₂ + lam * ζ).re + (g₁ w₁).re + (g₂ w₂).re := by
      have hC : g₁ (a₁ - v₀ + w₁) + g₂ (a₂ - v₀ + w₂) =
          -((-g₁) a₁ + (-g₂) a₂ + lam * ζ) + g₁ w₁ + g₂ w₂ := by
        simp only [map_add, map_sub, neg_apply]
        simp only [neg_apply] at hsum_v₀
        linear_combination hsum_v₀
      rw [hC]
      simp [Complex.add_re, Complex.neg_re]
    rw [hrew] at hneg
    linarith
  have hdual_le := two_ball_dual_ineq hbwip he hr₁ hr₂ hdist hζ₁ hζ₂ hsum_neg
  rw [norm_neg, norm_neg] at hdual_le
  have hpos_g : 0 < ‖g₁‖ + ‖g₂‖ := by
    by_contra hle
    push Not at hle
    have h1 : g₁ = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg g₂]) (norm_nonneg g₁))
    have h2 : g₂ = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg g₁]) (norm_nonneg g₂))
    have hmem_s : (a₁ - v₀, a₂ - v₀) ∈ s :=
      ⟨Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith)⟩
    have hlt := hφs_neg _ hmem_s
    rw [hφ_eq, h1, h2] at hlt
    simp at hlt
  nlinarith

end Lifts

end MO132610

namespace MO132610

section ExtremePoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The smallest algebraic face of the closed unit ball `B_E` containing `x`. -/
def algFace (x : E) : Set E :=
  {y : E | ‖y‖ ≤ 1 ∧ ∃ (z : E) (t : ℝ), ‖z‖ ≤ 1 ∧ 0 < t ∧ t < 1 ∧ x = t • y + (1 - t) • z}

lemma self_mem_algFace {x : E} (hx : ‖x‖ ≤ 1) : x ∈ algFace x :=
  ⟨hx, x, 1 / 2, hx, by norm_num, by norm_num, by rw [← add_smul]; norm_num⟩

lemma norm_le_one_of_mem_algFace {x y : E} (hy : y ∈ algFace x) : ‖y‖ ≤ 1 := hy.1

lemma algFace_subset_of_mem {x y : E} (hy : y ∈ algFace x) : algFace y ⊆ algFace x := by
  intro u hu
  rcases hy with ⟨_, z, t, hz, ht0, ht1, hx⟩
  rcases hu with ⟨hu1, v, s, hv, hs0, hs1, hy_eq⟩
  refine ⟨hu1, ?_⟩
  have hts0 : 0 < t * s := mul_pos ht0 hs0
  have hts1 : t * s < 1 := by nlinarith
  have hden_pos : 0 < 1 - t * s := sub_pos.mpr hts1
  let w : E := ((t * (1 - s) / (1 - t * s)) : ℝ) • v + (((1 - t) / (1 - t * s)) : ℝ) • z
  have hw1 : ‖w‖ ≤ 1 := by
    have hc1 : 0 ≤ t * (1 - s) / (1 - t * s) := div_nonneg (by nlinarith) (le_of_lt hden_pos)
    have hc2 : 0 ≤ (1 - t) / (1 - t * s) := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hsum : t * (1 - s) / (1 - t * s) + (1 - t) / (1 - t * s) = 1 := by
      field_simp [ne_of_gt hden_pos]; ring
    calc ‖w‖ ≤ ‖(t * (1 - s) / (1 - t * s)) • v‖ + ‖((1 - t) / (1 - t * s)) • z‖ :=
          norm_add_le _ _
      _ = (t * (1 - s) / (1 - t * s)) * ‖v‖ + ((1 - t) / (1 - t * s)) * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2]
      _ ≤ (t * (1 - s) / (1 - t * s)) * 1 + ((1 - t) / (1 - t * s)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hv hc1) (mul_le_mul_of_nonneg_left hz hc2)
      _ = 1 := by linarith
  refine ⟨w, t * s, hw1, hts0, hts1, ?_⟩
  have h1 : (1 - t * s) • w = (t * (1 - s)) • v + (1 - t) • z := by
    simp only [w, smul_add, smul_smul, mul_div_cancel₀ _ (ne_of_gt hden_pos)]
  rw [h1, hx, hy_eq, smul_add, smul_smul, smul_smul, add_assoc]

/-- Strict convexity of the closed unit disc in `ℂ`: a unimodular complex number
cannot be a strict convex combination of two distinct points of the closed unit disc. -/
lemma complex_unit_extreme {w u v : ℂ} {t : ℝ}
    (hw : ‖w‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ht0 : 0 < t) (ht1 : t < 1) (heq : w = (t : ℂ) * u + ((1 - t : ℝ) : ℂ) * v) :
    u = w := by
  have hnorm_u : ‖u‖ = 1 := by
    have hle : 1 ≤ t * ‖u‖ + (1 - t) * ‖v‖ := by
      calc (1 : ℝ) = ‖w‖ := hw.symm
        _ = ‖(t : ℂ) * u + ((1 - t : ℝ) : ℂ) * v‖ := by rw [heq]
        _ ≤ ‖(t : ℂ) * u‖ + ‖((1 - t : ℝ) : ℂ) * v‖ := norm_add_le _ _
        _ = t * ‖u‖ + (1 - t) * ‖v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht0), Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hnorm_v : ‖v‖ = 1 := by
    have hle : 1 ≤ t * ‖u‖ + (1 - t) * ‖v‖ := by
      calc (1 : ℝ) = ‖w‖ := hw.symm
        _ = ‖(t : ℂ) * u + ((1 - t : ℝ) : ℂ) * v‖ := by rw [heq]
        _ ≤ ‖(t : ℂ) * u‖ + ‖((1 - t : ℝ) : ℂ) * v‖ := norm_add_le _ _
        _ = t * ‖u‖ + (1 - t) * ‖v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht0), Real.norm_of_nonneg (by linarith)]
    nlinarith
  have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
  have h2 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm_u]; norm_num
  have h3 : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm_v]; norm_num
  have hexp : Complex.normSq ((t : ℂ) * u + ((1 - t : ℝ) : ℂ) * v) =
      t ^ 2 * Complex.normSq u + (1 - t) ^ 2 * Complex.normSq v +
      2 * t * (1 - t) * (u * starRingEnd ℂ v).re := by
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal]
    have hre : (((t : ℂ) * u) * starRingEnd ℂ (((1 - t : ℝ) : ℂ) * v)).re =
        t * (1 - t) * (u * starRingEnd ℂ v).re := by
      simp only [map_mul, Complex.conj_ofReal]
      have hrew : (t : ℂ) * u * (((1 - t : ℝ) : ℂ) * starRingEnd ℂ v) =
          ((t * (1 - t) : ℝ) : ℂ) * (u * starRingEnd ℂ v) := by push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
    rw [hre]
    ring
  rw [← heq, h1, h2, h3] at hexp
  have hpos2 : 0 < 2 * t * (1 - t) := by nlinarith
  have hfac : 2 * t * (1 - t) * (1 - (u * starRingEnd ℂ v).re) = 0 := by linarith
  have hsub0 : 1 - (u * starRingEnd ℂ v).re = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos2)
  have huv_re : (u * starRingEnd ℂ v).re = 1 := by linarith
  have hsub : Complex.normSq (u - v) = 0 := by
    rw [Complex.normSq_sub, h2, h3, huv_re]; ring
  have huv : u = v := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hsub)
  rw [heq, ← huv]
  push_cast
  ring

lemma eval_eq_of_mem_algFace {e : StrongDual ℂ E} (he : ‖e‖ ≤ 1)
    {x y : E} (hx : ‖e x‖ = 1) (hy : y ∈ algFace x) :
    e y = e x := by
  rcases hy with ⟨hy1, z, t, hz1, ht0, ht1, hxeq⟩
  have hey : ‖e y‖ ≤ 1 := le_trans (e.le_opNorm y) (by nlinarith [norm_nonneg y])
  have hez : ‖e z‖ ≤ 1 := le_trans (e.le_opNorm z) (by nlinarith [norm_nonneg z])
  have he_comb : e x = (t : ℂ) * e y + ((1 - t : ℝ) : ℂ) * e z := by
    conv_lhs => rw [hxeq]
    change e ((t : ℂ) • y + ((1 - t : ℝ) : ℂ) • z) = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact complex_unit_extreme hx hey hez ht0 ht1 he_comb

lemma exists_chord_of_not_extreme {x : E} (hx : ‖x‖ ≤ 1)
    (hnot : x ∉ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) :
    ∃ v : E, v ≠ 0 ∧ ‖x + v‖ ≤ 1 ∧ ‖x - v‖ ≤ 1 := by
  rw [mem_extremePoints_iff_left] at hnot
  push Not at hnot
  have hxB : x ∈ Metric.closedBall (0 : E) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  obtain ⟨y, hyB, z, hzB, ⟨a, b, ha, hb, hab, hcomb⟩, hyx⟩ := hnot hxB
  have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hyB
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzB
  set δ : ℝ := min a b
  have hδ_pos : 0 < δ := lt_min ha hb
  have hδa : δ ≤ a := min_le_left a b
  have hδb : δ ≤ b := min_le_right a b
  let v : E := δ • (y - z)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hyz : y - z = 0 := (smul_eq_zero.mp h0).resolve_left (ne_of_gt hδ_pos)
    have hyz' : y = z := sub_eq_zero.mp hyz
    apply hyx
    rw [← hcomb, ← hyz', ← add_smul, hab, one_smul]
  have hplus : ‖x + v‖ ≤ 1 := by
    have hrew : x + v = (a + δ) • y + (b - δ) • z := by
      simp only [← hcomb, v, smul_sub, add_smul, sub_smul]; abel
    rw [hrew]
    calc ‖(a + δ) • y + (b - δ) • z‖
        ≤ ‖(a + δ) • y‖ + ‖(b - δ) • z‖ := norm_add_le _ _
      _ = (a + δ) * ‖y‖ + (b - δ) * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ (a + δ) * 1 + (b - δ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hy1 (by linarith))
            (mul_le_mul_of_nonneg_left hz1 (by linarith))
      _ = 1 := by linarith
  have hminus : ‖x - v‖ ≤ 1 := by
    have hrew : x - v = (a - δ) • y + (b + δ) • z := by
      simp only [← hcomb, v, smul_sub, add_smul, sub_smul]; abel
    rw [hrew]
    calc ‖(a - δ) • y + (b + δ) • z‖
        ≤ ‖(a - δ) • y‖ + ‖(b + δ) • z‖ := norm_add_le _ _
      _ = (a - δ) * ‖y‖ + (b + δ) * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ (a - δ) * 1 + (b + δ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hy1 (by linarith))
            (mul_le_mul_of_nonneg_left hz1 (by linarith))
      _ = 1 := by linarith
  exact ⟨v, hv_ne, hplus, hminus⟩

lemma algFace_eq_of_chord {x v : E} (hp : ‖x + v‖ ≤ 1) (hm : ‖x - v‖ ≤ 1)
    {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    algFace (x + t • v) = algFace x := by
  have hx1 : ‖x‖ ≤ 1 := by
    have hrew : x = (1 / 2 : ℝ) • (x + v) + (1 / 2 : ℝ) • (x - v) := by module
    rw [hrew]
    calc ‖(1 / 2 : ℝ) • (x + v) + (1 / 2 : ℝ) • (x - v)‖
        ≤ ‖(1 / 2 : ℝ) • (x + v)‖ + ‖(1 / 2 : ℝ) • (x - v)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖x + v‖ + (1 / 2) * ‖x - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := by linarith
      _ = 1 := by norm_num
  have hxt1 : ‖x + t • v‖ ≤ 1 := by
    have hrew : x + t • v = ((1 + t) / 2 : ℝ) • (x + v) + ((1 - t) / 2 : ℝ) • (x - v) := by
      rw [smul_add, smul_sub]
      calc x + t • v = ((1 + t) / 2 + (1 - t) / 2 : ℝ) • x + ((1 + t) / 2 - (1 - t) / 2 : ℝ) • v := by
            congr 1
            · rw [show (1 + t) / 2 + (1 - t) / 2 = (1 : ℝ) by ring, one_smul]
            · rw [show (1 + t) / 2 - (1 - t) / 2 = t by ring]
        _ = _ := by rw [add_smul, sub_smul]; abel
    rw [hrew]
    calc ‖((1 + t) / 2 : ℝ) • (x + v) + ((1 - t) / 2 : ℝ) • (x - v)‖
        ≤ ‖((1 + t) / 2 : ℝ) • (x + v)‖ + ‖((1 - t) / 2 : ℝ) • (x - v)‖ := norm_add_le _ _
      _ = ((1 + t) / 2) * ‖x + v‖ + ((1 - t) / 2) * ‖x - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ ((1 + t) / 2) * 1 + ((1 - t) / 2) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
            (mul_le_mul_of_nonneg_left hm (by linarith))
      _ = 1 := by ring
  by_cases ht0 : t = 0
  · simp [ht0]
  have hmem1 : x + t • v ∈ algFace x := by
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · refine ⟨hxt1, x + v, (1 - t)⁻¹, hp, inv_pos.mpr (by linarith),
        (inv_lt_one₀ (by linarith)).mpr (by linarith), ?_⟩
      have hne : 1 - t ≠ 0 := by linarith
      have hc1 : (1 - t)⁻¹ + (1 - (1 - t)⁻¹) = (1 : ℝ) := by ring
      have hc2 : (1 - t)⁻¹ * t + (1 - (1 - t)⁻¹) = (0 : ℝ) := by field_simp [hne]; ring
      rw [smul_add, smul_add, smul_smul]
      calc x = (1 : ℝ) • x + (0 : ℝ) • v := by simp
        _ = ((1 - t)⁻¹ + (1 - (1 - t)⁻¹)) • x + ((1 - t)⁻¹ * t + (1 - (1 - t)⁻¹)) • v := by
            rw [hc1, hc2]
        _ = _ := by rw [add_smul, add_smul]; abel
    · refine ⟨hxt1, x - v, (1 + t)⁻¹, hm, inv_pos.mpr (by linarith),
        (inv_lt_one₀ (by linarith)).mpr (by linarith), ?_⟩
      have hne : 1 + t ≠ 0 := by linarith
      have hc1 : (1 + t)⁻¹ + (1 - (1 + t)⁻¹) = (1 : ℝ) := by ring
      have hc2 : (1 + t)⁻¹ * t - (1 - (1 + t)⁻¹) = (0 : ℝ) := by field_simp [hne]; ring
      rw [smul_add, smul_sub, smul_smul]
      calc x = (1 : ℝ) • x + (0 : ℝ) • v := by simp
        _ = ((1 + t)⁻¹ + (1 - (1 + t)⁻¹)) • x + ((1 + t)⁻¹ * t - (1 - (1 + t)⁻¹)) • v := by
            rw [hc1, hc2]
        _ = _ := by module
  have hmem2 : x ∈ algFace (x + t • v) := by
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · refine ⟨hx1, x - v, 1 + t, hm, by linarith, by linarith, ?_⟩
      rw [smul_sub]
      calc x + t • v = ((1 + t) + (1 - (1 + t))) • x + (-(1 - (1 + t))) • v := by
            rw [show (1 + t) + (1 - (1 + t)) = (1 : ℝ) by ring,
              show -(1 - (1 + t)) = t by ring, one_smul]
        _ = _ := by rw [add_smul, neg_smul]; abel
    · refine ⟨hx1, x + v, 1 - t, hp, by linarith, by linarith, ?_⟩
      rw [smul_add]
      calc x + t • v = ((1 - t) + (1 - (1 - t))) • x + (1 - (1 - t)) • v := by
            rw [show (1 - t) + (1 - (1 - t)) = (1 : ℝ) by ring,
              show 1 - (1 - t) = t by ring, one_smul]
        _ = _ := by rw [add_smul]; abel
  exact Set.Subset.antisymm (algFace_subset_of_mem hmem1) (algFace_subset_of_mem hmem2)

/-- Specialization of `general_two_ball_lift` to Kania--Lewicki Lemma 4.2. -/
lemma lift_for_saturation [Nontrivial E] (hbwip : HasBWIP E)
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1))
    {x : E} (hx : ‖x‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : ‖e x‖ ≤ p) {θ : ℂ} (hθ : ‖θ‖ = 1) (hex : e x = (‖e x‖ : ℂ) * θ)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E,
      e v = ((‖e x‖ : ℂ) + (s : ℂ) * Complex.I * (Real.sqrt (1 - p ^ 2) : ℂ)) * θ ∧
      ‖v‖ ≤ 1 + ε ∧
      ‖v - x‖ ≤ Real.sqrt (1 - p ^ 2) + ε := by
  set d : ℝ := Real.sqrt (1 - p ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd_sq : d ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let ζ : ℂ := ((‖e x‖ : ℂ) + (s : ℂ) * Complex.I * (d : ℂ)) * θ
  have hζ1 : ‖ζ - e 0‖ ≤ 1 := by
    rw [map_zero, sub_zero]
    have hnsq : ‖ζ‖ ^ 2 ≤ 1 ^ 2 := by
      simp only [ζ, norm_mul, hθ, mul_one]
      rw [← Complex.normSq_eq_norm_sq]
      have hre : ((‖e x‖ : ℂ) + (s : ℂ) * Complex.I * (d : ℂ)).re = ‖e x‖ := by simp
      have him : ((‖e x‖ : ℂ) + (s : ℂ) * Complex.I * (d : ℂ)).im = s * d := by simp
      rw [Complex.normSq_apply, hre, him]
      have hmul : s * d * (s * d) = s ^ 2 * d ^ 2 := by ring
      rw [hmul, hs_sq, one_mul, hd_sq]
      nlinarith [norm_nonneg (e x)]
    nlinarith [norm_nonneg ζ]
  have hζ2 : ‖ζ - e x‖ ≤ d := by
    have hrew : ζ - e x = ((s : ℂ) * Complex.I * (d : ℂ)) * θ := by
      dsimp only [ζ]
      conv_lhs => arg 2; rw [hex]
      ring
    rw [hrew, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, hθ, Real.norm_eq_abs, hs_abs, Real.norm_of_nonneg (le_of_lt hd_pos)]
    simp
  have hdist : ‖(0 : E) - x‖ ≤ 1 + d := by
    rw [zero_sub, norm_neg]
    linarith
  obtain ⟨v, hv_eq, hv1, hv2⟩ :=
    general_two_ball_lift hbwip he 0 x zero_lt_one hd_pos hdist ζ hζ1 hζ2 hε
  refine ⟨v, hv_eq, ?_, hv2⟩
  simpa using hv1

/-- Simultaneous rescaling / saturation theorem (Kania--Lewicki Theorem 4.3). -/
theorem saturation [Nontrivial E] (hbwip : HasBWIP E)
    {x : E} (hx : ‖x‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : Set (StrongDual ℂ E))
    (hS : ∀ e ∈ S, e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1) ∧ ‖e x‖ ≤ p) :
    ∃ y : E,
      ‖y‖ ≤ 1 ∧
      (∀ e ∈ S, e y = ((p⁻¹ : ℝ) : ℂ) * e x) ∧
      ‖y - x‖ ≤ 1 - p ∧
      ‖p • y - x‖ ≤ 1 - p ∧
      ‖y - (2 : ℝ) • x‖ ≤ 1 ∧
      y ∈ algFace x ∧
      ∃ z : E, ‖z‖ ≤ 1 ∧ x = p • y + (1 - p) • z := by
  classical
  set d : ℝ := Real.sqrt (1 - p ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd_le_one : d ≤ 1 := by
    have hsq : d ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith [Real.sqrt_nonneg (1 - p ^ 2)]
  let θ : S → ℂ := fun e => if e.1 x = 0 then 1 else e.1 x / (‖e.1 x‖ : ℂ)
  have hθ_norm : ∀ e : S, ‖θ e‖ = 1 := by
    intro e
    by_cases h : e.1 x = 0
    · simp [θ, h]
    · simp only [θ, h, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
  have hθ_eq : ∀ e : S, e.1 x = (‖e.1 x‖ : ℂ) * θ e := by
    intro e
    by_cases h : e.1 x = 0
    · simp [h]
    · simp only [θ, h, ↓reduceIte]
      have hne : (‖e.1 x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      field_simp [hne]
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by simp only [ε]; positivity
  have hε_le_one : ∀ k, ε k ≤ 1 := fun k => by
    simp only [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let ρ : ℕ → ℝ := fun k => Real.sqrt (2 * ε k + (ε k) ^ 2)
  have hρ_nonneg : ∀ k, 0 ≤ ρ k := fun k => Real.sqrt_nonneg _
  have hρ_le : ∀ k, ρ k ≤ Real.sqrt 3 := fun k => by
    apply Real.sqrt_le_sqrt
    have h1 := hε_pos k
    have h2 := hε_le_one k
    nlinarith
  have hρ_tendsto : Filter.Tendsto ρ Filter.atTop (nhds 0) := by
    have hε_t : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    have hinner : Filter.Tendsto (fun k => 2 * ε k + (ε k) ^ 2) Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (2 : ℝ)).mul hε_t).add (hε_t.pow 2)
      simpa using this
    simpa only [ρ, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hinner
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn : ∀ b, sgn b = 1 ∨ sgn b = -1 := by
    intro b; cases b <;> simp [sgn]
  have hlift : ∀ (e : S) (b : Bool) (k : ℕ), ∃ v : E,
      e.1 v = ((‖e.1 x‖ : ℂ) + (sgn b : ℂ) * Complex.I * (d : ℂ)) * θ e ∧
      ‖v‖ ≤ 1 + ε k ∧
      ‖v - x‖ ≤ d + ε k := fun e b k =>
    lift_for_saturation hbwip (hS e.1 e.2).1 hx hp0 hp1 (hS e.1 e.2).2
      (hθ_norm e) (hθ_eq e) (sgn b) (hsgn b) (hε_pos k)
  choose v hv_eq hv_norm hv_dist using hlift
  let ι : Type := Fin 4 ⊕ (S × Bool × ℕ)
  let c : ι → E
    | Sum.inl 0 => 0
    | Sum.inl 1 => (2 : ℝ) • x
    | Sum.inl 2 => x
    | Sum.inl 3 => (p⁻¹ : ℝ) • x
    | Sum.inr ⟨e, b, k⟩ => (p⁻¹ : ℝ) • v e b k
  let rad : ι → ℝ
    | Sum.inl 0 => 1
    | Sum.inl 1 => 1
    | Sum.inl 2 => 1 - p
    | Sum.inl 3 => (1 - p) / p
    | Sum.inr ⟨_, _, k⟩ => (d + ρ k) / p
  have hrad0 : ∀ i, 0 ≤ rad i := by
    rintro (j | ⟨e, b, k⟩)
    · fin_cases j <;> dsimp [rad]
      · norm_num
      · norm_num
      · linarith
      · exact div_nonneg (by linarith) (le_of_lt hp0)
    · exact div_nonneg (add_nonneg (le_of_lt hd_pos) (hρ_nonneg k)) (le_of_lt hp0)
  set R : ℝ := max 1 (max ((1 - p) / p) ((d + Real.sqrt 3) / p))
  have hradR : ∀ i, rad i ≤ R := by
    rintro (j | ⟨e, b, k⟩)
    · fin_cases j <;> dsimp [rad]
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      exact div_le_div_of_nonneg_right (add_le_add le_rfl (hρ_le k)) (le_of_lt hp0)
  have hwip : HasWIP c rad := by
    intro f hf
    set a : ℂ := f x
    have ha : ‖a‖ ≤ 1 := by
      calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hf hx (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨wClip p a, Set.mem_iInter.mpr ?_⟩
    rintro (j | ⟨e, b, k⟩)
    · fin_cases j <;> dsimp [c, rad] <;> rw [Metric.mem_closedBall, dist_eq_norm]
      · simpa [map_zero, sub_zero] using wClip_norm_le_one p hp0 a
      · have h2 : f ((2 : ℝ) • x) = 2 * a := by
          change f ((2 : ℂ) • x) = _; rw [map_smul, smul_eq_mul]
        rw [h2]
        exact wClip_sub_two_mul_norm_le_one p hp0 hp1 a ha
      · exact wClip_sub_norm_le p hp0 hp1 a ha
      · have hp_ev : f ((p⁻¹ : ℝ) • x) = ((p⁻¹ : ℝ) : ℂ) * a := by
          change f (((p⁻¹ : ℝ) : ℂ) • x) = _; rw [map_smul, smul_eq_mul]
        rw [hp_ev]
        exact wClip_sub_div_norm_le p hp0 hp1 a ha
    · dsimp [c, rad]
      rw [Metric.mem_closedBall, dist_eq_norm]
      let c2 : Bool → ℂ := fun t => if t then 0 else a
      let r2 : Bool → ℝ := fun t => if t then 1 else d
      have hr20 : ∀ t, 0 ≤ r2 t := fun t => by cases t <;> simp [r2, le_of_lt hd_pos]
      have hr2R : ∀ t, r2 t ≤ 1 := fun t => by cases t <;> simp [r2, hd_le_one]
      have hA : (⋂ t : Bool, Metric.closedBall (c2 t) (r2 t)).Nonempty := by
        refine ⟨a, Set.mem_iInter.mpr fun t => ?_⟩
        cases t
        · simp [c2, r2, Metric.mem_closedBall, le_of_lt hd_pos]
        · simpa [c2, r2, Metric.mem_closedBall, dist_zero_right] using ha
      have hfv : ∀ t : Bool, f (v e b k) ∈ Metric.closedBall (c2 t) (r2 t + ε k) := by
        intro t
        cases t
        · simp only [c2, r2, Bool.false_eq_true, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm, a]
          rw [← map_sub]
          calc ‖f (v e b k - x)‖ ≤ ‖f‖ * ‖v e b k - x‖ := f.le_opNorm _
            _ ≤ 1 * (d + ε k) := mul_le_mul hf (hv_dist e b k) (norm_nonneg _) zero_le_one
            _ = d + ε k := one_mul _
        · simp only [c2, r2, ↓reduceIte, Metric.mem_closedBall, dist_zero_right]
          calc ‖f (v e b k)‖ ≤ ‖f‖ * ‖v e b k‖ := f.le_opNorm _
            _ ≤ 1 * (1 + ε k) := mul_le_mul hf (hv_norm e b k) (norm_nonneg _) zero_le_one
            _ = 1 + ε k := one_mul _
      obtain ⟨bk, hbkA, hbk_dist⟩ :=
        disc_stability c2 r2 1 (ε k) zero_le_one (le_of_lt (hε_pos k)) hr20 hr2R hA
          (f (v e b k)) hfv
      have hbk1 : ‖bk‖ ≤ 1 := by
        simpa [c2, r2, Metric.mem_closedBall, dist_zero_right] using Set.mem_iInter.mp hbkA true
      have hbk2 : ‖bk - a‖ ≤ d := by
        simpa [c2, r2, Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hbkA false
      have hclip : ‖bk - qClip p a‖ ≤ d := clipping_mem p hp0 hp1 a bk ha hbk1 hbk2
      have hfv_q : ‖qClip p a - f (v e b k)‖ ≤ d + ρ k := by
        calc ‖qClip p a - f (v e b k)‖
            = ‖(qClip p a - bk) + (bk - f (v e b k))‖ := by ring_nf
          _ ≤ ‖qClip p a - bk‖ + ‖bk - f (v e b k)‖ := norm_add_le _ _
          _ = ‖bk - qClip p a‖ + ‖f (v e b k) - bk‖ := by
              rw [norm_sub_rev (qClip p a) bk, norm_sub_rev bk (f (v e b k))]
          _ ≤ d + ρ k := add_le_add hclip (by simpa [ρ] using hbk_dist)
      have hpv : f ((p⁻¹ : ℝ) • v e b k) = ((p⁻¹ : ℝ) : ℂ) * f (v e b k) := by
        change f (((p⁻¹ : ℝ) : ℂ) • v e b k) = _; rw [map_smul, smul_eq_mul]
      rw [hpv]
      have hrew : wClip p a - ((p⁻¹ : ℝ) : ℂ) * f (v e b k) =
          ((p⁻¹ : ℝ) : ℂ) * (qClip p a - f (v e b k)) := by
        simp only [wClip]; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp0)),
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hfv_q (inv_nonneg.mpr (le_of_lt hp0))
  have hR_nonneg : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨y, hy_mem⟩ := hbwip ι c rad R hR_nonneg hrad0 hradR hwip
  have hy : ∀ i, ‖y - c i‖ ≤ rad i := fun i => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hy_mem i
  have hy1 : ‖y‖ ≤ 1 := by simpa [c, rad] using hy (Sum.inl 0)
  have hy2x : ‖y - (2 : ℝ) • x‖ ≤ 1 := by simpa [c, rad] using hy (Sum.inl 1)
  have hyx : ‖y - x‖ ≤ 1 - p := by simpa [c, rad] using hy (Sum.inl 2)
  have hpyx : ‖p • y - x‖ ≤ 1 - p := by
    have h3 : ‖y - (p⁻¹ : ℝ) • x‖ ≤ (1 - p) / p := by simpa [c, rad] using hy (Sum.inl 3)
    have hrew : p • y - x = p • (y - (p⁻¹ : ℝ) • x) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hp0), one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (le_of_lt hp0)]
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hp0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hp0)] at hmul
  have hy_vals : ∀ e ∈ S, e y = ((p⁻¹ : ℝ) : ℂ) * e x := by
    intro e heS
    let eS : S := ⟨e, heS⟩
    have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall (hS e heS).1
    have hbound : ∀ (b : Bool) (k : ℕ),
        ‖(p : ℂ) * e y - ((‖e x‖ : ℂ) + (sgn b : ℂ) * Complex.I * (d : ℂ)) * θ eS‖ ≤ d + ρ k := by
      intro b k
      have hk : ‖y - (p⁻¹ : ℝ) • v eS b k‖ ≤ (d + ρ k) / p := by
        simpa [c, rad] using hy (Sum.inr ⟨eS, b, k⟩)
      have hp_vy : ‖p • y - v eS b k‖ ≤ d + ρ k := by
        have hrew : p • y - v eS b k = p • (y - (p⁻¹ : ℝ) • v eS b k) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hp0), one_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg (le_of_lt hp0)]
        have hmul := mul_le_mul_of_nonneg_left hk (le_of_lt hp0)
        rwa [mul_div_cancel₀ _ (ne_of_gt hp0)] at hmul
      have hev : (p : ℂ) * e y - ((‖e x‖ : ℂ) + (sgn b : ℂ) * Complex.I * (d : ℂ)) * θ eS =
          e (p • y - v eS b k) := by
        rw [map_sub]
        have h1 : e (p • y) = (p : ℂ) * e y := by
          change e ((p : ℂ) • y) = _; rw [map_smul, smul_eq_mul]
        rw [h1, hv_eq eS b k]
      rw [hev]
      calc ‖e (p • y - v eS b k)‖ ≤ ‖e‖ * ‖p • y - v eS b k‖ := e.le_opNorm _
        _ = ‖p • y - v eS b k‖ := by rw [he_norm, one_mul]
        _ ≤ d + ρ k := hp_vy
    have hlim : ∀ b : Bool,
        ‖(p : ℂ) * e y - ((‖e x‖ : ℂ) + (sgn b : ℂ) * Complex.I * (d : ℂ)) * θ eS‖ ≤ d := by
      intro b
      have ht : Filter.Tendsto (fun k => d + ρ k) Filter.atTop (nhds d) := by
        simpa using tendsto_const_nhds.add hρ_tendsto
      exact ge_of_tendsto' ht (hbound b)
    have hplus : ‖(p : ℂ) * e y - ((‖e x‖ : ℂ) + Complex.I * (d : ℂ)) * θ eS‖ ≤ d := by
      simpa [sgn] using hlim true
    have hminus : ‖(p : ℂ) * e y - ((‖e x‖ : ℂ) - Complex.I * (d : ℂ)) * θ eS‖ ≤ d := by
      have h := hlim false
      simp only [sgn, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one] at h
      convert h using 2
      ring
    have huniq := tangent_discs_unique ‖e x‖ d (θ eS) ((p : ℂ) * e y) (hθ_norm eS) hplus hminus
    have hpey : (p : ℂ) * e y = e x := by rw [huniq, ← hθ_eq eS]
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp0)
    calc e y = ((p⁻¹ : ℝ) : ℂ) * ((p : ℂ) * e y) := by push_cast; field_simp [hpC]
      _ = ((p⁻¹ : ℝ) : ℂ) * e x := by rw [hpey]
  let z : E := ((1 - p)⁻¹ : ℝ) • (x - p • y)
  have hz1 : ‖z‖ ≤ 1 := by
    have h1p : 0 < 1 - p := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h1p)), norm_sub_rev]
    rw [inv_mul_le_iff₀ h1p, mul_one]
    exact hpyx
  have hdecomp : x = p • y + (1 - p) • z := by
    simp only [z, smul_smul, mul_inv_cancel₀ (show 1 - p ≠ 0 by linarith), one_smul]
    abel
  have hy_face : y ∈ algFace x := ⟨hy1, z, p, hz1, hp0, hp1, hdecomp⟩
  exact ⟨y, hy1, hy_vals, hyx, hpyx, hy2x, hy_face, z, hz1, hdecomp⟩

/-- Strict facial descent at any non-extreme point of `B_E` (Kania--Lewicki Lemma 5.1). -/
lemma strict_descent [Nontrivial E] (hbwip : HasBWIP E)
    {x : E} (hx : ‖x‖ ≤ 1)
    (hnot : x ∉ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) :
    ∃ y : E, y ∈ algFace x ∧ algFace y ⊂ algFace x := by
  obtain ⟨v, hv_ne, hp, hm⟩ := exists_chord_of_not_extreme hx hnot
  obtain ⟨e, he_ext, hev_ne⟩ := exists_extreme_dual_ne_zero hv_ne
  have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he_ext
  set a : ℂ := e x
  set b : ℂ := e v
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hev_ne
  have hap : ‖a + b‖ ≤ 1 := by
    rw [← map_add]
    calc ‖e (x + v)‖ ≤ ‖e‖ * ‖x + v‖ := e.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul (le_of_eq he_norm) hp (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have ham : ‖a - b‖ ≤ 1 := by
    rw [← map_sub]
    calc ‖e (x - v)‖ ≤ ‖e‖ * ‖x - v‖ := e.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul (le_of_eq he_norm) hm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hchord_lt : ∀ t : ℝ, -1 < t → t < 1 → ‖a + (t : ℂ) * b‖ < 1 := by
    intro t ht1 ht2
    have hsq_p : Complex.normSq (a + b) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (a + b)]
    have hsq_m : Complex.normSq (a - b) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (a - b)]
    have hexp : Complex.normSq (a + (t : ℂ) * b) =
        ((1 + t) / 2) * Complex.normSq (a + b) + ((1 - t) / 2) * Complex.normSq (a - b) -
        (1 - t ^ 2) * Complex.normSq b := by
      rw [Complex.normSq_add, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul,
        Complex.normSq_ofReal]
      have hre : (a * starRingEnd ℂ ((t : ℂ) * b)).re = t * (a * starRingEnd ℂ b).re := by
        simp only [map_mul, Complex.conj_ofReal]
        have hrew : a * ((t : ℂ) * starRingEnd ℂ b) = (t : ℂ) * (a * starRingEnd ℂ b) := by ring
        rw [hrew, Complex.re_ofReal_mul]
      rw [hre]
      ring
    have hbn : 0 < Complex.normSq b := by rw [Complex.normSq_eq_norm_sq]; positivity
    have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith
    have h1t : 0 ≤ (1 + t) / 2 := by linarith
    have h2t : 0 ≤ (1 - t) / 2 := by linarith
    have hsq_lt : Complex.normSq (a + (t : ℂ) * b) < 1 := by
      have hterm1 : ((1 + t) / 2) * Complex.normSq (a + b) ≤ (1 + t) / 2 := by nlinarith
      have hterm2 : ((1 - t) / 2) * Complex.normSq (a - b) ≤ (1 - t) / 2 := by nlinarith
      have hterm3 : 0 < (1 - t ^ 2) * Complex.normSq b := mul_pos ht2_pos hbn
      linarith
    rw [Complex.normSq_eq_norm_sq] at hsq_lt
    nlinarith [norm_nonneg (a + (t : ℂ) * b)]
  have hex_t : ∃ t : ℝ, -1 < t ∧ t < 1 ∧ 0 < ‖a + (t : ℂ) * b‖ ∧ ‖a + (t : ℂ) * b‖ < 1 := by
    by_cases ha0 : a = 0
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_, hchord_lt (1 / 2) (by norm_num) (by norm_num)⟩
      simp only [ha0, zero_add, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      linarith
    · refine ⟨0, by norm_num, by norm_num, ?_, hchord_lt 0 (by norm_num) (by norm_num)⟩
      simpa using norm_pos_iff.mpr ha0
  obtain ⟨t, ht1, ht2, hpt0, hpt1⟩ := hex_t
  let xt : E := x + t • v
  have hface_eq : algFace xt = algFace x := algFace_eq_of_chord hp hm ht1 ht2
  have hxt1 : ‖xt‖ ≤ 1 := by
    have hrew : xt = ((1 + t) / 2 : ℝ) • (x + v) + ((1 - t) / 2 : ℝ) • (x - v) := by
      simp only [xt, smul_add, smul_sub]
      calc x + t • v = ((1 + t) / 2 + (1 - t) / 2 : ℝ) • x + ((1 + t) / 2 - (1 - t) / 2 : ℝ) • v := by
            congr 1
            · rw [show (1 + t) / 2 + (1 - t) / 2 = (1 : ℝ) by ring, one_smul]
            · rw [show (1 + t) / 2 - (1 - t) / 2 = t by ring]
        _ = _ := by rw [add_smul, sub_smul]; abel
    rw [hrew]
    calc ‖((1 + t) / 2 : ℝ) • (x + v) + ((1 - t) / 2 : ℝ) • (x - v)‖
        ≤ ‖((1 + t) / 2 : ℝ) • (x + v)‖ + ‖((1 - t) / 2 : ℝ) • (x - v)‖ := norm_add_le _ _
      _ = ((1 + t) / 2) * ‖x + v‖ + ((1 - t) / 2) * ‖x - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ ((1 + t) / 2) * 1 + ((1 - t) / 2) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
            (mul_le_mul_of_nonneg_left hm (by linarith))
      _ = 1 := by ring
  have hext_eq : e xt = a + (t : ℂ) * b := by
    simp only [xt, a, b, map_add]
    congr 1
    change e ((t : ℂ) • v) = _
    rw [map_smul, smul_eq_mul]
  set p : ℝ := ‖e xt‖
  have hp0 : 0 < p := by simp only [p, hext_eq]; exact hpt0
  have hp1 : p < 1 := by simp only [p, hext_eq]; exact hpt1
  obtain ⟨y, hy1, hy_val, _, _, _, hy_face_t, _, _, _⟩ :=
    saturation hbwip hxt1 hp0 hp1 {e} (fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]; exact ⟨he_ext, le_rfl⟩)
  have hy_face : y ∈ algFace x := hface_eq ▸ hy_face_t
  have hey_norm : ‖e y‖ = 1 := by
    rw [hy_val e (Set.mem_singleton e), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp0))]
    exact inv_mul_cancel₀ (ne_of_gt hp0)
  have hnot_in : xt ∉ algFace y := by
    intro hmem
    have heq := eval_eq_of_mem_algFace (le_of_eq he_norm) hey_norm hmem
    have : p = 1 := by simp only [p, heq, hey_norm]
    linarith
  have hsub : algFace y ⊆ algFace x := algFace_subset_of_mem hy_face
  have hne : algFace y ≠ algFace x := by
    intro heq
    apply hnot_in
    rw [heq, ← hface_eq]
    exact self_mem_algFace hxt1
  exact ⟨y, hy_face, Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩

/-- High-value saturation (Kania--Lewicki Theorem 5.3). -/
theorem high_saturation [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {x₀ : E} (hx₀ : ‖x₀‖ ≤ 1) :
    ∃ (y z : E),
      ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
      x₀ = (1 / 3 : ℝ) • y + (2 / 3 : ℝ) • z ∧
      algFace y ⊆ algFace x₀ ∧
      algFace y ⊆ Metric.closedBall ((3 : ℝ) • x₀) 2 := by
  classical
  let H : Set (StrongDual ℂ E) :=
    {e | e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1) ∧ 1 / 3 < ‖e x₀‖}
  have hstep : ∀ (n : ℕ) (x : E),
      ‖x‖ ≤ 1 → (∀ e ∈ H, recM n ≤ ‖e x‖) →
      ∃ (x' z : E), ‖x'‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
        ‖x' - x‖ ≤ 1 - recP n ∧
        x = recP n • x' + (1 - recP n) • z ∧
        (∀ e ∈ H, recM (n + 1) ≤ ‖e x'‖) := by
    intro n x hx hinv
    let Sn : Set (StrongDual ℂ E) := {e | e ∈ H ∧ ‖e x‖ ≤ recP n}
    have hp0 : 0 < recP n := recP_pos n
    have hp1 : recP n < 1 := (recP_bounds n).2
    obtain ⟨x', hx'1, hx'_val, hx'_dist, _, _, _, z, hz1, hdecomp⟩ :=
      saturation hbwip hx hp0 hp1 Sn (fun e he => ⟨he.1.1, he.2⟩)
    refine ⟨x', z, hx'1, hz1, hx'_dist, hdecomp, ?_⟩
    intro e heH
    have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall heH.1
    by_cases hle : ‖e x‖ ≤ recP n
    · have hv := hx'_val e ⟨heH, hle⟩
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp0)),
        recM_succ_eq_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hinv e heH) (inv_nonneg.mpr (le_of_lt hp0))
    · push Not at hle
      have hdiff : ‖e x - e x'‖ ≤ 1 - recP n := by
        rw [← map_sub]
        calc ‖e (x - x')‖ ≤ ‖e‖ * ‖x - x'‖ := e.le_opNorm _
          _ = ‖x' - x‖ := by rw [he_norm, one_mul, norm_sub_rev]
          _ ≤ 1 - recP n := hx'_dist
      have htri : ‖e x‖ - ‖e x'‖ ≤ ‖e x - e x'‖ := norm_sub_norm_le _ _
      rw [recM_succ_eq_two_mul_sub_one]
      linarith
  let State (n : ℕ) := {p : E × E // ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ ∀ e ∈ H, recM n ≤ ‖e p.1‖}
  let hbase : State 0 := ⟨(x₀, x₀), hx₀, hx₀, fun e heH => by simp only [recM]; exact le_of_lt heH.2⟩
  let next : ∀ (n : ℕ) (s : State n), {s' : State (n + 1) //
      ‖s'.1.1 - s.1.1‖ ≤ 1 - recP n ∧
      s.1.1 = recP n • s'.1.1 + (1 - recP n) • s'.1.2} := fun n s => by
    have hex := hstep n s.1.1 s.2.1 s.2.2.2
    refine ⟨⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)), ?_⟩, ?_⟩
    · have hs := Classical.choose_spec (Classical.choose_spec hex)
      exact ⟨hs.1, hs.2.1, hs.2.2.2.2⟩
    · have hs := Classical.choose_spec (Classical.choose_spec hex)
      exact ⟨hs.2.2.1, hs.2.2.2.1⟩
  let seq : ∀ n, State n := Nat.rec hbase (fun n s => (next n s).1)
  let xn : ℕ → E := fun n => (seq n).1.1
  let zn : ℕ → E := fun n => (seq (n + 1)).1.2
  have hx_zero : xn 0 = x₀ := rfl
  have hx_norm : ∀ n, ‖xn n‖ ≤ 1 := fun n => (seq n).2.1
  have hz_norm : ∀ n, ‖zn n‖ ≤ 1 := fun n => (seq (n + 1)).2.2.1
  have hx_inv : ∀ n, ∀ e ∈ H, recM n ≤ ‖e (xn n)‖ := fun n => (seq n).2.2.2
  have hx_step : ∀ n, ‖xn (n + 1) - xn n‖ ≤ 1 - recP n := fun n => (next n (seq n)).2.1
  have hx_decomp : ∀ n, xn n = recP n • xn (n + 1) + (1 - recP n) • zn n :=
    fun n => (next n (seq n)).2.2
  have hcauchy : CauchySeq xn := by
    refine cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_
      summable_one_sub_recP)
    intro n
    rw [dist_eq_norm, norm_sub_rev]
    exact hx_step n
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hy1 : ‖y‖ ≤ 1 := by
    have hclosed : IsClosed (Metric.closedBall (0 : E) 1) := Metric.isClosed_closedBall
    have hmem : y ∈ Metric.closedBall (0 : E) 1 :=
      hclosed.mem_of_tendsto hy_lim (Filter.Eventually.of_forall fun n => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm n)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hy_H : ∀ e ∈ H, ‖e y‖ = 1 := by
    intro e heH
    have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall heH.1
    have hle : ‖e y‖ ≤ 1 := by
      calc ‖e y‖ ≤ ‖e‖ * ‖y‖ := e.le_opNorm y
        _ ≤ 1 * 1 := mul_le_mul (le_of_eq he_norm) hy1 (norm_nonneg y) zero_le_one
        _ = 1 := one_mul 1
    have hge : 1 ≤ ‖e y‖ := by
      have ht : Filter.Tendsto (fun n => ‖e (xn n)‖) Filter.atTop (nhds ‖e y‖) :=
        ((continuous_norm.comp e.continuous).tendsto y).comp hy_lim
      exact le_of_tendsto_of_tendsto' recM_tendsto_one ht fun n => hx_inv n e heH
    linarith
  let a : ℕ → ℝ := fun N => ∏ k ∈ Finset.range N, recP k
  have ha_nonneg : ∀ N, 0 ≤ a N := fun N => Finset.prod_nonneg fun k _ => le_of_lt (recP_pos k)
  have ha_le_one : ∀ N, a N ≤ 1 := fun N =>
    Finset.prod_le_one (fun k _ => le_of_lt (recP_pos k)) (fun k _ => le_of_lt (recP_bounds k).2)
  have hiter : ∀ N : ℕ, x₀ = a N • xn N + ∑ k ∈ Finset.range N, (a k * (1 - recP k)) • zn k := by
    intro N
    induction N with
    | zero => simp [a, hx_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have hsucc : a (N + 1) = a N * recP N := Finset.prod_range_succ recP N
      rw [hx_decomp N, smul_add, smul_smul, smul_smul, hsucc]
      abel
  have hsum_coeff : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k * (1 - recP k) = 1 - a N := by
    intro N
    induction N with
    | zero => simp [a]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show a (N + 1) = a N * recP N from Finset.prod_range_succ recP N]
      ring
  let term : ℕ → E := fun k => (a k * (1 - recP k)) • zn k
  have hterm_norm : ∀ k, ‖term k‖ ≤ 1 - recP k := by
    intro k
    have hc0 : 0 ≤ a k * (1 - recP k) := mul_nonneg (ha_nonneg k) (by linarith [(recP_bounds k).2])
    rw [norm_smul, Real.norm_of_nonneg hc0]
    calc a k * (1 - recP k) * ‖zn k‖ ≤ a k * (1 - recP k) * 1 :=
          mul_le_mul_of_nonneg_left (hz_norm k) hc0
      _ = a k * (1 - recP k) := mul_one _
      _ ≤ 1 * (1 - recP k) := mul_le_mul_of_nonneg_right (ha_le_one k) (by linarith [(recP_bounds k).2])
      _ = 1 - recP k := one_mul _
  have hsumm : Summable term := Summable.of_norm_bounded summable_one_sub_recP hterm_norm
  let s : E := ∑' k, term k
  have hs_lim : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, term k) Filter.atTop (nhds s) :=
    hsumm.hasSum.tendsto_sum_nat
  have hs_norm : ‖s‖ ≤ 2 / 3 := by
    have hpart : ∀ N, ‖∑ k ∈ Finset.range N, term k‖ ≤ 1 - a N := by
      intro N
      calc ‖∑ k ∈ Finset.range N, term k‖
          ≤ ∑ k ∈ Finset.range N, ‖term k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, a k * (1 - recP k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hc0 : 0 ≤ a k * (1 - recP k) :=
              mul_nonneg (ha_nonneg k) (by linarith [(recP_bounds k).2])
            rw [norm_smul, Real.norm_of_nonneg hc0]
            calc a k * (1 - recP k) * ‖zn k‖ ≤ a k * (1 - recP k) * 1 :=
                  mul_le_mul_of_nonneg_left (hz_norm k) hc0
              _ = a k * (1 - recP k) := mul_one _
        _ = 1 - a N := hsum_coeff N
    have ht1 : Filter.Tendsto (fun N => ‖∑ k ∈ Finset.range N, term k‖) Filter.atTop (nhds ‖s‖) :=
      (continuous_norm.tendsto s).comp hs_lim
    have ht2 : Filter.Tendsto (fun N => 1 - a N) Filter.atTop (nhds (2 / 3)) := by
      have := tendsto_const_nhds (x := (1 : ℝ)).sub prod_recP_tendsto
      norm_num at this
      exact this
    exact le_of_tendsto_of_tendsto' ht1 ht2 hpart
  have hax_lim : Filter.Tendsto (fun N => a N • xn N) Filter.atTop (nhds ((1 / 3 : ℝ) • y)) :=
    prod_recP_tendsto.smul hy_lim
  have hx0_eq_s : x₀ = (1 / 3 : ℝ) • y + s := by
    have ht : Filter.Tendsto (fun N => a N • xn N + ∑ k ∈ Finset.range N, term k)
        Filter.atTop (nhds ((1 / 3 : ℝ) • y + s)) := hax_lim.add hs_lim
    have hconst : Filter.Tendsto (fun _ : ℕ => x₀) Filter.atTop (nhds x₀) := tendsto_const_nhds
    have heq_fn : (fun N => a N • xn N + ∑ k ∈ Finset.range N, term k) = (fun _ => x₀) := by
      ext N; exact (hiter N).symm
    rw [heq_fn] at ht
    exact tendsto_nhds_unique hconst ht
  let z : E := (3 / 2 : ℝ) • s
  have hz1 : ‖z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hx0_decomp : x₀ = (1 / 3 : ℝ) • y + (2 / 3 : ℝ) • z := by
    rw [hx0_eq_s]
    simp only [z, smul_smul]
    norm_num
  have hy_face : y ∈ algFace x₀ := ⟨hy1, z, 1 / 3, hz1, by norm_num, by norm_num, by
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num]; exact hx0_decomp⟩
  have hball : algFace y ⊆ Metric.closedBall ((3 : ℝ) • x₀) 2 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine norm_le_of_extreme_dual (by norm_num) fun e he_ext => ?_
    have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he_ext
    by_cases hH : 1 / 3 < ‖e x₀‖
    · have hey : ‖e y‖ = 1 := hy_H e ⟨he_ext, hH⟩
      have hew : e w = e y := eval_eq_of_mem_algFace (le_of_eq he_norm) hey hw
      have he3x : e ((3 : ℝ) • x₀) = e y + (2 : ℂ) * e z := by
        have h3x : (3 : ℝ) • x₀ = y + (2 : ℝ) • z := by
          rw [hx0_decomp, smul_add, smul_smul, smul_smul]
          norm_num
        rw [h3x, map_add]
        congr 1
        change e ((2 : ℂ) • z) = _; rw [map_smul, smul_eq_mul]
      rw [map_sub, hew, he3x]
      have hrew : e y - (e y + 2 * e z) = -(2 * e z) := by ring
      rw [hrew, norm_neg, norm_mul, Complex.norm_ofNat]
      have hez : ‖e z‖ ≤ 1 := by
        calc ‖e z‖ ≤ ‖e‖ * ‖z‖ := e.le_opNorm z
          _ ≤ 1 * 1 := mul_le_mul (le_of_eq he_norm) hz1 (norm_nonneg z) zero_le_one
          _ = 1 := one_mul 1
      linarith
    · push Not at hH
      have hew : ‖e w‖ ≤ 1 := by
        calc ‖e w‖ ≤ ‖e‖ * ‖w‖ := e.le_opNorm w
          _ ≤ 1 * 1 := mul_le_mul (le_of_eq he_norm) hw.1 (norm_nonneg w) zero_le_one
          _ = 1 := one_mul 1
      have he3x : e ((3 : ℝ) • x₀) = (3 : ℂ) * e x₀ := by
        change e ((3 : ℂ) • x₀) = _; rw [map_smul, smul_eq_mul]
      rw [map_sub, he3x]
      calc ‖e w - 3 * e x₀‖ ≤ ‖e w‖ + ‖(3 : ℂ) * e x₀‖ := norm_sub_le _ _
        _ = ‖e w‖ + 3 * ‖e x₀‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ 1 + 3 * (1 / 3) := by linarith
        _ = 2 := by norm_num
  exact ⟨y, z, hy1, hz1, hx0_decomp, algFace_subset_of_mem hy_face, hball⟩

/-- Face-cap membership (Aronszajn--Panitchpakdi / Kania--Lewicki Lemma 5.4 at `α = 2`). -/
lemma mem_algFace_of_mem_ball_three {x y : E} (hy : ‖y‖ ≤ 1)
    (h3 : y ∈ Metric.closedBall ((3 : ℝ) • x) 2) :
    y ∈ algFace x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at h3
  let z : E := (1 / 2 : ℝ) • ((3 : ℝ) • x - y)
  have hz1 : ‖z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
    linarith
  refine ⟨hy, z, 1 / 3, hz1, by norm_num, by norm_num, ?_⟩
  simp only [z, smul_sub, smul_smul]
  norm_num

/-- Proper facial descendant inside `B_E(3x, 2)` (Kania--Lewicki Proposition 5.5). -/
lemma successor [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {x : E} (hx : ‖x‖ ≤ 1)
    (hnot : x ∉ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ algFace u ⊂ algFace x ∧ algFace u ⊆ Metric.closedBall ((3 : ℝ) • x) 2 := by
  obtain ⟨y, _, hy1, _, _, hy_sub, hy_ball⟩ := high_saturation hbwip hx
  by_cases heq : algFace y = algFace x
  · have hy_not : y ∉ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1) := by
      intro hy_ext
      obtain ⟨v, hv_ne, hp, hm⟩ := exists_chord_of_not_extreme hx hnot
      have hxv : x + v ∈ algFace x := ⟨hp, x - v, 1 / 2, hm, by norm_num, by norm_num, by
        have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
        rw [h12]
        module⟩
      have hxv' : x + v ∈ algFace y := heq ▸ hxv
      have hx' : x ∈ algFace y := heq ▸ self_mem_algFace hx
      have h1 : x + v = y := by
        rcases hxv' with ⟨h1, z, t, hz1, ht0, ht1, hy_comb⟩
        exact (mem_extremePoints_iff_left.mp hy_ext).2 _
          (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
          _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1)
          ⟨t, 1 - t, ht0, by linarith, by ring, hy_comb.symm⟩
      have h2 : x = y := by
        rcases hx' with ⟨h1, z, t, hz1, ht0, ht1, hy_comb⟩
        exact (mem_extremePoints_iff_left.mp hy_ext).2 _
          (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
          _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1)
          ⟨t, 1 - t, ht0, by linarith, by ring, hy_comb.symm⟩
      apply hv_ne
      have : x + v = x := h1.trans h2.symm
      simpa using this
    obtain ⟨u, hu_face, hu_ssub⟩ := strict_descent hbwip hy1 hy_not
    exact ⟨u, hu_face.1, heq ▸ hu_ssub, Set.Subset.trans (algFace_subset_of_mem hu_face) hy_ball⟩
  · exact ⟨y, hy1, Set.ssubset_iff_subset_ne.mpr ⟨hy_sub, heq⟩, hy_ball⟩

/-- Existence of an extreme point of the closed unit ball `B_E` from `HasBWIP`
(Kania--Lewicki Theorem B). -/
theorem exists_extreme_point [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E) :
    ∃ u : E, u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1) := by
  classical
  let B : Type := {x : E // ‖x‖ ≤ 1}
  let r : B → B → Prop := fun a b =>
    a = b ∨ (algFace b.1 ⊂ algFace a.1 ∧ algFace b.1 ⊆ Metric.closedBall ((3 : ℝ) • a.1) 2)
  have hr_refl : ∀ a : B, r a a := fun _ => Or.inl rfl
  have hr_trans : ∀ a b c : B, r a b → r b c → r a c := by
    intro a b c hab hbc
    rcases hab with rfl | ⟨h1, h2⟩
    · exact hbc
    rcases hbc with rfl | ⟨h3, h4⟩
    · exact Or.inr ⟨h1, h2⟩
    exact Or.inr ⟨lt_trans h3 h1, Set.Subset.trans h3.1 h2⟩
  have hchains : ∀ c : Set B, IsChain r c → ∃ ub : B, ∀ a ∈ c, r a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · by_cases hmax : ∃ m ∈ c, ∀ a ∈ c, r a m
      · obtain ⟨m, _, hm⟩ := hmax
        exact ⟨m, hm⟩
      · push Not at hmax
        have hstrict_gt : ∀ a ∈ c, ∃ b ∈ c, a ≠ b ∧ r a b := by
          intro a ha
          obtain ⟨b, hb, hnab⟩ := hmax a ha
          have hba : a ≠ b := by rintro rfl; exact hnab (hr_refl a)
          rcases hc ha hb hba with hab | hba'
          · exact ⟨b, hb, hba, hab⟩
          · exact absurd hba' hnab
        let ι : Type := Option c
        let center : ι → E
          | none => 0
          | some z => (3 : ℝ) • z.1.1
        let rad : ι → ℝ
          | none => 1
          | some _ => 2
        have hrad0 : ∀ i, 0 ≤ rad i := fun i => by cases i <;> norm_num [rad]
        have hrad2 : ∀ i, rad i ≤ 2 := fun i => by cases i <;> norm_num [rad]
        have hwip : HasWIP center rad := by
          intro f hf
          have hfip : ∀ t : Finset ι, (⋂ i ∈ t, Metric.closedBall (f (center i)) (rad i)).Nonempty := by
            intro t
            let ts : Finset c := t.biUnion fun i => match i with | none => ∅ | some z => {z}
            by_cases hts : ts.Nonempty
            · have hex_top : ∀ s : Finset c, s.Nonempty →
                  ∃ m ∈ s, ∀ z ∈ s, r z.1 m.1 := by
                intro s
                induction s using Finset.induction with
                | empty => intro h; exact absurd h Finset.not_nonempty_empty
                | @insert a s has ih =>
                  intro _
                  by_cases hs : s.Nonempty
                  · obtain ⟨m, hm, hms⟩ := ih hs
                    by_cases ham : a.1 = m.1
                    · refine ⟨m, Finset.mem_insert_of_mem hm, fun z hz => ?_⟩
                      rcases Finset.mem_insert.mp hz with rfl | hzs
                      · exact ham ▸ hr_refl m.1
                      · exact hms z hzs
                    · rcases hc a.2 m.2 ham with hlt | hgt
                      · refine ⟨m, Finset.mem_insert_of_mem hm, fun z hz => ?_⟩
                        rcases Finset.mem_insert.mp hz with rfl | hzs
                        · exact hlt
                        · exact hms z hzs
                      · refine ⟨a, Finset.mem_insert_self a s, fun z hz => ?_⟩
                        rcases Finset.mem_insert.mp hz with rfl | hzs
                        · exact hr_refl z.1
                        · exact hr_trans z.1 m.1 a.1 (hms z hzs) hgt
                  · rw [Finset.not_nonempty_iff_eq_empty] at hs
                    subst hs
                    exact ⟨a, Finset.mem_singleton_self a, fun z hz => by
                      rw [Finset.mem_singleton.mp hz]; exact hr_refl a.1⟩
              obtain ⟨m, _, hm⟩ := hex_top ts hts
              refine ⟨f m.1.1, Set.mem_iInter₂.mpr fun i hi => ?_⟩
              rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
              cases i with
              | none =>
                simp only [center, rad, sub_zero]
                calc ‖f m.1.1‖ ≤ ‖f‖ * ‖m.1.1‖ := f.le_opNorm _
                  _ ≤ 1 * 1 := mul_le_mul hf m.1.2 (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              | some z =>
                simp only [center, rad]
                have hzts : z ∈ ts :=
                  Finset.mem_biUnion.mpr ⟨some z, hi, Finset.mem_singleton_self z⟩
                have hrzm : r z.1 m.1 := hm z hzts
                have hdist : ‖m.1.1 - (3 : ℝ) • z.1.1‖ ≤ 2 := by
                  rcases hrzm with heq | ⟨_, hball⟩
                  · rw [heq]
                    have hrew : m.1.1 - (3 : ℝ) • m.1.1 = (-2 : ℝ) • m.1.1 := by
                      have h1 : (1 : ℝ) • m.1.1 - (3 : ℝ) • m.1.1 = (-2 : ℝ) • m.1.1 := by
                        rw [← sub_smul]; norm_num
                      simpa only [one_smul] using h1
                    rw [hrew, norm_smul, Real.norm_eq_abs]
                    norm_num
                    linarith [m.1.2]
                  · have hm_mem : m.1.1 ∈ Metric.closedBall ((3 : ℝ) • z.1.1) 2 :=
                      hball (self_mem_algFace m.1.2)
                    simpa [Metric.mem_closedBall, dist_eq_norm] using hm_mem
                calc ‖f (m.1.1 - (3 : ℝ) • z.1.1)‖ ≤ ‖f‖ * ‖m.1.1 - (3 : ℝ) • z.1.1‖ :=
                      f.le_opNorm _
                  _ ≤ 1 * 2 := mul_le_mul hf hdist (norm_nonneg _) zero_le_one
                  _ = 2 := one_mul 2
            · refine ⟨0, Set.mem_iInter₂.mpr fun i hi => ?_⟩
              cases i with
              | none => simp [center, rad]
              | some z =>
                exfalso
                exact hts ⟨z, Finset.mem_biUnion.mpr ⟨some z, hi, Finset.mem_singleton_self z⟩⟩
          have hcomp : IsCompact (Metric.closedBall (f (center none)) (rad none)) :=
            isCompact_closedBall _ _
          have hclosed : ∀ i : ι, IsClosed (Metric.closedBall (f (center i)) (rad i)) :=
            fun _ => Metric.isClosed_closedBall
          have hnonempty := hcomp.inter_iInter_nonempty (fun i => Metric.closedBall (f (center i)) (rad i))
            hclosed (fun t => by
              obtain ⟨w, hw⟩ := hfip (insert none t)
              refine ⟨w, Set.mem_iInter₂.mp hw none (Finset.mem_insert_self _ _),
                Set.mem_iInter₂.mpr fun i hi =>
                  Set.mem_iInter₂.mp hw i (Finset.mem_insert_of_mem hi)⟩)
          obtain ⟨w, _, hw⟩ := hnonempty
          exact ⟨w, hw⟩
        obtain ⟨y₀, hy₀_mem⟩ := hbwip ι center rad 2 (by norm_num) hrad0 hrad2 hwip
        have hy₀ : ∀ i, ‖y₀ - center i‖ ≤ rad i := fun i => by
          simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hy₀_mem i
        have hy₀1 : ‖y₀‖ ≤ 1 := by simpa [center, rad] using hy₀ none
        refine ⟨⟨y₀, hy₀1⟩, fun a ha => ?_⟩
        obtain ⟨b, hb, hab_ne, hrab⟩ := hstrict_gt a ha
        have hrb_str : algFace b.1 ⊂ algFace a.1 ∧ algFace b.1 ⊆ Metric.closedBall ((3 : ℝ) • a.1) 2 :=
          hrab.resolve_left hab_ne
        have hy_ball_b : y₀ ∈ Metric.closedBall ((3 : ℝ) • b.1) 2 := by
          simpa [center, rad, Metric.mem_closedBall, dist_eq_norm] using hy₀ (some ⟨b, hb⟩)
        have hy_face_b : y₀ ∈ algFace b.1 := mem_algFace_of_mem_ball_three hy₀1 hy_ball_b
        have hfy_sub_b : algFace y₀ ⊆ algFace b.1 := algFace_subset_of_mem hy_face_b
        exact Or.inr ⟨lt_of_le_of_lt hfy_sub_b hrb_str.1, Set.Subset.trans hfy_sub_b hrb_str.2⟩
    · refine ⟨⟨0, by simp⟩, fun a ha => absurd ⟨a, ha⟩ hne⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded hchains (fun {a b c} => hr_trans a b c)
  refine ⟨m.1, ?_⟩
  by_contra hnot
  obtain ⟨u, hu1, hu_ssub, hu_ball⟩ := successor hbwip m.2 hnot
  let uB : B := ⟨u, hu1⟩
  have hrmu : r m uB := Or.inr ⟨hu_ssub, hu_ball⟩
  have hrum : r uB m := hm_max uB hrmu
  rcases hrum with heq | ⟨hback, _⟩
  · have : u = m.1 := congr_arg Subtype.val heq
    rw [this] at hu_ssub
    exact lt_irrefl _ hu_ssub
  · exact lt_irrefl _ (lt_trans hback hu_ssub)

end ExtremePoint

end MO132610

namespace MO132610

section RealForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Hirsberg--Lazar Theorem 1 (direct proof from `HasBWIP` and `general_two_ball_lift`):
every extreme dual functional attains modulus `1` at any extreme point of `B_E`. -/
theorem hl1_extreme_unit [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {e : StrongDual ℂ E}
    (he : e ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1)) :
    ‖e u‖ = 1 := by
  have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he
  have heu_le : ‖e u‖ ≤ 1 := by
    calc ‖e u‖ ≤ ‖e‖ * ‖u‖ := e.le_opNorm u
      _ ≤ 1 * 1 := mul_le_mul (le_of_eq he_norm) hu1 (norm_nonneg u) zero_le_one
      _ = 1 := one_mul 1
  by_contra hne
  have heu_lt : ‖e u‖ < 1 := lt_of_le_of_ne heu_le hne
  set δ : ℝ := 1 - ‖e u‖
  have hδ_pos : 0 < δ := sub_pos.mpr heu_lt
  let θ : ℂ := if e u = 0 then 1 else e u / (‖e u‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by
    by_cases h : e u = 0
    · simp [θ, h]
    · simp only [θ, h, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
  have heu_eq : e u = (‖e u‖ : ℂ) * θ := by
    by_cases h : e u = 0
    · simp [h]
    · simp only [θ, h, ↓reduceIte]
      have hne0 : (‖e u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      field_simp [hne0]
  let ζ : ℂ := (δ : ℂ) * θ
  have hζ_norm : ‖ζ‖ = δ := by
    simp only [ζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδ_pos), hθ_norm,
      mul_one]
  have hζ1 : ‖ζ - e u‖ ≤ 1 := by
    have hrew : ζ - e u = ((1 - 2 * ‖e u‖ : ℝ) : ℂ) * θ := by
      dsimp only [ζ, δ]
      conv_lhs => arg 2; rw [heu_eq]
      push_cast; ring
    rw [hrew, norm_mul, hθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith [norm_nonneg (e u)]⟩
  have hζ2 : ‖ζ - e (-u)‖ ≤ 1 := by
    rw [map_neg, sub_neg_eq_add]
    have hrew : ζ + e u = θ := by
      dsimp only [ζ, δ]
      conv_lhs => arg 2; rw [heu_eq]
      push_cast; ring
    rw [hrew, hθ_norm]
  have hdist : ‖u - (-u)‖ ≤ 1 + 1 := by
    rw [sub_neg_eq_add]
    calc ‖u + u‖ ≤ ‖u‖ + ‖u‖ := norm_add_le u u
      _ ≤ 1 + 1 := add_le_add hu1 hu1
  set ε : ℝ := min 1 (δ ^ 2 / 12)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ δ ^ 2 / 12 := min_le_right _ _
  have hsqrt_le : Real.sqrt (2 * 1 * ε + ε ^ 2) ≤ δ / 2 := by
    have hsq : 2 * 1 * ε + ε ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
    calc Real.sqrt (2 * 1 * ε + ε ^ 2) ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = δ / 2 := Real.sqrt_sq (by linarith)
  obtain ⟨w₀, hw₀_eq, hw₀_1, hw₀_2⟩ :=
    general_two_ball_lift hbwip he u (-u) zero_lt_one zero_lt_one hdist ζ hζ1 hζ2 hε_pos
  let c : Fin 3 → E
    | 0 => u
    | 1 => -u
    | 2 => w₀
  let rad : Fin 3 → ℝ
    | 0 => 1
    | 1 => 1
    | 2 => δ / 2
  have hrad0 : ∀ i, 0 ≤ rad i := by
    intro i; fin_cases i <;> dsimp [rad] <;> linarith
  have hradR : ∀ i, rad i ≤ max 1 (δ / 2) := by
    intro i; fin_cases i <;> dsimp [rad]
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hwip : HasWIP c rad := by
    intro f hf
    let c2 : Bool → ℂ := fun b => if b then f u else f (-u)
    let r2 : Bool → ℝ := fun _ => 1
    have hA : (⋂ b : Bool, Metric.closedBall (c2 b) (r2 b)).Nonempty := by
      refine ⟨0, Set.mem_iInter.mpr fun b => ?_⟩
      cases b <;> simp only [c2, r2, Bool.false_eq_true, ↓reduceIte, Metric.mem_closedBall,
        dist_zero_left, map_neg, norm_neg]
      · calc ‖f u‖ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
          _ ≤ 1 * 1 := mul_le_mul hf hu1 (norm_nonneg u) zero_le_one
          _ = 1 := one_mul 1
      · calc ‖f u‖ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
          _ ≤ 1 * 1 := mul_le_mul hf hu1 (norm_nonneg u) zero_le_one
          _ = 1 := one_mul 1
    have hfw : ∀ b : Bool, f w₀ ∈ Metric.closedBall (c2 b) (r2 b + ε) := by
      intro b
      cases b <;> simp only [c2, r2, Bool.false_eq_true, ↓reduceIte, Metric.mem_closedBall,
        dist_eq_norm]
      · rw [← map_sub]
        calc ‖f (w₀ - -u)‖ ≤ ‖f‖ * ‖w₀ - -u‖ := f.le_opNorm _
          _ ≤ 1 * (1 + ε) := mul_le_mul hf hw₀_2 (norm_nonneg _) zero_le_one
          _ = 1 + ε := one_mul _
      · rw [← map_sub]
        calc ‖f (w₀ - u)‖ ≤ ‖f‖ * ‖w₀ - u‖ := f.le_opNorm _
          _ ≤ 1 * (1 + ε) := mul_le_mul hf hw₀_1 (norm_nonneg _) zero_le_one
          _ = 1 + ε := one_mul _
    obtain ⟨q, hqA, hq_dist⟩ :=
      disc_stability c2 r2 1 ε zero_le_one (le_of_lt hε_pos) (fun _ => zero_le_one)
        (fun _ => le_rfl) hA (f w₀) hfw
    refine ⟨q, Set.mem_iInter.mpr fun i => ?_⟩
    fin_cases i <;> dsimp [c, rad] <;> rw [Metric.mem_closedBall, dist_eq_norm]
    · simpa [c2, r2, Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hqA true
    · simpa [c2, r2, Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hqA false
    · rw [norm_sub_rev]
      exact le_trans hq_dist hsqrt_le
  obtain ⟨w, hw_mem⟩ :=
    hbwip (Fin 3) c rad (max 1 (δ / 2)) (le_trans zero_le_one (le_max_left _ _)) hrad0 hradR hwip
  have hw : ∀ i, ‖w - c i‖ ≤ rad i := fun i => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hw_mem i
  have hw_sub : ‖u - w‖ ≤ 1 := by
    rw [norm_sub_rev]
    simpa [c, rad] using hw 0
  have hw_add : ‖u + w‖ ≤ 1 := by
    have h1 : ‖w - (-u)‖ ≤ 1 := by simpa [c, rad] using hw 1
    rwa [sub_neg_eq_add, add_comm] at h1
  have hw_near : ‖w - w₀‖ ≤ δ / 2 := by simpa [c, rad] using hw 2
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h1 : ‖e (w - w₀)‖ ≤ δ / 2 := by
      calc ‖e (w - w₀)‖ ≤ ‖e‖ * ‖w - w₀‖ := e.le_opNorm _
        _ = ‖w - w₀‖ := by rw [he_norm, one_mul]
        _ ≤ δ / 2 := hw_near
    rw [hw0, zero_sub, map_neg, norm_neg, hw₀_eq, hζ_norm] at h1
    linarith
  have heq_u : u + w = u :=
    (mem_extremePoints_iff_left.mp hu).2 _
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_add)
      _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_sub)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  apply hw_ne
  simpa using heq_u

/-- The state space `S_u = {s ∈ B_{E^*} | s u = 1}` of an extreme point `u ∈ ext B_E`. -/
def stateSpace (u : E) : Set (StrongDual ℂ E) :=
  {s : StrongDual ℂ E | ‖s‖ ≤ 1 ∧ s u = 1}

lemma norm_le_of_stateSpace [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {x : E} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ s ∈ stateSpace u, ‖s x‖ ≤ C) :
    ‖x‖ ≤ C := by
  refine norm_le_of_extreme_dual hC fun e he => ?_
  have he_norm : ‖e‖ = 1 := norm_eq_one_of_mem_extremePoints_closedBall he
  have heu : ‖e u‖ = 1 := hl1_extreme_unit hbwip hu he
  let s : StrongDual ℂ E := (starRingEnd ℂ (e u)) • e
  have hs_mem : s ∈ stateSpace u := by
    refine ⟨?_, ?_⟩
    · simp only [s, norm_smul, Complex.norm_conj, heu, he_norm, mul_one, le_rfl]
    · simp only [s, smul_apply, smul_eq_mul]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, heu]
      norm_num
  have h1 := hx s hs_mem
  simpa [s, smul_apply, smul_eq_mul, norm_mul, Complex.norm_conj, heu] using h1

lemma stateSpace_separates [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {x y : E} (hxy : ∀ s ∈ stateSpace u, s x = s y) :
    x = y := by
  have h0 : ‖x - y‖ ≤ 0 :=
    norm_le_of_stateSpace hbwip hu le_rfl fun s hs => by
      rw [map_sub, hxy s hs, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- Existence of real-part element on `stateSpace u` for `x ∈ B_E` (4-ball WIP + Krein--Milman). -/
lemma hl2_real_part_ball [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {x : E} (hx : ‖x‖ ≤ 1) :
    ∃ a : E, ∀ s ∈ stateSpace u, s a = ((s x).re : ℂ) := by
  have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  have happrox : ∀ R : ℝ, 0 < R →
      ∃ a : E, ∀ s ∈ stateSpace u, ‖s a - ((s x).re : ℂ)‖ ≤ 1 / R := by
    intro R hR
    set radR : ℝ := Real.sqrt (R ^ 2 + 1)
    have hradR_sq : radR ^ 2 = R ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hradR_nonneg : 0 ≤ radR := Real.sqrt_nonneg _
    let c : Fin 4 → E
      | 0 => (Complex.I * (R : ℂ)) • u
      | 1 => -(Complex.I * (R : ℂ)) • u
      | 2 => x + (R : ℂ) • u
      | 3 => x - (R : ℂ) • u
    let rad : Fin 4 → ℝ := fun _ => radR
    have hwip : HasWIP c rad := by
      intro f hf
      have hf_ball : WeakDual.toStrongDual.symm f ∈ weakDualBall E :=
        mem_weakDualBall_iff.mpr (by simpa using hf)
      have hkm : WeakDual.toStrongDual.symm f ∈
          closure (convexHull ℝ (Set.extremePoints ℝ (weakDualBall E))) := by
        have hKM : closure (convexHull ℝ (Set.extremePoints ℝ (weakDualBall E))) = weakDualBall E :=
          @closure_convexHull_extremePoints (WeakDual ℂ E) _ _ _ _ _ _
            (locallyConvexSpace_weakDual E) (weakDualBall E)
            (isCompact_weakDualBall E) (convex_weakDualBall E)
        rwa [hKM]
      have hseq_ex : ∀ n : ℕ, ∃ w : ℂ, ‖w‖ ≤ 1 ∧
          ∀ j : Fin 4, ‖w - f (c j)‖ ≤ radR + 1 / ((n : ℝ) + 1) := by
        intro n
        set εn : ℝ := 1 / ((n : ℝ) + 1)
        have hεn_pos : 0 < εn := by simp only [εn]; positivity
        let V : Set (WeakDual ℂ E) := ⋂ j : Fin 4, {g | ‖g (c j) - f (c j)‖ < εn}
        have hV_open : IsOpen V := isOpen_iInter_of_finite fun j =>
          isOpen_lt ((WeakDual.eval_continuous (c j)).sub continuous_const).norm continuous_const
        have hfV : WeakDual.toStrongDual.symm f ∈ V := Set.mem_iInter.mpr fun j => by
          change ‖f (c j) - f (c j)‖ < εn
          simpa using hεn_pos
        obtain ⟨g, hgV, hgHull⟩ := mem_closure_iff.mp hkm V hV_open hfV
        rw [mem_convexHull_iff_exists_fintype] at hgHull
        rcases hgHull with ⟨ι, _, lam, z, hlam0, hlam1, hz_ext, hgsum⟩
        let e : ι → StrongDual ℂ E := fun i => WeakDual.toStrongDual (z i)
        have he_ext : ∀ i, e i ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ E) 1) :=
          fun i => extremePoints_weakDualBall_iff.mp (by simpa [e] using hz_ext i)
        have he_norm : ∀ i, ‖e i‖ = 1 := fun i => norm_eq_one_of_mem_extremePoints_closedBall (he_ext i)
        let θ : ι → ℂ := fun i => e i u
        have hθ_norm : ∀ i, ‖θ i‖ = 1 := fun i => hl1_extreme_unit hbwip hu (he_ext i)
        let s : ι → StrongDual ℂ E := fun i => (starRingEnd ℂ (θ i)) • e i
        have hs_norm : ∀ i, ‖s i‖ ≤ 1 := fun i => by
          simp only [s, norm_smul, Complex.norm_conj, hθ_norm i, he_norm i, mul_one, le_rfl]
        have hs_u : ∀ i, s i u = 1 := fun i => by
          simp only [s, smul_apply, smul_eq_mul, θ]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ_norm i]
          norm_num
        have he_eq : ∀ i (y : E), e i y = θ i * s i y := fun i y => by
          simp only [s, smul_apply, smul_eq_mul]
          have h1 : θ i * starRingEnd ℂ (θ i) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ_norm i]; norm_num
          calc e i y = (θ i * starRingEnd ℂ (θ i)) * e i y := by rw [h1, one_mul]
            _ = θ i * (starRingEnd ℂ (θ i) * e i y) := by ring
        have hg_eval : ∀ y : E, g y = ∑ i, ((lam i : ℝ) : ℂ) * (θ i * s i y) := by
          intro y
          rw [← hgsum]
          change WeakDual.toStrongDual (∑ i, lam i • z i) y = _
          rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [toStrongDual_smul_real]
          change ((lam i : ℝ) : ℂ) * e i y = _
          rw [he_eq i y]
        let w : ℂ := ∑ i, ((lam i : ℝ) : ℂ) * (θ i * ((s i x).re : ℂ))
        have hw1 : ‖w‖ ≤ 1 := by
          calc ‖w‖ ≤ ∑ i, ‖((lam i : ℝ) : ℂ) * (θ i * ((s i x).re : ℂ))‖ := norm_sum_le _ _
            _ ≤ ∑ i, lam i := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hθ_norm i, one_mul,
                  Real.norm_of_nonneg (hlam0 i), Real.norm_eq_abs]
                have hre : |(s i x).re| ≤ 1 := by
                  calc |(s i x).re| ≤ ‖s i x‖ := Complex.abs_re_le_norm _
                    _ ≤ ‖s i‖ * ‖x‖ := (s i).le_opNorm x
                    _ ≤ 1 * 1 := mul_le_mul (hs_norm i) hx (norm_nonneg x) zero_le_one
                    _ = 1 := one_mul 1
                calc lam i * |(s i x).re| ≤ lam i * 1 := mul_le_mul_of_nonneg_left hre (hlam0 i)
                  _ = lam i := mul_one _
            _ = 1 := hlam1
        have hw_g : ∀ j : Fin 4, ‖w - g (c j)‖ ≤ radR := by
          intro j
          rw [hg_eval (c j)]
          have hsub : w - ∑ i, ((lam i : ℝ) : ℂ) * (θ i * s i (c j)) =
              ∑ i, ((lam i : ℝ) : ℂ) * (θ i * (((s i x).re : ℂ) - s i (c j))) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsub]
          calc ‖∑ i, ((lam i : ℝ) : ℂ) * (θ i * (((s i x).re : ℂ) - s i (c j)))‖
              ≤ ∑ i, ‖((lam i : ℝ) : ℂ) * (θ i * (((s i x).re : ℂ) - s i (c j)))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i, lam i * radR := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_mul, norm_mul, Complex.norm_real, hθ_norm i, one_mul,
                  Real.norm_of_nonneg (hlam0 i)]
                refine mul_le_mul_of_nonneg_left ?_ (hlam0 i)
                have hsx1 : ‖s i x‖ ≤ 1 := by
                  calc ‖s i x‖ ≤ ‖s i‖ * ‖x‖ := (s i).le_opNorm x
                    _ ≤ 1 * 1 := mul_le_mul (hs_norm i) hx (norm_nonneg x) zero_le_one
                    _ = 1 := one_mul 1
                have hre_sq : ((s i x).re) ^ 2 ≤ 1 := by
                  have h1 : |(s i x).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hsx1
                  have h2 : |(s i x).re| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (s i x).re]
                  rwa [sq_abs] at h2
                have him_sq : ((s i x).im) ^ 2 ≤ 1 := by
                  have h1 : |(s i x).im| ≤ 1 := le_trans (Complex.abs_im_le_norm _) hsx1
                  have h2 : |(s i x).im| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (s i x).im]
                  rwa [sq_abs] at h2
                have hnsq_le : ‖((s i x).re : ℂ) - s i (c j)‖ ^ 2 ≤ radR ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, hradR_sq]
                  fin_cases j
                  · have hsc : s i (c 0) = Complex.I * (R : ℂ) := by
                      dsimp [c]; rw [map_smul, hs_u i, smul_eq_mul, mul_one]
                    rw [hsc, Complex.normSq_apply]
                    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
                      Complex.sub_im, Complex.mul_im, one_mul, zero_sub]
                    nlinarith
                  · have hsc : s i (c 1) = -(Complex.I * (R : ℂ)) := by
                      dsimp [c]; rw [map_smul, hs_u i, smul_eq_mul, mul_one]
                    rw [hsc, sub_neg_eq_add, Complex.normSq_apply]
                    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
                      Complex.add_im, Complex.mul_im, one_mul, zero_add]
                    nlinarith
                  · have hsc : s i (c 2) = s i x + (R : ℂ) := by
                      dsimp [c]
                      rw [map_add]
                      congr 1
                      change s i ((R : ℂ) • u) = _
                      rw [map_smul, hs_u i, smul_eq_mul, mul_one]
                    rw [hsc, Complex.normSq_apply]
                    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
                      Complex.ofReal_im, Complex.add_im, add_zero, zero_sub]
                    nlinarith
                  · have hsc : s i (c 3) = s i x - (R : ℂ) := by
                      dsimp [c]
                      rw [map_sub]
                      congr 1
                      change s i ((R : ℂ) • u) = _
                      rw [map_smul, hs_u i, smul_eq_mul, mul_one]
                    rw [hsc, Complex.normSq_apply]
                    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
                      sub_zero, zero_sub]
                    nlinarith
                nlinarith [norm_nonneg (((s i x).re : ℂ) - s i (c j))]
            _ = (∑ i, lam i) * radR := (Finset.sum_mul _ _ _).symm
            _ = radR := by rw [hlam1, one_mul]
        refine ⟨w, hw1, fun j => ?_⟩
        have hclose : ‖g (c j) - f (c j)‖ < εn := Set.mem_iInter.mp hgV j
        calc ‖w - f (c j)‖ = ‖(w - g (c j)) + (g (c j) - f (c j))‖ := by ring_nf
          _ ≤ ‖w - g (c j)‖ + ‖g (c j) - f (c j)‖ := norm_add_le _ _
          _ ≤ radR + εn := add_le_add (hw_g j) (le_of_lt hclose)
      choose wn hwn1 hwn_dist using hseq_ex
      have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
      obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ :=
        hcomp.tendsto_subseq (fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using hwn1 n)
      refine ⟨w, Set.mem_iInter.mpr fun j => ?_⟩
      dsimp [rad]
      rw [Metric.mem_closedBall, dist_eq_norm]
      have ht_lhs : Filter.Tendsto (fun k => ‖wn (φ k) - f (c j)‖) Filter.atTop (nhds ‖w - f (c j)‖) :=
        ((continuous_id.sub continuous_const).norm.tendsto w).comp hφ_lim
      have ht_rhs : Filter.Tendsto (fun k => radR + 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds radR) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (φ k : ℝ) + 1) Filter.atTop Filter.atTop :=
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop).comp
            hφ_mono.tendsto_atTop
        simpa only [one_div, add_zero, Function.comp_def] using
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h1)
      exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun k => hwn_dist (φ k) j
    obtain ⟨a, ha_mem⟩ :=
      hbwip (Fin 4) c rad radR hradR_nonneg (fun _ => hradR_nonneg) (fun _ => le_rfl) hwip
    have ha : ∀ j, ‖a - c j‖ ≤ rad j := fun j => by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp ha_mem j
    refine ⟨a, fun s hs => ?_⟩
    set z : ℂ := s a
    set w : ℂ := s x
    have hball_s : ∀ j : Fin 4, ‖z - s (c j)‖ ^ 2 ≤ R ^ 2 + 1 := by
      intro j
      have h1 : ‖z - s (c j)‖ ≤ radR := by
        rw [← map_sub]
        calc ‖s (a - c j)‖ ≤ ‖s‖ * ‖a - c j‖ := s.le_opNorm _
          _ ≤ 1 * radR := mul_le_mul hs.1 (ha j) (norm_nonneg _) zero_le_one
          _ = radR := one_mul radR
      rw [← hradR_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h0 := hball_s 0
    have h1 := hball_s 1
    have h2 := hball_s 2
    have h3 := hball_s 3
    simp only [c, map_smul, map_add, map_sub, hs.2, smul_eq_mul, mul_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at h0 h1 h2 h3
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
      sub_self, sub_neg_eq_add] at h0 h1 h2 h3
    have him_abs : |z.im| ≤ 1 / (2 * R) := by
      rw [abs_le]
      constructor
      · rw [← neg_div, div_le_iff₀ (by positivity)]; nlinarith
      · rw [le_div_iff₀ (by positivity)]; nlinarith
    have hre_abs : |z.re - w.re| ≤ 1 / (2 * R) := by
      rw [abs_le]
      constructor
      · rw [← neg_div, div_le_iff₀ (by positivity)]; nlinarith
      · rw [le_div_iff₀ (by positivity)]; nlinarith
    have hnorm_sum : ‖z - (w.re : ℂ)‖ ≤ |z.re - w.re| + |z.im| := by
      have hrew : z - (w.re : ℂ) = ((z.re - w.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hrew]
      calc ‖((z.re - w.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I‖
          ≤ ‖((z.re - w.re : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re - w.re| + |z.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hhalf : 1 / (2 * R) + 1 / (2 * R) = 1 / R := by ring
    linarith
  choose an han using fun n : ℕ => happrox ((n : ℝ) + 1) (by positivity)
  have hcauchy : CauchySeq an := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hbound : ‖an m - an n‖ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      refine norm_le_of_stateSpace hbwip hu (by positivity) fun s hs => ?_
      rw [map_sub]
      calc ‖s (an m) - s (an n)‖
          = ‖(s (an m) - ((s x).re : ℂ)) - (s (an n) - ((s x).re : ℂ))‖ := by ring_nf
        _ ≤ ‖s (an m) - ((s x).re : ℂ)‖ + ‖s (an n) - ((s x).re : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add (han m s hs) (han n s hs)
    have hm' : 2 / ε < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hn' : 2 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hm'
      linarith
    have hn1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn'
      linarith
    linarith
  obtain ⟨a, ha_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, fun s hs => ?_⟩
  have ht_lhs : Filter.Tendsto (fun n => ‖s (an n) - ((s x).re : ℂ)‖) Filter.atTop
      (nhds ‖s a - ((s x).re : ℂ)‖) :=
    (((continuous_id.sub continuous_const).norm.comp s.continuous).tendsto a).comp ha_lim
  have ht_rhs : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have h0 : ‖s a - ((s x).re : ℂ)‖ ≤ 0 := le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun n => han n s hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- Existence of real-part element on `stateSpace u` for every `x : E`. -/
theorem hl2_real_part [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    (x : E) :
    ∃ a : E, ∀ s ∈ stateSpace u, s a = ((s x).re : ℂ) := by
  by_cases hx0 : x = 0
  · exact ⟨0, fun s _ => by simp [hx0]⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hunit : ‖(‖x‖⁻¹ : ℝ) • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnx)),
      inv_mul_cancel₀ (ne_of_gt hnx)]
  obtain ⟨a₀, ha₀⟩ := hl2_real_part_ball hbwip hu hunit
  refine ⟨‖x‖ • a₀, fun s hs => ?_⟩
  have h1 : s (‖x‖ • a₀) = (‖x‖ : ℂ) * s a₀ := by
    change s ((‖x‖ : ℂ) • a₀) = _; rw [map_smul, smul_eq_mul]
  have h2 : s ((‖x‖⁻¹ : ℝ) • x) = ((‖x‖⁻¹ : ℝ) : ℂ) * s x := by
    change s (((‖x‖⁻¹ : ℝ) : ℂ) • x) = _; rw [map_smul, smul_eq_mul]
  rw [h1, ha₀ s hs, h2, Complex.re_ofReal_mul]
  push_cast
  have hnxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnx)
  field_simp [hnxC]

/-- Predicate for membership in the real form `E_ℝ = {a ∈ E | ∀ s ∈ S_u, (s a).im = 0}`. -/
def isReal (u a : E) : Prop :=
  ∀ s ∈ stateSpace u, (s a).im = 0

/-- Partial order on the real form: `a ≤ b` pointwise on `stateSpace u`. -/
def realLe (u a b : E) : Prop :=
  ∀ s ∈ stateSpace u, (s a).re ≤ (s b).re

lemma isReal_zero (u : E) : isReal u 0 := fun s _ => by simp

lemma isReal_self (u : E) : isReal u u := fun s hs => by rw [hs.2]; simp

lemma isReal_add {u a b : E} (ha : isReal u a) (hb : isReal u b) : isReal u (a + b) :=
  fun s hs => by rw [map_add, Complex.add_im, ha s hs, hb s hs, add_zero]

lemma isReal_neg {u a : E} (ha : isReal u a) : isReal u (-a) :=
  fun s hs => by rw [map_neg, Complex.neg_im, ha s hs, neg_zero]

lemma isReal_sub {u a b : E} (ha : isReal u a) (hb : isReal u b) : isReal u (a - b) :=
  fun s hs => by rw [map_sub, Complex.sub_im, ha s hs, hb s hs, sub_zero]

lemma isReal_smul_real {u a : E} (c : ℝ) (ha : isReal u a) : isReal u (c • a) := by
  intro s hs
  have h1 : s (c • a) = (c : ℂ) * s a := by
    change s ((c : ℂ) • a) = _; rw [map_smul, smul_eq_mul]
  rw [h1, Complex.im_ofReal_mul, ha s hs, mul_zero]

lemma realLe_refl (u a : E) : realLe u a a := fun _ _ => le_rfl

lemma realLe_trans {u a b c : E} (h1 : realLe u a b) (h2 : realLe u b c) : realLe u a c :=
  fun s hs => le_trans (h1 s hs) (h2 s hs)

lemma realLe_neg_iff {u a b : E} : realLe u (-b) (-a) ↔ realLe u a b := by
  constructor <;> intro h s hs <;> have h1 := h s hs <;> simp only [map_neg, Complex.neg_re] at h1 ⊢ <;> linarith

lemma norm_le_iff_realLe [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {a : E} (ha : isReal u a) {M : ℝ} (hM : 0 ≤ M) :
    ‖a‖ ≤ M ↔ realLe u ((-M) • u) a ∧ realLe u a (M • u) := by
  have hev : ∀ (r : ℝ) (s : StrongDual ℂ E), s ∈ stateSpace u → (s (r • u)).re = r := by
    intro r s hs
    have h1 : s (r • u) = (r : ℂ) * s u := by
      change s ((r : ℂ) • u) = _; rw [map_smul, smul_eq_mul]
    rw [h1, hs.2, mul_one, Complex.ofReal_re]
  constructor
  · intro hna
    constructor <;> intro s hs
    · rw [hev (-M) s hs]
      have h1 : |(s a).re| ≤ M := by
        calc |(s a).re| ≤ ‖s a‖ := Complex.abs_re_le_norm _
          _ ≤ ‖s‖ * ‖a‖ := s.le_opNorm a
          _ ≤ 1 * M := mul_le_mul hs.1 hna (norm_nonneg a) zero_le_one
          _ = M := one_mul M
      exact (abs_le.mp h1).1
    · rw [hev M s hs]
      have h1 : |(s a).re| ≤ M := by
        calc |(s a).re| ≤ ‖s a‖ := Complex.abs_re_le_norm _
          _ ≤ ‖s‖ * ‖a‖ := s.le_opNorm a
          _ ≤ 1 * M := mul_le_mul hs.1 hna (norm_nonneg a) zero_le_one
          _ = M := one_mul M
      exact (abs_le.mp h1).2
  · rintro ⟨hlo, hhi⟩
    refine norm_le_of_stateSpace hbwip hu hM fun s hs => ?_
    have hre_eq : s a = ((s a).re : ℂ) := Complex.ext rfl (by simpa using ha s hs)
    rw [hre_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := hlo s hs
    have h2 := hhi s hs
    rw [hev (-M) s hs] at h1
    rw [hev M s hs] at h2
    exact ⟨h1, h2⟩

/-- Real-part projection onto the real form `E_ℝ`. -/
noncomputable def rePart [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) (x : E) : E :=
  Classical.choose (hl2_real_part hbwip hu x)

lemma stateSpace_rePart [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    (x : E) {s : StrongDual ℂ E} (hs : s ∈ stateSpace u) :
    s (rePart hbwip hu x) = ((s x).re : ℂ) :=
  Classical.choose_spec (hl2_real_part hbwip hu x) s hs

lemma isReal_rePart [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) (x : E) :
    isReal u (rePart hbwip hu x) :=
  fun s hs => by rw [stateSpace_rePart hbwip hu x hs, Complex.ofReal_im]

lemma rePart_norm_le [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) (x : E) :
    ‖rePart hbwip hu x‖ ≤ ‖x‖ :=
  norm_le_of_stateSpace hbwip hu (norm_nonneg x) fun s hs => by
    rw [stateSpace_rePart hbwip hu x hs, Complex.norm_real, Real.norm_eq_abs]
    calc |(s x).re| ≤ ‖s x‖ := Complex.abs_re_le_norm _
      _ ≤ ‖s‖ * ‖x‖ := s.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.1 (norm_nonneg x)
      _ = ‖x‖ := one_mul _

lemma rePart_add [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) (x y : E) :
    rePart hbwip hu (x + y) = rePart hbwip hu x + rePart hbwip hu y :=
  stateSpace_separates hbwip hu fun s hs => by
    rw [map_add, stateSpace_rePart hbwip hu (x + y) hs, stateSpace_rePart hbwip hu x hs,
      stateSpace_rePart hbwip hu y hs, map_add, Complex.add_re, Complex.ofReal_add]

lemma rePart_smul_real [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) (c : ℝ) (x : E) :
    rePart hbwip hu (c • x) = c • rePart hbwip hu x :=
  stateSpace_separates hbwip hu fun s hs => by
    have h1 : s (c • x) = (c : ℂ) * s x := by
      change s ((c : ℂ) • x) = _; rw [map_smul, smul_eq_mul]
    have h2 : s (c • rePart hbwip hu x) = (c : ℂ) * s (rePart hbwip hu x) := by
      change s ((c : ℂ) • rePart hbwip hu x) = _; rw [map_smul, smul_eq_mul]
    rw [stateSpace_rePart hbwip hu (c • x) hs, h1, Complex.re_ofReal_mul, h2,
      stateSpace_rePart hbwip hu x hs, Complex.ofReal_mul]

/-- Taylor norm identity on `E = E_ℝ ⊕ i E_ℝ`. -/
lemma taylor_norm_le [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {a b : E} (ha : isReal u a) (hb : isReal u b) {C : ℝ} (hC : 0 ≤ C)
    (hrot : ∀ θ : ℝ, ‖(Real.cos θ) • a - (Real.sin θ) • b‖ ≤ C) :
    ‖a + Complex.I • b‖ ≤ C := by
  refine norm_le_of_stateSpace hbwip hu hC fun s hs => ?_
  set z : ℂ := s (a + Complex.I • b)
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact hC
  set θ : ℝ := -Complex.arg z
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    have hinv : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h0 : (θ : ℂ) * Complex.I + (Complex.arg z : ℂ) * Complex.I = 0 := by
        simp only [θ, Complex.ofReal_neg]; ring
      rw [h0, Complex.exp_zero]
    calc Complex.exp ((θ : ℂ) * Complex.I) * z
        = Complex.exp ((θ : ℂ) * Complex.I) * ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
            rw [hpolar]
      _ = (‖z‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
            ring
      _ = (‖z‖ : ℂ) := by rw [hinv, mul_one]
  have hz_re : z.re = (s a).re := by
    simp only [z, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.I_mul_re, hb s hs,
      neg_zero, add_zero]
  have hz_im : z.im = (s b).re := by
    simp only [z, map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.I_mul_im, ha s hs,
      zero_add]
  have heval_rot : (s ((Real.cos θ) • a - (Real.sin θ) • b)).re = ‖z‖ := by
    have h1 : s ((Real.cos θ) • a - (Real.sin θ) • b) =
        (Real.cos θ : ℂ) * s a - (Real.sin θ : ℂ) * s b := by
      rw [map_sub]
      congr 1
      · change s ((Real.cos θ : ℂ) • a) = _; rw [map_smul, smul_eq_mul]
      · change s ((Real.sin θ : ℂ) • b) = _; rw [map_smul, smul_eq_mul]
    rw [h1, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hz_re, ← hz_im]
    have hre := congr_arg Complex.re hexp
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one] at hre
    exact hre
  calc ‖z‖ = (s ((Real.cos θ) • a - (Real.sin θ) • b)).re := heval_rot.symm
    _ ≤ ‖s ((Real.cos θ) • a - (Real.sin θ) • b)‖ := Complex.re_le_norm _
    _ ≤ ‖s‖ * ‖(Real.cos θ) • a - (Real.sin θ) • b‖ := s.le_opNorm _
    _ ≤ 1 * C := mul_le_mul hs.1 (hrot θ) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- Uniformly bounded order separation in `E_ℝ` directly from `HasBWIP`. -/
lemma exists_real_between_of_bounded [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {M : ℝ} (hM : 0 < M)
    {A B : Set E} (hA_ne : A.Nonempty)
    (hA_real : ∀ a ∈ A, isReal u a ∧ ‖a‖ ≤ M)
    (hB_real : ∀ b ∈ B, isReal u b ∧ ‖b‖ ≤ M)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, realLe u a b) :
    ∃ c : E, isReal u c ∧ ‖c‖ ≤ M ∧
      (∀ a ∈ A, realLe u a c) ∧ (∀ b ∈ B, realLe u c b) := by
  let S : Type := stateSpace u
  let Z : Type := lp (fun _ : S => ℂ) ⊤
  let Jfun : E → Z := fun x =>
    ⟨fun s => s.1 x, by
      change Memℓp (fun s : S => s.1 x) ⊤
      rw [memℓp_infty_iff]
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨s, rfl⟩
      calc ‖s.1 x‖ ≤ ‖s.1‖ * ‖x‖ := s.1.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right s.2.1 (norm_nonneg x)
        _ = ‖x‖ := one_mul _⟩
  let J : E →ₗᵢ[ℂ] Z :=
    { toFun := Jfun
      map_add' := fun x y => by ext s; exact map_add s.1 x y
      map_smul' := fun c x => by ext s; exact map_smul s.1 c x
      norm_map' := fun x => by
        apply le_antisymm
        · exact lp.norm_le_of_forall_le (norm_nonneg x) fun s => by
            calc ‖s.1 x‖ ≤ ‖s.1‖ * ‖x‖ := s.1.le_opNorm x
              _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right s.2.1 (norm_nonneg x)
              _ = ‖x‖ := one_mul _
        · exact norm_le_of_stateSpace hbwip hu (norm_nonneg (Jfun x)) fun s hs =>
            lp.norm_apply_le_norm ENNReal.top_ne_zero (Jfun x) ⟨s, hs⟩ }
  let ι : Type := Unit ⊕ (A ⊕ B)
  let c : ι → E
    | Sum.inl () => 0
    | Sum.inr (Sum.inl a) => a.1 + M • u
    | Sum.inr (Sum.inr b) => b.1 - M • u
  let rad : ι → ℝ := fun _ => M
  have hwip : HasWIP c rad := by
    intro f hf
    let subJ : Submodule ℂ Z := LinearMap.range J.toLinearMap
    have hJ_ex : ∀ y : subJ, ∃ x : E, J x = y.1 := fun y => y.2
    let f₀ : StrongDual ℂ subJ :=
      LinearMap.mkContinuous
        { toFun := fun y => f (Classical.choose (hJ_ex y))
          map_add' := fun y₁ y₂ => by
            have h1 := Classical.choose_spec (hJ_ex y₁)
            have h2 := Classical.choose_spec (hJ_ex y₂)
            have h12 := Classical.choose_spec (hJ_ex (y₁ + y₂))
            have heq : Classical.choose (hJ_ex (y₁ + y₂)) =
                Classical.choose (hJ_ex y₁) + Classical.choose (hJ_ex y₂) :=
              J.injective (by rw [map_add, h1, h2, h12]; rfl)
            rw [heq, map_add]
          map_smul' := fun k y => by
            have h1 := Classical.choose_spec (hJ_ex y)
            have hk := Classical.choose_spec (hJ_ex (k • y))
            have heq : Classical.choose (hJ_ex (k • y)) = k • Classical.choose (hJ_ex y) :=
              J.injective (by rw [map_smul, h1, hk]; rfl)
            rw [heq, map_smul, RingHom.id_apply] }
        ‖f‖
        (fun y => by
          have h1 := Classical.choose_spec (hJ_ex y)
          have hnorm : ‖Classical.choose (hJ_ex y)‖ = ‖y‖ := by
            calc ‖Classical.choose (hJ_ex y)‖ = ‖J (Classical.choose (hJ_ex y))‖ := (J.norm_map _).symm
              _ = ‖y.1‖ := by rw [h1]
              _ = ‖y‖ := rfl
          rw [← hnorm]
          exact f.le_opNorm _)
    have hf₀_norm : ‖f₀‖ ≤ 1 :=
      le_trans (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _) hf
    obtain ⟨F, hF_ext, hF_norm⟩ := exists_extension_norm_eq subJ f₀
    have hF1 : ‖F‖ ≤ 1 := hF_norm.symm ▸ hf₀_norm
    have hFJ : ∀ x : E, F (J x) = f x := by
      intro x
      have hx : J x ∈ subJ := ⟨x, rfl⟩
      have h1 := hF_ext ⟨J x, hx⟩
      have hch : Classical.choose (hJ_ex ⟨J x, hx⟩) = x :=
        J.injective (Classical.choose_spec (hJ_ex ⟨J x, hx⟩))
      simpa [f₀, hch] using h1
    have _ : Nonempty A := hA_ne.to_subtype
    let hre : S → ℝ := fun s => ⨆ a : A, (s.1 a.1).re
    have hre_bdd : ∀ s : S, BddAbove (Set.range fun a : A => (s.1 a.1).re) := fun s =>
      ⟨M, by
        rintro _ ⟨a, rfl⟩
        calc (s.1 a.1).re ≤ ‖s.1 a.1‖ := Complex.re_le_norm _
          _ ≤ ‖s.1‖ * ‖a.1‖ := s.1.le_opNorm _
          _ ≤ 1 * M := mul_le_mul s.2.1 (hA_real a.1 a.2).2 (norm_nonneg _) zero_le_one
          _ = M := one_mul M⟩
    have hre_ge : ∀ (s : S) (a : A), (s.1 a.1).re ≤ hre s := fun s a => le_ciSup (hre_bdd s) a
    have hre_le_M : ∀ s : S, hre s ≤ M := fun s =>
      ciSup_le fun a => by
        calc (s.1 a.1).re ≤ ‖s.1 a.1‖ := Complex.re_le_norm _
          _ ≤ ‖s.1‖ * ‖a.1‖ := s.1.le_opNorm _
          _ ≤ 1 * M := mul_le_mul s.2.1 (hA_real a.1 a.2).2 (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    have hre_ge_negM : ∀ s : S, -M ≤ hre s := by
      intro s
      obtain ⟨a₀, ha₀⟩ := hA_ne
      have h1 : |(s.1 a₀).re| ≤ M := by
        calc |(s.1 a₀).re| ≤ ‖s.1 a₀‖ := Complex.abs_re_le_norm _
          _ ≤ ‖s.1‖ * ‖a₀‖ := s.1.le_opNorm _
          _ ≤ 1 * M := mul_le_mul s.2.1 (hA_real a₀ ha₀).2 (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      exact le_trans (abs_le.mp h1).1 (hre_ge s ⟨a₀, ha₀⟩)
    let hZ : Z :=
      ⟨fun s => (hre s : ℂ), by
        change Memℓp (fun s : S => (hre s : ℂ)) ⊤
        rw [memℓp_infty_iff]
        refine ⟨M, ?_⟩
        rintro _ ⟨s, rfl⟩
        dsimp only
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨hre_ge_negM s, hre_le_M s⟩⟩
    have hhZ_norm : ‖hZ‖ ≤ M :=
      lp.norm_le_of_forall_le (le_of_lt hM) fun s => by
        change ‖(hre s : ℂ)‖ ≤ M
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨hre_ge_negM s, hre_le_M s⟩
    refine ⟨F hZ, Set.mem_iInter.mpr fun i => ?_⟩
    dsimp [rad]
    rw [Metric.mem_closedBall, dist_eq_norm, ← hFJ (c i), ← map_sub]
    calc ‖F (hZ - J (c i))‖ ≤ ‖F‖ * ‖hZ - J (c i)‖ := F.le_opNorm _
      _ ≤ 1 * M := by
          refine mul_le_mul hF1 ?_ (norm_nonneg _) zero_le_one
          refine lp.norm_le_of_forall_le (le_of_lt hM) fun s => ?_
          rcases i with ⟨⟩ | (a | b)
          · simp only [c, map_zero, sub_zero]
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero hZ s |>.trans hhZ_norm
          · have hsa_im : (s.1 a.1).im = 0 := (hA_real a.1 a.2).1 s.1 s.2
            have hsa_eq : s.1 (a.1 + M • u) = (((s.1 a.1).re + M : ℝ) : ℂ) := by
              rw [map_add]
              have hMu : s.1 (M • u) = (M : ℂ) := by
                change s.1 ((M : ℂ) • u) = _; rw [map_smul, s.2.2, smul_eq_mul, mul_one]
              rw [hMu]
              exact Complex.ext (by simp) (by simp [hsa_im])
            change ‖(hre s : ℂ) - s.1 (a.1 + M • u)‖ ≤ M
            rw [hsa_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
            have ha_lb : -M ≤ (s.1 a.1).re := by
              have h1 : |(s.1 a.1).re| ≤ M := by
                calc |(s.1 a.1).re| ≤ ‖s.1 a.1‖ := Complex.abs_re_le_norm _
                  _ ≤ ‖s.1‖ * ‖a.1‖ := s.1.le_opNorm _
                  _ ≤ 1 * M := mul_le_mul s.2.1 (hA_real a.1 a.2).2 (norm_nonneg _) zero_le_one
                  _ = M := one_mul M
              exact (abs_le.mp h1).1
            exact ⟨by linarith [hre_ge s a], by linarith [hre_le_M s]⟩
          · have hsb_im : (s.1 b.1).im = 0 := (hB_real b.1 b.2).1 s.1 s.2
            have hsb_eq : s.1 (b.1 - M • u) = (((s.1 b.1).re - M : ℝ) : ℂ) := by
              rw [map_sub]
              have hMu : s.1 (M • u) = (M : ℂ) := by
                change s.1 ((M : ℂ) • u) = _; rw [map_smul, s.2.2, smul_eq_mul, mul_one]
              rw [hMu]
              exact Complex.ext (by simp) (by simp [hsb_im])
            change ‖(hre s : ℂ) - s.1 (b.1 - M • u)‖ ≤ M
            rw [hsb_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
            have hre_le_b : hre s ≤ (s.1 b.1).re := ciSup_le fun a => hAB a.1 a.2 b.1 b.2 s.1 s.2
            have hb_ub : (s.1 b.1).re ≤ M := by
              have h1 : |(s.1 b.1).re| ≤ M := by
                calc |(s.1 b.1).re| ≤ ‖s.1 b.1‖ := Complex.abs_re_le_norm _
                  _ ≤ ‖s.1‖ * ‖b.1‖ := s.1.le_opNorm _
                  _ ≤ 1 * M := mul_le_mul s.2.1 (hB_real b.1 b.2).2 (norm_nonneg _) zero_le_one
                  _ = M := one_mul M
              exact (abs_le.mp h1).2
            exact ⟨by linarith [hre_ge_negM s], by linarith⟩
      _ = M := one_mul M
  obtain ⟨c₀, hc₀_mem⟩ := hbwip ι c rad M (le_of_lt hM) (fun _ => le_of_lt hM) (fun _ => le_rfl) hwip
  have hc₀ : ∀ i, ‖c₀ - c i‖ ≤ rad i := fun i => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Set.mem_iInter.mp hc₀_mem i
  let x : E := rePart hbwip hu c₀
  have hx_real : isReal u x := isReal_rePart hbwip hu c₀
  have hx_norm : ‖x‖ ≤ M :=
    le_trans (rePart_norm_le hbwip hu c₀) (by simpa [c, rad] using hc₀ (Sum.inl ()))
  refine ⟨x, hx_real, hx_norm, ?_, ?_⟩
  · intro a ha s hs
    have hre : (s x).re = (s c₀).re := by rw [stateSpace_rePart hbwip hu c₀ hs, Complex.ofReal_re]
    rw [hre]
    have hdist : ‖c₀ - (a + M • u)‖ ≤ M := hc₀ (Sum.inr (Sum.inl ⟨a, ha⟩))
    have h1 : |(s (c₀ - (a + M • u))).re| ≤ M := by
      calc |(s (c₀ - (a + M • u))).re| ≤ ‖s (c₀ - (a + M • u))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖s‖ * ‖c₀ - (a + M • u)‖ := s.le_opNorm _
        _ ≤ 1 * M := mul_le_mul hs.1 hdist (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hMu : s (M • u) = (M : ℂ) := by
      change s ((M : ℂ) • u) = _; rw [map_smul, hs.2, smul_eq_mul, mul_one]
    rw [map_sub, map_add, hMu, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp h1).1]
  · intro b hb s hs
    have hre : (s x).re = (s c₀).re := by rw [stateSpace_rePart hbwip hu c₀ hs, Complex.ofReal_re]
    rw [hre]
    have hdist : ‖c₀ - (b - M • u)‖ ≤ M := hc₀ (Sum.inr (Sum.inr ⟨b, hb⟩))
    have h1 : |(s (c₀ - (b - M • u))).re| ≤ M := by
      calc |(s (c₀ - (b - M • u))).re| ≤ ‖s (c₀ - (b - M • u))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖s‖ * ‖c₀ - (b - M • u)‖ := s.le_opNorm _
        _ ≤ 1 * M := mul_le_mul hs.1 hdist (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hMu : s (M • u) = (M : ℂ) := by
      change s ((M : ℂ) • u) = _; rw [map_smul, hs.2, smul_eq_mul, mul_one]
    rw [map_sub, map_sub, hMu, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp h1).2]

/-- Positive part `x ∨ 0` in the real form `E_ℝ` (unbounded upper bounds handled via radius `max M ‖b‖`). -/
lemma exists_real_posPart [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {x : E} (hx : isReal u x) :
    ∃ y : E, isReal u y ∧ realLe u 0 y ∧ realLe u x y ∧
      ∀ b : E, isReal u b → realLe u 0 b → realLe u x b → realLe u y b := by
  set M : ℝ := max 1 ‖x‖
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hxM : ‖x‖ ≤ M := le_max_right _ _
  let A : Set E := {0, x}
  let BM : Set E := {b | isReal u b ∧ ‖b‖ ≤ M ∧ realLe u 0 b ∧ realLe u x b}
  obtain ⟨y, hy_real, _, hyA, hyBM⟩ := exists_real_between_of_bounded hbwip hu hM_pos
    (A := A) (B := BM) ⟨0, Or.inl rfl⟩
    (fun a ha => by
      rcases ha with rfl | rfl
      · exact ⟨isReal_zero u, by rw [norm_zero]; exact le_of_lt hM_pos⟩
      · exact ⟨hx, hxM⟩)
    (fun b hb => ⟨hb.1, hb.2.1⟩)
    (fun a ha b hb => by
      rcases ha with rfl | rfl
      · exact hb.2.2.1
      · exact hb.2.2.2)
  refine ⟨y, hy_real, hyA 0 (Or.inl rfl), hyA x (Or.inr rfl), fun b hb hb0 hbx => ?_⟩
  set R : ℝ := max M ‖b‖
  have hR_pos : 0 < R := lt_of_lt_of_le hM_pos (le_max_left _ _)
  have hMu_real : isReal u (M • u) := isReal_smul_real M (isReal_self u)
  have hMu_norm : ‖M • u‖ ≤ M := by
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hM_pos)]
    nlinarith
  have h0_le_Mu : realLe u 0 (M • u) := by
    intro s hs
    have h1 : s (M • u) = (M : ℂ) := by
      change s ((M : ℂ) • u) = _; rw [map_smul, hs.2, smul_eq_mul, mul_one]
    rw [map_zero, Complex.zero_re, h1, Complex.ofReal_re]
    exact le_of_lt hM_pos
  have hx_le_Mu : realLe u x (M • u) :=
    ((norm_le_iff_realLe hbwip hu hx (le_of_lt hM_pos)).mp hxM).2
  obtain ⟨b', hb'_real, _, hb'A, hb'B⟩ := exists_real_between_of_bounded hbwip hu hR_pos
    (A := {0, x}) (B := {M • u, b}) ⟨0, Or.inl rfl⟩
    (fun a ha => by
      rcases ha with rfl | rfl
      · exact ⟨isReal_zero u, by rw [norm_zero]; exact le_of_lt hR_pos⟩
      · exact ⟨hx, le_trans hxM (le_max_left _ _)⟩)
    (fun w hw => by
      rcases hw with rfl | rfl
      · exact ⟨hMu_real, le_trans hMu_norm (le_max_left _ _)⟩
      · exact ⟨hb, le_max_right _ _⟩)
    (fun a ha w hw => by
      rcases ha with rfl | rfl <;> rcases hw with rfl | rfl
      · exact h0_le_Mu
      · exact hb0
      · exact hx_le_Mu
      · exact hbx)
  have hb'_lo : realLe u ((-M) • u) b' :=
    realLe_trans (by
      intro s hs
      have h1 : s ((-M) • u) = ((-M : ℝ) : ℂ) := by
        change s (((-M : ℝ) : ℂ) • u) = _; rw [map_smul, hs.2, smul_eq_mul, mul_one]
      rw [h1, Complex.ofReal_re, map_zero, Complex.zero_re]; linarith) (hb'A 0 (Or.inl rfl))
  have hb'_hi : realLe u b' (M • u) := hb'B (M • u) (Or.inl rfl)
  have hb'_norm : ‖b'‖ ≤ M :=
    (norm_le_iff_realLe hbwip hu hb'_real (le_of_lt hM_pos)).mpr ⟨hb'_lo, hb'_hi⟩
  have hb'_BM : b' ∈ BM := ⟨hb'_real, hb'_norm, hb'A 0 (Or.inl rfl), hb'A x (Or.inr rfl)⟩
  exact realLe_trans (hyBM b' hb'_BM) (hb'B b (Or.inr rfl))

/-- Binary supremum in `E_ℝ`. -/
lemma exists_real_sup [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {a₁ a₂ : E} (ha₁ : isReal u a₁) (ha₂ : isReal u a₂) :
    ∃ m : E, isReal u m ∧ realLe u a₁ m ∧ realLe u a₂ m ∧
      ∀ b : E, isReal u b → realLe u a₁ b → realLe u a₂ b → realLe u m b := by
  obtain ⟨p, hp_real, hp0, hp1, hp_min⟩ :=
    exists_real_posPart hbwip hu (isReal_sub ha₁ ha₂)
  refine ⟨a₂ + p, isReal_add ha₂ hp_real, ?_, ?_, ?_⟩
  · intro s hs
    have h := hp1 s hs
    rw [map_sub, Complex.sub_re] at h
    rw [map_add, Complex.add_re]
    linarith
  · intro s hs
    have h := hp0 s hs
    rw [map_zero, Complex.zero_re] at h
    rw [map_add, Complex.add_re]
    linarith
  · intro b hb hb1 hb2 s hs
    have h0 : realLe u 0 (b - a₂) := fun t ht => by
      rw [map_zero, Complex.zero_re, map_sub, Complex.sub_re]; linarith [hb2 t ht]
    have h1 : realLe u (a₁ - a₂) (b - a₂) := fun t ht => by
      rw [map_sub, map_sub, Complex.sub_re, Complex.sub_re]; linarith [hb1 t ht]
    have h := hp_min (b - a₂) (isReal_sub hb ha₂) h0 h1 s hs
    rw [map_sub, Complex.sub_re] at h
    rw [map_add, Complex.add_re]
    linarith

/-- Binary infimum in `E_ℝ`. -/
lemma exists_real_inf [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {b₁ b₂ : E} (hb₁ : isReal u b₁) (hb₂ : isReal u b₂) :
    ∃ m : E, isReal u m ∧ realLe u m b₁ ∧ realLe u m b₂ ∧
      ∀ a : E, isReal u a → realLe u a b₁ → realLe u a b₂ → realLe u a m := by
  obtain ⟨p, hp_real, hp1, hp2, hp_min⟩ :=
    exists_real_sup hbwip hu (isReal_neg hb₁) (isReal_neg hb₂)
  refine ⟨-p, isReal_neg hp_real, realLe_neg_iff.mp (by simpa using hp1),
    realLe_neg_iff.mp (by simpa using hp2), fun a ha ha1 ha2 => ?_⟩
  exact realLe_neg_iff.mp (by
    simpa using hp_min (-a) (isReal_neg ha) (realLe_neg_iff.mpr (by simpa using ha1))
      (realLe_neg_iff.mpr (by simpa using ha2)))

/-- Full Dedekind completeness of `E_ℝ` (for arbitrary nonempty upper-bounded sets). -/
theorem realForm_dedekind_complete [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {A : Set E} (hA_ne : A.Nonempty) (hA_real : ∀ a ∈ A, isReal u a)
    {b₀ : E} (hb₀_real : isReal u b₀) (hb₀_ub : ∀ a ∈ A, realLe u a b₀) :
    ∃ c : E, isReal u c ∧ (∀ a ∈ A, realLe u a c) ∧
      (∀ b : E, isReal u b → (∀ a ∈ A, realLe u a b) → realLe u c b) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA_ne
  set M : ℝ := max 1 (max ‖a₀‖ ‖b₀‖)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha₀M : ‖a₀‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb₀M : ‖b₀‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha₀_lo : realLe u ((-M) • u) a₀ :=
    ((norm_le_iff_realLe hbwip hu (hA_real a₀ ha₀) (le_of_lt hM_pos)).mp ha₀M).1
  have hb₀_hi : realLe u b₀ (M • u) :=
    ((norm_le_iff_realLe hbwip hu hb₀_real (le_of_lt hM_pos)).mp hb₀M).2
  have hsup_ex : ∀ a : A, ∃ m : E, isReal u m ∧ realLe u a.1 m ∧ realLe u a₀ m ∧
      ∀ b : E, isReal u b → realLe u a.1 b → realLe u a₀ b → realLe u m b :=
    fun a => exists_real_sup hbwip hu (hA_real a.1 a.2) (hA_real a₀ ha₀)
  choose supA hsupA_real hsupA_ge1 hsupA_ge2 hsupA_min using hsup_ex
  let A' : Set E := Set.range supA
  let B' : Set E := {b' | isReal u b' ∧ ‖b'‖ ≤ M ∧ ∀ a' ∈ A', realLe u a' b'}
  have hA'_prop : ∀ a' ∈ A', isReal u a' ∧ ‖a'‖ ≤ M := by
    rintro _ ⟨a, rfl⟩
    refine ⟨hsupA_real a, (norm_le_iff_realLe hbwip hu (hsupA_real a) (le_of_lt hM_pos)).mpr ⟨?_, ?_⟩⟩
    · exact realLe_trans ha₀_lo (hsupA_ge2 a)
    · exact realLe_trans (hsupA_min a b₀ hb₀_real (hb₀_ub a.1 a.2) (hb₀_ub a₀ ha₀)) hb₀_hi
  obtain ⟨c, hc_real, _, hcA', hcB'⟩ := exists_real_between_of_bounded hbwip hu hM_pos
    (A := A') (B := B') ⟨supA ⟨a₀, ha₀⟩, ⟨⟨a₀, ha₀⟩, rfl⟩⟩
    hA'_prop
    (fun b' hb' => ⟨hb'.1, hb'.2.1⟩)
    (fun a' ha' b' hb' => hb'.2.2 a' ha')
  refine ⟨c, hc_real, fun a ha => realLe_trans (hsupA_ge1 ⟨a, ha⟩) (hcA' _ ⟨⟨a, ha⟩, rfl⟩), ?_⟩
  intro b hb hb_ub
  obtain ⟨b', hb'_real, hb'_le1, hb'_le2, hb'_max⟩ := exists_real_inf hbwip hu hb hb₀_real
  have hb'_ge_a₀ : realLe u a₀ b' := hb'_max a₀ (hA_real a₀ ha₀) (hb_ub a₀ ha₀) (hb₀_ub a₀ ha₀)
  have hb'_norm : ‖b'‖ ≤ M :=
    (norm_le_iff_realLe hbwip hu hb'_real (le_of_lt hM_pos)).mpr
      ⟨realLe_trans ha₀_lo hb'_ge_a₀, realLe_trans hb'_le2 hb₀_hi⟩
  have hb'_ub' : ∀ a' ∈ A', realLe u a' b' := by
    rintro _ ⟨a, rfl⟩
    have ha_le_b' : realLe u a.1 b' := hb'_max a.1 (hA_real a.1 a.2) (hb_ub a.1 a.2) (hb₀_ub a.1 a.2)
    exact hsupA_min a b' hb'_real ha_le_b' hb'_ge_a₀
  exact realLe_trans (hcB' b' ⟨hb'_real, hb'_norm, hb'_ub'⟩) hb'_le1

/-- Partial contractive `ℝ`-linear extension into `E_ℝ` for Zorn's lemma. -/
structure RealPartialExt (Y E : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E) where
  sub : Submodule ℝ Y
  f : sub →ₗ[ℝ] E
  real : ∀ x, isReal u (f x)
  bound : ∀ x, ‖f x‖ ≤ ‖x.1‖

/-- Hahn--Banach--Kantorovich extension theorem into the Dedekind complete real form `E_ℝ`. -/
theorem hahn_banach_kantorovich [CompleteSpace E] [Nontrivial E] (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1))
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (X : Submodule ℝ Y) (T : X →ₗ[ℝ] E)
    (hT_real : ∀ x : X, isReal u (T x))
    (hT_bound : ∀ x : X, ‖T x‖ ≤ ‖x.1‖) :
    ∃ S : Y →ₗ[ℝ] E,
      (∀ x : X, S x.1 = T x) ∧
      (∀ y : Y, isReal u (S y)) ∧
      (∀ y : Y, ‖S y‖ ≤ ‖y‖) := by
  classical
  let P : Type := {p : RealPartialExt Y E u //
    ∃ h : X ≤ p.sub, ∀ x : X, p.f ⟨x.1, h x.2⟩ = T x}
  let base : P := ⟨⟨X, T, hT_real, hT_bound⟩, ⟨le_rfl, fun _ => rfl⟩⟩
  let r : P → P → Prop := fun p q =>
    ∃ h : p.1.sub ≤ q.1.sub, ∀ x : p.1.sub, q.1.f ⟨x.1, h x.2⟩ = p.1.f x
  have hr_trans : ∀ p q w : P, r p q → r q w → r p w := by
    rintro p q w ⟨h1, hf1⟩ ⟨h2, hf2⟩
    exact ⟨le_trans h1 h2, fun x => by rw [hf2 ⟨x.1, h1 x.2⟩, hf1 x]⟩
  have hchains : ∀ c : Set P, IsChain r c → ∃ ub : P, ∀ p ∈ c, r p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let M : Submodule ℝ Y :=
        { carrier := ⋃ p ∈ c, (p.1.sub : Set Y)
          add_mem' := by
            rintro x y ⟨_, ⟨p, rfl⟩, ⟨_, ⟨hp, rfl⟩, hxp⟩⟩ ⟨_, ⟨q, rfl⟩, ⟨_, ⟨hq, rfl⟩, hyq⟩⟩
            by_cases hpq : p = q
            · subst hpq
              exact Set.mem_biUnion hp (p.1.sub.add_mem hxp hyq)
            · rcases hc hp hq hpq with ⟨h, _⟩ | ⟨h, _⟩
              · exact Set.mem_biUnion hq (q.1.sub.add_mem (h hxp) hyq)
              · exact Set.mem_biUnion hp (p.1.sub.add_mem hxp (h hyq))
          zero_mem' := by
            obtain ⟨p₀, hp₀⟩ := hne
            exact Set.mem_biUnion hp₀ p₀.1.sub.zero_mem
          smul_mem' := by
            rintro k x ⟨_, ⟨p, rfl⟩, ⟨_, ⟨hp, rfl⟩, hxp⟩⟩
            exact Set.mem_biUnion hp (p.1.sub.smul_mem k hxp) }
      have hmem_ex : ∀ x : M, ∃ p ∈ c, x.1 ∈ p.1.sub := fun x => by
        rcases Set.mem_iUnion₂.mp x.2 with ⟨p, hp, hxp⟩
        exact ⟨p, hp, hxp⟩
      have hagree : ∀ (p q : P), p ∈ c → q ∈ c → ∀ (y : Y) (hp : y ∈ p.1.sub) (hq : y ∈ q.1.sub),
          p.1.f ⟨y, hp⟩ = q.1.f ⟨y, hq⟩ := by
        intro p q hpc hqc y hp hq
        by_cases hpq : p = q
        · subst hpq; rfl
        · rcases hc hpc hqc hpq with ⟨h, hf⟩ | ⟨h, hf⟩
          · exact (hf ⟨y, hp⟩).symm
          · exact hf ⟨y, hq⟩
      let fM : M →ₗ[ℝ] E :=
        { toFun := fun x =>
            let p := Classical.choose (hmem_ex x)
            p.1.f ⟨x.1, (Classical.choose_spec (hmem_ex x)).2⟩
          map_add' := fun x y => by
            let px := Classical.choose (hmem_ex x)
            have hpx := Classical.choose_spec (hmem_ex x)
            let py := Classical.choose (hmem_ex y)
            have hpy := Classical.choose_spec (hmem_ex y)
            let pxy := Classical.choose (hmem_ex (x + y))
            have hpxy := Classical.choose_spec (hmem_ex (x + y))
            have hjoin : ∃ q ∈ c, x.1 ∈ q.1.sub ∧ y.1 ∈ q.1.sub := by
              by_cases heq : px = py
              · exact ⟨px, hpx.1, hpx.2, heq ▸ hpy.2⟩
              · rcases hc hpx.1 hpy.1 heq with ⟨h, _⟩ | ⟨h, _⟩
                · exact ⟨py, hpy.1, h hpx.2, hpy.2⟩
                · exact ⟨px, hpx.1, hpx.2, h hpy.2⟩
            obtain ⟨q, hqc, hqx, hqy⟩ := hjoin
            have h1 := hagree pxy q hpxy.1 hqc (x.1 + y.1) hpxy.2 (q.1.sub.add_mem hqx hqy)
            have h2 := hagree px q hpx.1 hqc x.1 hpx.2 hqx
            have h3 := hagree py q hpy.1 hqc y.1 hpy.2 hqy
            change pxy.1.f ⟨x.1 + y.1, hpxy.2⟩ = px.1.f ⟨x.1, hpx.2⟩ + py.1.f ⟨y.1, hpy.2⟩
            rw [h1, h2, h3, ← map_add]
            rfl
          map_smul' := fun k x => by
            let px := Classical.choose (hmem_ex x)
            have hpx := Classical.choose_spec (hmem_ex x)
            let pkx := Classical.choose (hmem_ex (k • x))
            have hpkx := Classical.choose_spec (hmem_ex (k • x))
            have h1 := hagree pkx px hpkx.1 hpx.1 (k • x.1) hpkx.2 (px.1.sub.smul_mem k hpx.2)
            change pkx.1.f ⟨k • x.1, hpkx.2⟩ = k • px.1.f ⟨x.1, hpx.2⟩
            rw [h1, ← map_smul]
            rfl }
      have hfM_eq : ∀ (p : P) (hp : p ∈ c) (x : p.1.sub),
          fM ⟨x.1, Set.mem_biUnion hp x.2⟩ = p.1.f x := by
        intro p hp x
        let q := Classical.choose (hmem_ex ⟨x.1, Set.mem_biUnion hp x.2⟩)
        have hq := Classical.choose_spec (hmem_ex ⟨x.1, Set.mem_biUnion hp x.2⟩)
        exact hagree q p hq.1 hp x.1 hq.2 x.2
      have hfM_real : ∀ x : M, isReal u (fM x) := fun x => by
        let p := Classical.choose (hmem_ex x)
        have hp := Classical.choose_spec (hmem_ex x)
        exact p.1.real ⟨x.1, hp.2⟩
      have hfM_bound : ∀ x : M, ‖fM x‖ ≤ ‖x.1‖ := fun x => by
        let p := Classical.choose (hmem_ex x)
        have hp := Classical.choose_spec (hmem_ex x)
        exact p.1.bound ⟨x.1, hp.2⟩
      obtain ⟨p₀, hp₀⟩ := hne
      have hXM : X ≤ M := le_trans p₀.2.1 (fun y hy => Set.mem_biUnion hp₀ hy)
      have hXT : ∀ x : X, fM ⟨x.1, hXM x.2⟩ = T x := fun x => by
        rw [hfM_eq p₀ hp₀ ⟨x.1, p₀.2.1 x.2⟩, p₀.2.2 x]
      let ub : P := ⟨⟨M, fM, hfM_real, hfM_bound⟩, ⟨hXM, hXT⟩⟩
      exact ⟨ub, fun p hp => ⟨fun y hy => Set.mem_biUnion hp hy, fun x => hfM_eq p hp x⟩⟩
    · exact ⟨base, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded hchains (fun {p q w} => hr_trans p q w)
  have hm_top : m.1.sub = ⊤ := by
    by_contra hne_top
    have hex_out : ∃ y₀ : Y, y₀ ∉ m.1.sub := by
      by_contra hall
      push Not at hall
      apply hne_top
      ext y; simp [hall y]
    obtain ⟨y₀, hy₀⟩ := hex_out
    let A : Set E := Set.range fun z : m.1.sub => -m.1.f z - ‖z.1 + y₀‖ • u
    have hA_ne : A.Nonempty := ⟨-m.1.f 0 - ‖(0 : Y) + y₀‖ • u, ⟨0, rfl⟩⟩
    have hA_real : ∀ a ∈ A, isReal u a := by
      rintro _ ⟨z, rfl⟩
      exact isReal_sub (isReal_neg (m.1.real z)) (isReal_smul_real _ (isReal_self u))
    have hsep : ∀ z₁ z₂ : m.1.sub,
        realLe u (-m.1.f z₁ - ‖z₁.1 + y₀‖ • u) (-m.1.f z₂ + ‖z₂.1 + y₀‖ • u) := by
      intro z₁ z₂ s hs
      have h1 : ‖m.1.f (z₂ - z₁)‖ ≤ ‖z₁.1 + y₀‖ + ‖z₂.1 + y₀‖ := by
        calc ‖m.1.f (z₂ - z₁)‖ ≤ ‖(z₂ - z₁).1‖ := m.1.bound (z₂ - z₁)
          _ = ‖(z₂.1 + y₀) - (z₁.1 + y₀)‖ := by congr 1; simp [sub_eq_add_neg]
          _ ≤ ‖z₂.1 + y₀‖ + ‖z₁.1 + y₀‖ := norm_sub_le _ _
          _ = ‖z₁.1 + y₀‖ + ‖z₂.1 + y₀‖ := add_comm _ _
      have h2 : |(s (m.1.f (z₂ - z₁))).re| ≤ ‖z₁.1 + y₀‖ + ‖z₂.1 + y₀‖ := by
        calc |(s (m.1.f (z₂ - z₁))).re| ≤ ‖s (m.1.f (z₂ - z₁))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖s‖ * ‖m.1.f (z₂ - z₁)‖ := s.le_opNorm _
          _ ≤ 1 * (‖z₁.1 + y₀‖ + ‖z₂.1 + y₀‖) :=
              mul_le_mul hs.1 h1 (norm_nonneg _) zero_le_one
          _ = ‖z₁.1 + y₀‖ + ‖z₂.1 + y₀‖ := one_mul _
      have hev : ∀ r : ℝ, (s (r • u)).re = r := fun r => by
        have h : s (r • u) = (r : ℂ) := by
          change s ((r : ℂ) • u) = _; rw [map_smul, hs.2, smul_eq_mul, mul_one]
        rw [h, Complex.ofReal_re]
      rw [map_sub, map_sub, Complex.sub_re] at h2
      rw [map_sub, map_add, map_neg, map_neg, Complex.sub_re, Complex.add_re,
        Complex.neg_re, Complex.neg_re, hev, hev]
      linarith [(abs_le.mp h2).2]
    have hb0_ub : ∀ a ∈ A, realLe u a (‖y₀‖ • u) := by
      rintro _ ⟨z, rfl⟩
      have h := hsep z 0
      simpa [map_zero] using h
    obtain ⟨c, hc_real, hc_ge, hc_le⟩ :=
      realForm_dedekind_complete hbwip hu hA_ne hA_real (isReal_smul_real ‖y₀‖ (isReal_self u)) hb0_ub
    have hc_bound : ∀ z : m.1.sub, ‖m.1.f z + c‖ ≤ ‖z.1 + y₀‖ := by
      intro z
      refine (norm_le_iff_realLe hbwip hu (isReal_add (m.1.real z) hc_real) (norm_nonneg _)).mpr ?_
      have hlo : realLe u (-m.1.f z - ‖z.1 + y₀‖ • u) c := hc_ge _ ⟨z, rfl⟩
      have hhi : realLe u c (-m.1.f z + ‖z.1 + y₀‖ • u) :=
        hc_le _ (isReal_add (isReal_neg (m.1.real z)) (isReal_smul_real _ (isReal_self u)))
          (by rintro _ ⟨z₁, rfl⟩; exact hsep z₁ z)
      have hev : ∀ (r : ℝ) (s : StrongDual ℂ E), s ∈ stateSpace u → (s (r • u)).re = r := by
        intro r s hs
        have h : s (r • u) = (r : ℂ) := by
          change s ((r : ℂ) • u) = _; rw [map_smul, hs.2, smul_eq_mul, mul_one]
        rw [h, Complex.ofReal_re]
      constructor <;> intro s hs
      · have h := hlo s hs
        rw [map_sub, map_neg, Complex.sub_re, Complex.neg_re, hev _ s hs] at h
        rw [map_add, Complex.add_re, hev _ s hs]; linarith
      · have h := hhi s hs
        rw [map_add, map_neg, Complex.add_re, Complex.neg_re, hev _ s hs] at h
        rw [map_add, Complex.add_re, hev _ s hs]; linarith
    let M' : Submodule ℝ Y := m.1.sub ⊔ Submodule.span ℝ {y₀}
    have hsplit : ∀ w : M', ∃ z : m.1.sub, ∃ t : ℝ, w.1 = z.1 + t • y₀ := by
      intro w
      rcases Submodule.mem_sup.mp w.2 with ⟨x, hx, y, hy, hxy⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
      exact ⟨⟨x, hx⟩, t, hxy.symm⟩
    have huniq : ∀ (z₁ z₂ : m.1.sub) (t₁ t₂ : ℝ), z₁.1 + t₁ • y₀ = z₂.1 + t₂ • y₀ →
        z₁ = z₂ ∧ t₁ = t₂ := by
      intro z₁ z₂ t₁ t₂ heq
      have ht : t₁ = t₂ := by
        by_contra hne
        have hdiff : (t₁ - t₂) • y₀ = z₂.1 - z₁.1 := by
          rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (t₁ • y₀)]
          exact heq
        have hy_mem : y₀ ∈ m.1.sub := by
          have h1 : y₀ = (t₁ - t₂)⁻¹ • (z₂.1 - z₁.1) := by
            rw [← hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
          rw [h1]
          exact m.1.sub.smul_mem _ (m.1.sub.sub_mem z₂.2 z₁.2)
        exact hy₀ hy_mem
      subst ht
      exact ⟨Subtype.ext (add_right_cancel heq), rfl⟩
    let f' : M' →ₗ[ℝ] E :=
      { toFun := fun w =>
          let z := Classical.choose (hsplit w)
          let t := Classical.choose (Classical.choose_spec (hsplit w))
          m.1.f z + t • c
        map_add' := fun w₁ w₂ => by
          let z₁ := Classical.choose (hsplit w₁)
          let t₁ := Classical.choose (Classical.choose_spec (hsplit w₁))
          have h1 : w₁.1 = z₁.1 + t₁ • y₀ := Classical.choose_spec (Classical.choose_spec (hsplit w₁))
          let z₂ := Classical.choose (hsplit w₂)
          let t₂ := Classical.choose (Classical.choose_spec (hsplit w₂))
          have h2 : w₂.1 = z₂.1 + t₂ • y₀ := Classical.choose_spec (Classical.choose_spec (hsplit w₂))
          let z₁₂ := Classical.choose (hsplit (w₁ + w₂))
          let t₁₂ := Classical.choose (Classical.choose_spec (hsplit (w₁ + w₂)))
          have h12 : (w₁ + w₂).1 = z₁₂.1 + t₁₂ • y₀ :=
            Classical.choose_spec (Classical.choose_spec (hsplit (w₁ + w₂)))
          have hsum : z₁₂.1 + t₁₂ • y₀ = (z₁ + z₂).1 + (t₁ + t₂) • y₀ := by
            rw [← h12]; change w₁.1 + w₂.1 = _; rw [h1, h2, add_smul]; simp only [Submodule.coe_add]; abel
          obtain ⟨hz, ht⟩ := huniq z₁₂ (z₁ + z₂) t₁₂ (t₁ + t₂) hsum
          change m.1.f z₁₂ + t₁₂ • c = (m.1.f z₁ + t₁ • c) + (m.1.f z₂ + t₂ • c)
          rw [hz, ht, map_add, add_smul]; abel
        map_smul' := fun k w => by
          let z := Classical.choose (hsplit w)
          let t := Classical.choose (Classical.choose_spec (hsplit w))
          have h1 : w.1 = z.1 + t • y₀ := Classical.choose_spec (Classical.choose_spec (hsplit w))
          let zk := Classical.choose (hsplit (k • w))
          let tk := Classical.choose (Classical.choose_spec (hsplit (k • w)))
          have hk : (k • w).1 = zk.1 + tk • y₀ :=
            Classical.choose_spec (Classical.choose_spec (hsplit (k • w)))
          have hsc : zk.1 + tk • y₀ = (k • z).1 + (k * t) • y₀ := by
            rw [← hk]; change k • w.1 = _; rw [h1, smul_add, smul_smul]; rfl
          obtain ⟨hz, ht⟩ := huniq zk (k • z) tk (k * t) hsc
          change m.1.f zk + tk • c = k • (m.1.f z + t • c)
          rw [hz, ht, map_smul, smul_add, smul_smul] }
    have hf'_eval : ∀ (z : m.1.sub) (t : ℝ) (hmem : z.1 + t • y₀ ∈ M'),
        f' ⟨z.1 + t • y₀, hmem⟩ = m.1.f z + t • c := by
      intro z t hmem
      let z' := Classical.choose (hsplit ⟨z.1 + t • y₀, hmem⟩)
      let t' := Classical.choose (Classical.choose_spec (hsplit ⟨z.1 + t • y₀, hmem⟩))
      have h1 : z.1 + t • y₀ = z'.1 + t' • y₀ :=
        Classical.choose_spec (Classical.choose_spec (hsplit ⟨z.1 + t • y₀, hmem⟩))
      obtain ⟨hz, ht⟩ := huniq z' z t' t h1.symm
      change m.1.f z' + t' • c = m.1.f z + t • c
      rw [hz, ht]
    have hf'_real : ∀ w : M', isReal u (f' w) := fun w => by
      obtain ⟨z, t, hw⟩ := hsplit w
      have hmem : z.1 + t • y₀ ∈ M' := hw ▸ w.2
      have heq : w = ⟨z.1 + t • y₀, hmem⟩ := Subtype.ext hw
      rw [heq, hf'_eval z t hmem]
      exact isReal_add (m.1.real z) (isReal_smul_real t hc_real)
    have hf'_bound : ∀ w : M', ‖f' w‖ ≤ ‖w.1‖ := fun w => by
      obtain ⟨z, t, hw⟩ := hsplit w
      have hmem : z.1 + t • y₀ ∈ M' := hw ▸ w.2
      have heq : w = ⟨z.1 + t • y₀, hmem⟩ := Subtype.ext hw
      rw [heq, hf'_eval z t hmem]
      by_cases ht0 : t = 0
      · simp only [ht0, zero_smul, add_zero]; exact m.1.bound z
      · change ‖m.1.f z + t • c‖ ≤ ‖z.1 + t • y₀‖
        have h1 : m.1.f z + t • c = t • (m.1.f (t⁻¹ • z) + c) := by
          rw [map_smul, smul_add, smul_inv_smul₀ ht0]
        have h2 : z.1 + t • y₀ = t • ((t⁻¹ • z).1 + y₀) := by
          change z.1 + t • y₀ = t • (t⁻¹ • z.1 + y₀)
          rw [smul_add, smul_inv_smul₀ ht0]
        rw [h1, h2, norm_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hc_bound (t⁻¹ • z)) (norm_nonneg t)
    have hsub_le : m.1.sub ≤ M' := le_sup_left
    have hX_le : X ≤ M' := le_trans m.2.1 hsub_le
    have hf'_ext : ∀ z : m.1.sub, f' ⟨z.1, hsub_le z.2⟩ = m.1.f z := fun z => by
      have hmem : z.1 + (0 : ℝ) • y₀ ∈ M' := by simpa using hsub_le z.2
      have h := hf'_eval z 0 hmem
      simpa using h
    let m' : P := ⟨⟨M', f', hf'_real, hf'_bound⟩,
      ⟨hX_le, fun x => by rw [hf'_ext ⟨x.1, m.2.1 x.2⟩, m.2.2 x]⟩⟩
    have hrm' : r m m' := ⟨hsub_le, hf'_ext⟩
    obtain ⟨hback, _⟩ := hm_max m' hrm'
    have hy₀_M' : y₀ ∈ M' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y₀)
    exact hy₀ (hback hy₀_M')
  let S : Y →ₗ[ℝ] E :=
    { toFun := fun y => m.1.f ⟨y, hm_top.symm ▸ Submodule.mem_top⟩
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun k x => by rw [← map_smul]; rfl }
  refine ⟨S, fun x => ?_, fun y => m.1.real _, fun y => m.1.bound _⟩
  exact m.2.2 x

/-- Main theorem of Section 6: a complex Banach space with `HasBWIP` and an extreme point of `B_E`
is `1`-injective (`IsInjectiveWith 1 E`). -/
theorem injective_one_of_bwip_and_extreme [CompleteSpace E] [Nontrivial E]
    (hbwip : HasBWIP E)
    {u : E} (hu : u ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) 1)) :
    OMA.S_mo_132610.IsInjectiveWith 1 E := by
  intro Y _ _ _ X T
  by_cases hT0 : ‖T‖ = 0
  · refine ⟨0, ?_, by simp [hT0]⟩
    ext x
    have hTzero : T = 0 := by
      ext y
      have h := T.le_opNorm y
      rw [hT0, zero_mul] at h
      exact norm_le_zero_iff.mp h
    simp [hTzero]
  have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  let Xr : Submodule ℝ Y := X.restrictScalars ℝ
  let Tr : Xr →ₗ[ℝ] E :=
    { toFun := fun x => ‖T‖⁻¹ • rePart hbwip hu (T ⟨x.1, x.2⟩)
      map_add' := fun x y => by
        have hadd : (⟨(x + y).1, (x + y).2⟩ : X) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ := rfl
        rw [hadd, map_add, rePart_add, smul_add]
      map_smul' := fun k x => by
        have hsmul : (⟨(k • x).1, (k • x).2⟩ : X) = (k : ℂ) • (⟨x.1, x.2⟩ : X) := rfl
        rw [hsmul, map_smul]
        change ‖T‖⁻¹ • rePart hbwip hu (k • T ⟨x.1, x.2⟩) = k • (‖T‖⁻¹ • rePart hbwip hu (T ⟨x.1, x.2⟩))
        rw [rePart_smul_real, smul_comm] }
  have hTr_real : ∀ x : Xr, isReal u (Tr x) :=
    fun x => isReal_smul_real _ (isReal_rePart hbwip hu _)
  have hTr_bound : ∀ x : Xr, ‖Tr x‖ ≤ ‖x.1‖ := fun x => by
    simp only [Tr, LinearMap.coe_mk, AddHom.coe_mk, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hT_pos))]
    calc ‖T‖⁻¹ * ‖rePart hbwip hu (T ⟨x.1, x.2⟩)‖
        ≤ ‖T‖⁻¹ * ‖T ⟨x.1, x.2⟩‖ :=
          mul_le_mul_of_nonneg_left (rePart_norm_le hbwip hu _) (inv_nonneg.mpr (le_of_lt hT_pos))
      _ ≤ ‖T‖⁻¹ * (‖T‖ * ‖x.1‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm ⟨x.1, x.2⟩) (inv_nonneg.mpr (le_of_lt hT_pos))
      _ = ‖x.1‖ := by rw [← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  obtain ⟨S, hS_ext, hS_real, hS_bound⟩ :=
    hahn_banach_kantorovich hbwip hu Xr Tr hTr_real hTr_bound
  let T0_lin : Y →ₗ[ℂ] E :=
    { toFun := fun y => S y - Complex.I • S (Complex.I • y)
      map_add' := fun x y => by simp only [smul_add, map_add]; abel
      map_smul' := fun c y => by
        have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by simp [Complex.real_smul]
        have hcy : c • y = c.re • y + c.im • (Complex.I • y) := by
          conv_lhs => rw [hc]
          rw [add_smul, smul_assoc, smul_assoc, one_smul]
        have hIcy : Complex.I • (c • y) = (-c.im) • y + c.re • (Complex.I • y) := by
          rw [hcy, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im,
            smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul, add_comm]
        have h1 : S (c • y) = c.re • S y + c.im • S (Complex.I • y) := by
          rw [hcy, map_add, map_smul, map_smul]
        have h2 : S (Complex.I • (c • y)) = (-c.im) • S y + c.re • S (Complex.I • y) := by
          rw [hIcy, map_add, map_smul, map_smul]
        rw [h1, h2]
        have h3 : c • (S y - Complex.I • S (Complex.I • y)) =
            (c.re • S y + c.im • (Complex.I • S y)) -
            (c.re • (Complex.I • S (Complex.I • y)) + c.im • (-S (Complex.I • y))) := by
          rw [smul_sub]
          congr 1
          · conv_lhs => rw [hc]
            rw [add_smul, smul_assoc, smul_assoc, one_smul]
          · conv_lhs => rw [hc]
            rw [add_smul, smul_assoc, smul_assoc, one_smul, smul_smul,
              Complex.I_mul_I, neg_one_smul]
        simp only [RingHom.id_apply]
        rw [h3, smul_add, smul_comm Complex.I (-c.im), smul_comm Complex.I c.re,
          neg_smul, smul_neg]
        abel }
  have hT0_bound : ∀ y : Y, ‖T0_lin y‖ ≤ 1 * ‖y‖ := by
    intro y
    rw [one_mul]
    have heq : T0_lin y = S y + Complex.I • (-S (Complex.I • y)) := by
      simp only [T0_lin, LinearMap.coe_mk, AddHom.coe_mk, smul_neg, sub_eq_add_neg]
    rw [heq]
    refine taylor_norm_le hbwip hu (hS_real y) (isReal_neg (hS_real (Complex.I • y)))
      (norm_nonneg y) fun θ => ?_
    have hrot_eq : (Real.cos θ) • S y - (Real.sin θ) • (-S (Complex.I • y)) =
        S (Complex.exp ((θ : ℂ) * Complex.I) • y) := by
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) • y =
          (Real.cos θ) • y + (Real.sin θ) • (Complex.I • y) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_smul]
        congr 1
        rw [mul_comm, ← smul_smul, Complex.coe_smul, smul_comm]
      rw [hexp, map_add, S.map_smul (Real.cos θ), S.map_smul (Real.sin θ), smul_neg, sub_neg_eq_add]
    rw [hrot_eq]
    calc ‖S (Complex.exp ((θ : ℂ) * Complex.I) • y)‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) • y‖ := hS_bound _
      _ = ‖Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖y‖ := norm_smul _ _
      _ = 1 * ‖y‖ := by rw [Complex.norm_exp_ofReal_mul_I]
      _ = ‖y‖ := one_mul _
  let T0 : Y →L[ℂ] E := T0_lin.mkContinuous 1 hT0_bound
  let T' : Y →L[ℂ] E := (‖T‖ : ℂ) • T0
  refine ⟨T', ?_, ?_⟩
  · ext x
    refine stateSpace_separates hbwip hu fun s hs => ?_
    change s ((‖T‖ : ℂ) • (S x.1 - Complex.I • S (Complex.I • x.1))) = s (T x)
    have hSx : S x.1 = ‖T‖⁻¹ • rePart hbwip hu (T x) := hS_ext ⟨x.1, x.2⟩
    have hSIx : S (Complex.I • x.1) = ‖T‖⁻¹ • rePart hbwip hu (T (Complex.I • x)) :=
      hS_ext ⟨Complex.I • x.1, X.smul_mem Complex.I x.2⟩
    rw [hSx, hSIx, map_smul, map_sub, map_smul s Complex.I, smul_eq_mul, smul_eq_mul]
    have hsc1 : s (‖T‖⁻¹ • rePart hbwip hu (T x)) = ((‖T‖⁻¹ : ℝ) : ℂ) * ((s (T x)).re : ℂ) := by
      change s (((‖T‖⁻¹ : ℝ) : ℂ) • rePart hbwip hu (T x)) = _
      rw [map_smul, smul_eq_mul, stateSpace_rePart hbwip hu (T x) hs]
    have hsc2 : s (‖T‖⁻¹ • rePart hbwip hu (T (Complex.I • x))) =
        ((‖T‖⁻¹ : ℝ) : ℂ) * ((-(s (T x)).im : ℝ) : ℂ) := by
      change s (((‖T‖⁻¹ : ℝ) : ℂ) • rePart hbwip hu (T (Complex.I • x))) = _
      rw [map_smul, smul_eq_mul, stateSpace_rePart hbwip hu (T (Complex.I • x)) hs,
        T.map_smul, map_smul, smul_eq_mul, Complex.I_mul_re]
    rw [hsc1, hsc2]
    have hT_neC : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT0
    calc (‖T‖ : ℂ) * (((‖T‖⁻¹ : ℝ) : ℂ) * ((s (T x)).re : ℂ) -
          Complex.I * (((‖T‖⁻¹ : ℝ) : ℂ) * ((-(s (T x)).im : ℝ) : ℂ)))
        = ((‖T‖ : ℂ) * ((‖T‖⁻¹ : ℝ) : ℂ)) * (((s (T x)).re : ℂ) + ((s (T x)).im : ℂ) * Complex.I) := by
            push_cast; ring
      _ = 1 * s (T x) := by
            rw [Complex.re_add_im]
            congr 1
            push_cast
            exact mul_inv_cancel₀ hT_neC
      _ = s (T x) := one_mul _
  · calc ‖T'‖ = ‖(‖T‖ : ℂ)‖ * ‖T0‖ := norm_smul _ _
      _ = ‖T‖ * ‖T0‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT_pos)]
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (LinearMap.mkContinuous_norm_le _ zero_le_one _)
          (le_of_lt hT_pos)
      _ = 1 * ‖T‖ := mul_comm _ _

end RealForm

end MO132610

namespace MO132610

theorem main_proof :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      (∀ ε : ℝ, 0 < ε → OMA.S_mo_132610.IsInjectiveWith (1 + ε) E) →
        OMA.S_mo_132610.IsInjectiveWith 1 E := by
  intro E _ _ _ hinj
  by_cases hnt : Nontrivial E
  · have hbwip : HasBWIP E := bwip_of_one_plus_injective E hinj
    obtain ⟨u, hu⟩ := @exists_extreme_point E _ _ _ hnt hbwip
    exact @injective_one_of_bwip_and_extreme E _ _ _ hnt hbwip u hu
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro Y _ _ _ X T
    refine ⟨0, ?_, by simp only [norm_zero, one_mul]; exact ContinuousLinearMap.opNorm_nonneg T⟩
    ext x
    exact Subsingleton.elim _ _

end MO132610

theorem OMA.solution : type_of% @OMA.S_mo_132610.main :=
  MO132610.main_proof
