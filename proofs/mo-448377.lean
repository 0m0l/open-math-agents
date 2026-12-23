import OMAStatements.S_mo_448377
import Mathlib

open MeasureTheory Metric Set Filter Topology
open OMA.S_mo_448377

noncomputable def H448 (a : ℝ) : ℝ := ∫ s in a..(1:ℝ), 2 * Real.sqrt (1 - s^2)

lemma H448_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H448 (Ioo (-1) 1) := by
  have hc : Continuous (fun s : ℝ => 2 * Real.sqrt (1 - s^2)) := by fun_prop
  have hd : ∀ a : ℝ, HasDerivAt H448 (-(2 * Real.sqrt (1 - a^2))) a := by
    intro a
    exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun a _ => (hd a).differentiableAt.differentiableWithinAt, ?_⟩
  have he : deriv H448 = fun a => -(2 * Real.sqrt (1 - a^2)) := funext fun a => (hd a).deriv
  rw [he]
  refine (contDiffOn_const.mul (ContDiffOn.sqrt ?_ ?_)).neg
  · exact (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
  · intro x hx
    have : x^2 < 1 := by nlinarith [hx.1, hx.2]
    exact ne_of_gt (by linarith)

lemma memball448 (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    z ∈ ball w r ↔ (z.re - w.re)^2 + (z.im - w.im)^2 < r^2 := by
  rw [mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hr]

lemma stdlens448 (h r : ℝ) (hh : 0 < h) (hr : h < r) :
    volume.real (ball (-(h:ℂ)) r ∩ ball (h:ℂ) r) = 2 * (r^2 * H448 (h / r)) := by
  have hr0 : 0 < r := hh.trans hr
  let S : Set (ℝ × ℝ) := {p | (|p.1| + h)^2 + p.2^2 < r^2}
  have hS : MeasurableSet S := by
    apply IsOpen.measurableSet
    exact isOpen_lt (by fun_prop) continuous_const
  have h1 : ball (-(h:ℂ)) r ∩ ball (h:ℂ) r = Complex.measurableEquivRealProd ⁻¹' S := by
    ext z
    rw [mem_inter_iff, memball448 _ _ hr0, memball448 _ _ hr0]
    simp only [S, mem_preimage, mem_setOf_eq, Complex.measurableEquivRealProd_apply,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      sub_zero, sub_neg_eq_add]
    rcases le_total 0 z.re with hz | hz
    · rw [abs_of_nonneg hz]
      constructor
      · intro H; exact H.1
      · intro H
        refine ⟨H, ?_⟩
        nlinarith [mul_nonneg hz hh.le]
    · rw [abs_of_nonpos hz]
      have e : (-z.re + h)^2 = (z.re - h)^2 := by ring
      rw [e]
      constructor
      · intro H; exact H.2
      · intro H
        refine ⟨?_, H⟩
        nlinarith [mul_nonneg (neg_nonneg.2 hz) hh.le]
  have h2 : volume (ball (-(h:ℂ)) r ∩ ball (h:ℂ) r) = volume S := by
    rw [h1]
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage hS.nullMeasurableSet
  let f : ℝ → ℝ := fun x => 2 * Real.sqrt (r^2 - (x + h)^2)
  have hf : Continuous f := by
    simp only [f]; fun_prop
  have h3 : volume S = ∫⁻ x : ℝ, ENNReal.ofReal (f |x|) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS]
    refine lintegral_congr fun x => ?_
    have : Prod.mk x ⁻¹' S = Ioo (-Real.sqrt (r^2 - (|x| + h)^2))
        (Real.sqrt (r^2 - (|x| + h)^2)) := by
      ext y
      simp only [S, mem_preimage, mem_setOf_eq, mem_Ioo]
      rw [← abs_lt, Real.lt_sqrt (abs_nonneg y), sq_abs]
      constructor <;> intro H <;> linarith
    rw [this, Real.volume_Ioo]
    congr 1
    simp only [f]; ring
  have h4 : volume.real (ball (-(h:ℂ)) r ∩ ball (h:ℂ) r) = ∫ x : ℝ, f |x| := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · rw [measureReal_def, h2, h3]
    · exact Eventually.of_forall fun x => by
        simp only [f, Pi.zero_apply]; positivity
    · exact (hf.comp continuous_abs).aestronglyMeasurable
  have h5 : ∫ x in Ioi (0:ℝ), f x = ∫ x in (0:ℝ)..(r - h), f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self ?_
    intro x hx
    have h0 : 0 < x := hx.1
    have : r - h < x := by
      by_contra hc
      exact hx.2 ⟨h0, not_lt.1 hc⟩
    have : r^2 - (x + h)^2 ≤ 0 := by nlinarith
    simp only [f, Real.sqrt_eq_zero'.2 this, mul_zero]
  have h6 : ∫ x in (0:ℝ)..(r - h), f x = ∫ t in h..r, 2 * Real.sqrt (r^2 - t^2) := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := r - h)
      (fun t => 2 * Real.sqrt (r^2 - t^2)) h
    rw [zero_add, sub_add_cancel] at this
    exact this
  have h7 : ∫ t in h..r, 2 * Real.sqrt (r^2 - t^2) = r^2 * H448 (h / r) := by
    have := intervalIntegral.smul_integral_comp_mul_left (a := h / r) (b := 1)
      (fun t => 2 * Real.sqrt (r^2 - t^2)) r
    have e1 : r * (h / r) = h := by field_simp
    rw [e1, mul_one, smul_eq_mul] at this
    rw [← this]
    have e2 : (fun x => 2 * Real.sqrt (r^2 - (r * x)^2))
        = fun x => r * (2 * Real.sqrt (1 - x^2)) := by
      funext x
      have : r^2 - (r * x)^2 = r^2 * (1 - x^2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
      ring
    rw [e2, intervalIntegral.integral_const_mul]
    unfold H448
    ring
  rw [h4, integral_comp_abs, h5, h6, h7]

lemma lens448 (p q : ℂ) (h r : ℝ) (hh : 0 < h) (hpq : ‖q - p‖ = 2 * h) :
    volume.real (ball p r ∩ ball q r) = volume.real (ball (-(h:ℂ)) r ∩ ball (h:ℂ) r) := by
  have hhc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let u : ℂ := (q - p) / (2 * (h:ℂ))
  have hu : ‖u‖ = 1 := by
    have h2h : ‖(2:ℂ) * (h:ℂ)‖ = 2 * h := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      norm_num
    have h2pos : (2:ℝ) * h ≠ 0 := by positivity
    show ‖(q - p) / (2 * (h:ℂ))‖ = 1
    rw [norm_div, hpq, h2h]
    exact div_self h2pos
  let c : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have hT : MeasurePreserving (fun z : ℂ => (p + q) / 2 + u * z) volume volume :=
    (measurePreserving_add_left volume ((p + q) / 2)).comp (rotation c).measurePreserving
  have key : ∀ z w v : ℂ, (p + q) / 2 + u * z - v = u * (z - w) →
      dist ((p + q) / 2 + u * z) v = dist z w := by
    intro z w v e
    rw [dist_eq_norm, dist_eq_norm, e, norm_mul, hu, one_mul]
  have e : (fun z : ℂ => (p + q) / 2 + u * z) ⁻¹' (ball p r ∩ ball q r)
      = ball (-(h:ℂ)) r ∩ ball (h:ℂ) r := by
    ext z
    have k1 : dist ((p + q) / 2 + u * z) p = dist z (-(h:ℂ)) := by
      apply key
      simp only [u]; field_simp; ring
    have k2 : dist ((p + q) / 2 + u * z) q = dist z (h:ℂ) := by
      apply key
      simp only [u]; field_simp; ring
    simp only [mem_preimage, mem_inter_iff, mem_ball, k1, k2]
  have := hT.measure_preimage (s := ball p r ∩ ball q r)
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet
  rw [e] at this
  rw [measureReal_def, measureReal_def, this]

lemma homot448 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y]
    (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h : ∀ k : C(X, Y), k.Homotopic (ContinuousMap.const X y) := fun k =>
    hy.comp (ContinuousMap.Homotopic.refl k)
  exact (h f).trans (h g).symm

lemma flat448 (φ g : ℝ → ℝ) (a : ℝ) (hφ : ContDiffAt ℝ 2 φ a) (he : φ =ᶠ[𝓝 a] g)
    (h0 : ∀ r, 0 < r → r ≤ a → g r = 0) (ha : 0 < a)
    (hlow : ∀ t, 0 < t → t < 1/10 → t^2 / 32 ≤ g (a + t)) : False := by
  have hev : ∀ᶠ r in 𝓝 a, ContDiffAt ℝ 2 φ r ∧ φ r = g r ∧ 0 < r :=
    (hφ.eventually (by decide)).and (he.and (eventually_gt_nhds ha))
  obtain ⟨η, hη, hU⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have haU : a ∈ ball a η := mem_ball_self hη
  have hC : ContDiffOn ℝ 2 φ (ball a η) := fun r hr => (hU r hr).1.contDiffWithinAt
  have hC1 : ContDiffOn ℝ 1 (deriv φ) (ball a η) :=
    hC.deriv_of_isOpen isOpen_ball (by norm_num)
  have hC0 : ContDiffOn ℝ 0 (deriv (deriv φ)) (ball a η) :=
    hC1.deriv_of_isOpen isOpen_ball (by norm_num)
  have hsub : ∀ r ∈ Ioo (a - η) a, r ∈ ball a η := by
    intro r hr
    rw [Real.ball_eq_Ioo]
    exact ⟨hr.1, by linarith [hr.2]⟩
  have hz : ∀ r ∈ Ioo (a - η) a, φ r = 0 := by
    intro r hr
    have := hU r (hsub r hr)
    rw [this.2.1]
    exact h0 r this.2.2 hr.2.le
  have hz1 : ∀ r ∈ Ioo (a - η) a, deriv φ r = 0 := by
    intro r hr
    have : φ =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hz s hs
    rw [this.deriv_eq]; simp
  have hz2 : ∀ r ∈ Ioo (a - η) a, deriv (deriv φ) r = 0 := by
    intro r hr
    have : deriv φ =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hz1 s hs
    rw [this.deriv_eq]; simp
  have lim : ∀ ψ : ℝ → ℝ, ContinuousAt ψ a → (∀ r ∈ Ioo (a - η) a, ψ r = 0) → ψ a = 0 := by
    intro ψ hψ hψ0
    have t1 : Tendsto ψ (𝓝[<] a) (𝓝 (ψ a)) := hψ.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto ψ (𝓝[<] a) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show a - η < a by linarith)] with s hs
      exact (hψ0 s hs).symm
    exact tendsto_nhds_unique t1 t2
  have hnh : ball a η ∈ 𝓝 a := isOpen_ball.mem_nhds haU
  have v0 : φ a = 0 := lim φ hφ.continuousAt hz
  have v1 : deriv φ a = 0 := lim _ (hC1.continuousOn.continuousAt hnh) hz1
  have v2 : deriv (deriv φ) a = 0 := lim _ (hC0.continuousOn.continuousAt hnh) hz2
  have hd : HasDerivAt (deriv φ) 0 a := by
    have := ((hC1.contDiffAt hnh).differentiableAt (by norm_num)).hasDerivAt
    rwa [v2] at this
  have ho := (hasDerivAt_iff_isLittleO.1 hd).def (show (0:ℝ) < 1/64 by norm_num)
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 ho
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 < t ∧ t < min (min η δ) (1/10) :=
    exists_between (lt_min (lt_min hη hδ) (by norm_num))
  have htη : t < η := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ : t < δ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : t < 1/10 := ht.trans_le (min_le_right _ _)
  have hI : ∀ r ∈ Icc a (a + t), r ∈ ball a η := by
    intro r hr
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope φ (show a < a + t by linarith)
    (hC.continuousOn.mono hI)
    (fun r hr => ((hU r (hI r (Ioo_subset_Icc_self hr))).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
  have hsδ : s ∈ ball a δ := by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb := hD s hsδ
  rw [v1, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < s - a by linarith [hs.1])] at hb
  have hb' : deriv φ s ≤ 1/64 * t :=
    (le_abs_self _).trans (hb.trans (by linarith [hs.2]))
  have e1 : a + t - a = t := by ring
  rw [v0, sub_zero, e1, eq_div_iff ht0.ne'] at hslope
  have hval : φ (a + t) = g (a + t) :=
    (hU _ (hI _ ⟨by linarith, le_refl _⟩)).2.1
  have hl := hlow t ht0 ht1
  have hm := mul_le_mul_of_nonneg_right hb' ht0.le
  have hp : 0 < t^2 := by positivity
  nlinarith

lemma zero448 (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 5/4) :
    (ball (⟨-1, 0⟩ : ℂ) r ∩ ball (⟨1, 0⟩ : ℂ) r) \ ball (⟨0, 1/2⟩ : ℂ) r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  apply hz.2
  have h1 := (memball448 _ _ hr0).1 hz.1.1
  have h2 := (memball448 _ _ hr0).1 hz.1.2
  rw [memball448 _ _ hr0]
  dsimp only at h1 h2 ⊢
  simp only [sub_neg_eq_add, sub_zero] at h1 h2 ⊢
  have hr2 : r^2 ≤ (5/4)^2 := pow_le_pow_left₀ hr0.le hr 2
  have hy2 : z.im^2 < (3/4)^2 := by nlinarith [sq_nonneg z.re]
  have hy : -(3/4) < z.im := (abs_lt_of_sq_lt_sq' hy2 (by norm_num)).1
  rcases le_total 0 z.re with hx | hx
  · nlinarith
  · nlinarith

lemma low448 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1/10) :
    t^2 / 32 ≤ volume.real ((ball (⟨-1, 0⟩ : ℂ) (5/4 + t) ∩ ball (⟨1, 0⟩ : ℂ) (5/4 + t))
      \ ball (⟨0, 1/2⟩ : ℂ) (5/4 + t)) := by
  have hr0 : (0:ℝ) < 5/4 + t := by linarith
  let Q : Set (ℝ × ℝ) := Icc 0 (t/8) ×ˢ Icc (-(3/4) - 5*t/4) (-(3/4) - t)
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQv : volume.real (Complex.measurableEquivRealProd ⁻¹' Q) = t^2/32 := by
    rw [measureReal_def,
      Complex.volume_preserving_equiv_real_prod.measure_preimage hQ.nullMeasurableSet]
    simp only [Q]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← hQv]
  have hfin : volume ((ball (⟨-1, 0⟩ : ℂ) (5/4 + t) ∩ ball (⟨1, 0⟩ : ℂ) (5/4 + t))
      \ ball (⟨0, 1/2⟩ : ℂ) (5/4 + t)) ≠ ⊤ :=
    ((measure_mono (fun z hz => hz.1.1)).trans_lt
      (measure_ball_lt_top (x := (⟨-1, 0⟩ : ℂ)) (r := 5/4 + t))).ne
  refine measureReal_mono ?_ hfin
  intro z hz
  simp only [Q, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod,
    mem_Icc] at hz
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hz
  have hy2 : z.im^2 ≤ (3/4 + 5*t/4)^2 := by apply sq_le_sq' <;> linarith
  have hx2 : (z.re + 1)^2 ≤ (1 + t/8)^2 := by apply sq_le_sq' <;> linarith
  have hx3 : (z.re - 1)^2 ≤ (1 + t/8)^2 := by apply sq_le_sq' <;> linarith
  have htt : t * t < t * (1/10) := mul_lt_mul_of_pos_left ht1 ht0
  have key : (1 + t/8)^2 + (3/4 + 5*t/4)^2 < (5/4 + t)^2 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [memball448 _ _ hr0]
    dsimp only
    simp only [sub_neg_eq_add, sub_zero]
    linarith
  · rw [memball448 _ _ hr0]
    dsimp only
    simp only [sub_zero]
    linarith
  · rw [memball448 _ _ hr0]
    dsimp only
    simp only [sub_zero, not_lt]
    have h3 : (5/4 + t)^2 ≤ (1/2 - z.im)^2 := pow_le_pow_left₀ hr0.le (by linarith) 2
    have h4 : (1/2 - z.im)^2 = (z.im - 1/2)^2 := by ring
    linarith [sq_nonneg z.re]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_448377.main := by
  intro M hM
  have htube : ∀ r : ℝ, tube M r = ball !₂[(-1 : ℝ), 0] r ∪ ball !₂[(1 : ℝ), 0] r
      ∪ ball !₂[(0 : ℝ), 1 / 2] r := by
    intro r
    ext x
    have hne : M.Nonempty := by rw [hM]; exact insert_nonempty _ _
    simp only [tube, mem_setOf_eq, Metric.infDist_lt_iff hne, mem_union, mem_ball]
    rw [hM]
    simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, or_assoc]
  constructor
  · intro hV
    obtain ⟨pA, hpA⟩ : ∃ p : ℂ, p = ⟨-1, 0⟩ := ⟨_, rfl⟩
    obtain ⟨pB, hpB⟩ : ∃ p : ℂ, p = ⟨1, 0⟩ := ⟨_, rfl⟩
    obtain ⟨pC, hpC⟩ : ∃ p : ℂ, p = ⟨0, 1/2⟩ := ⟨_, rfl⟩
    let e := Complex.orthonormalBasisOneI.repr
    have eA : e pA = !₂[(-1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [e, hpA, Complex.orthonormalBasisOneI_repr_apply]
    have eB : e pB = !₂[(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [e, hpB, Complex.orthonormalBasisOneI_repr_apply]
    have eC : e pC = !₂[(0 : ℝ), 1 / 2] := by
      ext i; fin_cases i <;> simp [e, hpC, Complex.orthonormalBasisOneI_repr_apply]
    have hpre : ∀ (w : ℂ) (r : ℝ), e ⁻¹' ball (e w) r = ball w r := by
      intro w r
      ext z
      simp only [mem_preimage, mem_ball, e.dist_map]
    have hvol : ∀ r : ℝ, (volume (tube M r)).toReal
        = volume.real (ball pA r ∪ ball pB r ∪ ball pC r) := by
      intro r
      have hm : MeasurableSet (tube M r) := by
        rw [htube r]
        exact (measurableSet_ball.union measurableSet_ball).union measurableSet_ball
      have := e.measurePreserving.measure_preimage hm.nullMeasurableSet
      rw [measureReal_def, ← this, htube r, ← eA, ← eB, ← eC, preimage_union, preimage_union,
        hpre, hpre, hpre]
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = volume.real (ball (0:ℂ) 1) := ⟨_, rfl⟩
    have hball : ∀ (w : ℂ) (r : ℝ), 0 < r → volume.real (ball w r) = r^2 * K := by
      intro w r hr
      rw [hK, measureReal_def, measureReal_def,
        Measure.addHaar_ball_of_pos volume w hr, Complex.finrank_real_complex,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    let g : ℝ → ℝ := fun r => volume.real ((ball pA r ∩ ball pB r) \ ball pC r)
    have hIE : ∀ r : ℝ, volume.real (ball pA r ∪ ball pB r ∪ ball pC r)
        = volume.real (ball pA r) + volume.real (ball pB r) + volume.real (ball pC r)
          - volume.real (ball pA r ∩ ball pC r) - volume.real (ball pB r ∩ ball pC r)
          - g r := by
      intro r
      simp only [g]
      have key : ∀ A B C : Set ℂ, MeasurableSet B → MeasurableSet C → volume A ≠ ⊤ →
          volume B ≠ ⊤ → volume C ≠ ⊤ →
          volume.real (A ∪ B ∪ C) = volume.real A + volume.real B + volume.real C
            - volume.real (A ∩ C) - volume.real (B ∩ C) - volume.real ((A ∩ B) \ C) := by
        intro A B C mB mC fA fB fC
        have fAC : volume (A ∪ C) ≠ ⊤ := measure_union_ne_top fA fC
        have u1 := measureReal_union_add_inter (μ := volume) (s := A) mC fA fC
        have u2 := measureReal_union_add_inter (μ := volume) (s := A ∪ C) mB fAC fB
        have e1 : A ∪ B ∪ C = (A ∪ C) ∪ B := union_right_comm _ _ _
        have fI : volume ((A ∪ C) ∩ B) ≠ ⊤ :=
          ((measure_mono inter_subset_right).trans_lt fB.lt_top).ne
        have u3 := measureReal_inter_add_diff (μ := volume) (s := (A ∪ C) ∩ B) mC fI
        have e2 : (A ∪ C) ∩ B ∩ C = B ∩ C := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
        have e3 : ((A ∪ C) ∩ B) \ C = (A ∩ B) \ C := by
          ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]; tauto
        rw [e2, e3] at u3
        rw [e1]
        linarith
      exact key _ _ _ measurableSet_ball measurableSet_ball measure_ball_lt_top.ne
        measure_ball_lt_top.ne measure_ball_lt_top.ne
    obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = Real.sqrt 5 / 4 := ⟨_, rfl⟩
    have hh : 0 < h := by rw [hhdef]; positivity
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hhsq : h^2 = 5/16 := by
      rw [hhdef, div_pow, h5]; norm_num
    have hhlt : h < 5/4 := by nlinarith
    have hnorm : ∀ z : ℂ, Complex.normSq z = 5/4 → ‖z‖ = 2 * h := by
      intro z hz
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [Complex.sq_norm, hz, mul_pow, hhsq]; norm_num
    have nA : ‖pC - pA‖ = 2 * h := by
      apply hnorm
      rw [hpA, hpC, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      norm_num
    have nB : ‖pC - pB‖ = 2 * h := by
      apply hnorm
      rw [hpB, hpC, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      norm_num
    let F : ℝ → ℝ := fun r => 3 * (r^2 * K) - 4 * (r^2 * H448 (h / r))
    have hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (5/4) := by
      have hmem : h / (5/4) ∈ Ioo (-1:ℝ) 1 := by
        constructor
        · have : 0 < h / (5/4) := by positivity
          linarith
        · rw [div_lt_one (by norm_num)]; exact hhlt
      have hH : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H448 (h / (5/4)) :=
        H448_smooth.contDiffAt (isOpen_Ioo.mem_nhds hmem)
      have hdiv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => h / r) (5/4) :=
        contDiffAt_const.div contDiffAt_id (by norm_num)
      have hcomp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => H448 (h / r)) (5/4) :=
        ContDiffAt.comp (5/4 : ℝ) (g := H448) (f := fun r : ℝ => h / r) hH hdiv
      have hsq : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => r^2) (5/4) :=
        contDiffAt_id.pow 2
      exact (contDiffAt_const.mul (hsq.mul contDiffAt_const)).sub
        (contDiffAt_const.mul (hsq.mul hcomp))
    have hφ := hF.sub hV
    have heq : (fun r => F r - (volume (tube M r)).toReal) =ᶠ[𝓝 (5/4)] g := by
      filter_upwards [eventually_gt_nhds hhlt] with r hr
      have hr0 : 0 < r := hh.trans hr
      rw [hvol r, hIE r, hball pA r hr0, hball pB r hr0, hball pC r hr0,
        lens448 pA pC h r hh nA, lens448 pB pC h r hh nB, stdlens448 h r hh hr]
      simp only [F]
      ring
    refine flat448 _ g (5/4) (hφ.of_le (WithTop.coe_le_coe.2 le_top)) heq ?_ (by norm_num) ?_
    · intro r hr0 hr
      simp only [g, hpA, hpB, hpC]
      rw [zero448 r hr0 hr, measureReal_empty]
    · intro t ht0 ht1
      simp only [g, hpA, hpB, hpC]
      exact low448 t ht0 ht1
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    have hstar : ∀ r : ℝ, 5/4 ≤ r → ContractibleSpace (tube M r) := by
      intro r hr
      have h0 : ∀ a b : ℝ, a^2 + b^2 < (5/4)^2 →
          (0 : EuclideanSpace ℝ (Fin 2)) ∈ ball !₂[a, b] r := by
        intro a b hab
        have hr0 : 0 < r := by linarith
        rw [mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr0]
        simp [Fin.sum_univ_two]
        nlinarith
      have hA := h0 (-1) 0 (by norm_num)
      have hB := h0 1 0 (by norm_num)
      have hC := h0 0 (1/2) (by norm_num)
      have hs : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) (tube M r) := by
        rw [htube r]
        exact (((convex_ball _ _).starConvex hA).union ((convex_ball _ _).starConvex hB)).union
          ((convex_ball _ _).starConvex hC)
      have hne : (tube M r).Nonempty := by
        rw [htube r]
        exact ⟨0, Or.inr hC⟩
      exact hs.contractibleSpace hne
    have c1 := hstar (5/4) le_rfl
    have c2 := hstar (5/4 + ε) (by linarith)
    have hsub : tube M (5/4) ⊆ tube M (5/4 + ε) := by
      intro x hx
      simp only [tube, mem_setOf_eq] at hx ⊢
      linarith
    let i : C(tube M (5/4), tube M (5/4 + ε)) :=
      ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
    obtain ⟨x0⟩ : Nonempty (tube M (5/4)) := inferInstance
    let j : C(tube M (5/4 + ε), tube M (5/4)) := ContinuousMap.const _ x0
    exact ⟨{ toFun := i, invFun := j, left_inv := homot448 _ _, right_inv := homot448 _ _ },
      fun x => rfl⟩
