import OMAStatements.S_arxiv_2502_01466
import Mathlib

open MeasureTheory Set Function
open scoped ENNReal

namespace OMA.S_arxiv_2502_01466

lemma int_sq_deriv (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    Integrable (fun t => h t ^ 2 + deriv h t ^ 2) := by
  have h1 : Continuous h := hc.continuous
  have h2 : Continuous (deriv h) := hc.continuous_deriv le_rfl
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (hs.comp_left (g := fun x : ℝ => x ^ 2) (by simp)).add
    ((hs.deriv).comp_left (g := fun x : ℝ => x ^ 2) (by simp))

lemma sq_le_int (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (y : ℝ) :
    h y ^ 2 ≤ ∫ t, (h t ^ 2 + deriv h t ^ 2) := by
  have h1 : Continuous h := hc.continuous
  have h2 : Continuous (deriv h) := hc.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set M' := max M |y| + 1
  have hM' : h M' = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hM hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have : |M'| = M' := abs_of_pos (by positivity)
    have := le_max_left M |y|
    linarith
  have hyM : y ≤ M' := by
    have := le_abs_self y
    have := le_max_right M |y|
    linarith
  have hderiv : ∀ x ∈ Set.uIcc y M', HasDerivAt (fun t => h t ^ 2) (2 * h x * deriv h x) x := by
    intro x _
    have := ((hc.differentiable (by norm_num) x).hasDerivAt).pow 2
    exact this.congr_deriv (by rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
  have hint : IntervalIntegrable (fun x => 2 * h x * deriv h x) MeasureTheory.volume y M' :=
    (by fun_prop : Continuous (fun x => 2 * h x * deriv h x)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hM'] at hftc
  have hle : ∫ x in y..M', -(h x ^ 2 + deriv h x ^ 2) ≤ ∫ x in y..M', 2 * h x * deriv h x := by
    apply intervalIntegral.integral_mono_on hyM
    · exact (by fun_prop : Continuous (fun x => -(h x ^ 2 + deriv h x ^ 2))).intervalIntegrable _ _
    · exact hint
    · intro x _
      nlinarith [sq_nonneg (h x + deriv h x)]
  rw [intervalIntegral.integral_neg] at hle
  have hle2 : ∫ x in y..M', (h x ^ 2 + deriv h x ^ 2) ≤ ∫ t, (h t ^ 2 + deriv h t ^ 2) := by
    rw [intervalIntegral.integral_of_le hyM]
    apply MeasureTheory.setIntegral_le_integral (int_sq_deriv h hc hs)
    exact Filter.Eventually.of_forall fun t => by positivity
  linarith

lemma strip_line (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (ε : ℝ) (hε : 0 ≤ ε) :
    ∫ y in Set.Ioo (-ε) ε, h y ^ 2 ≤ 2 * ε * ∫ t, (h t ^ 2 + deriv h t ^ 2) := by
  have h1 : Continuous h := hc.continuous
  calc ∫ y in Set.Ioo (-ε) ε, h y ^ 2 ≤ ∫ y in Set.Ioo (-ε) ε, ∫ t, (h t ^ 2 + deriv h t ^ 2) := by
        apply MeasureTheory.setIntegral_mono_on
        · exact ((by fun_prop : Continuous (fun y => h y ^ 2)).integrableOn_Icc).mono_set
            Set.Ioo_subset_Icc_self
        · exact MeasureTheory.integrableOn_const (by simp) (by simp)
        · exact measurableSet_Ioo
        · intro y _; exact sq_le_int h hc hs y
    _ = 2 * ε * ∫ t, (h t ^ 2 + deriv h t ^ 2) := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo]
        simp only [smul_eq_mul]
        rw [max_eq_left (by linarith)]
        ring


lemma sec_cs (f : Plane → ℝ) (hs : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (fun y => f (x, y)) := by
  obtain ⟨M, hM⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) M) fun y hy => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply hy
  have := hM hm
  rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
  exact le_trans (by simp [Prod.norm_def]) this

lemma sec_deriv (f : Plane → ℝ) (hc : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun y => f (x, y)) y = fderiv ℝ f (x, y) (0, 1) := by
  have h1 : HasDerivAt (fun y : ℝ => ((x, y) : Plane)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hc.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv

lemma strip_2d (f : Plane → ℝ) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (ε : ℝ)
    (hε : 0 ≤ ε) :
    ∫ p in Set.univ ×ˢ Set.Ioo (-ε) ε, f p ^ 2 ≤
      2 * ε * ∫ p, (f p ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2) := by
  have hfc : Continuous f := hc.continuous
  have hdc : Continuous (fun p => fderiv ℝ f p (0, 1)) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF : Integrable (fun p => f p ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hs.comp_left (g := fun x : ℝ => x ^ 2) (by simp)).add
      ((hs.fderiv_apply (𝕜 := ℝ) (0, 1)).comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have hf2 : Integrable (fun p => f p ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hs.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  rw [MeasureTheory.Measure.volume_eq_prod] at hF hf2 ⊢
  rw [MeasureTheory.setIntegral_prod _ hf2.integrableOn, MeasureTheory.Measure.restrict_univ,
    MeasureTheory.integral_prod _ hF, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_of_nonneg ?_ (hF.integral_prod_left.const_mul _) ?_
  · exact Filter.Eventually.of_forall fun x => MeasureTheory.setIntegral_nonneg measurableSet_Ioo
      fun y _ => sq_nonneg _
  · refine Filter.Eventually.of_forall fun x => ?_
    have := strip_line (fun y => f (x, y)) (hc.comp (contDiff_const.prodMk contDiff_id))
      (sec_cs f hs x) ε hε
    simp only [sec_deriv f hc x] at this
    exact this


lemma energy_int (f : Plane → ℝ) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun p => energyDensity f p) := by
  have h1 : Continuous (fun p => fderiv ℝ f p (1, 0)) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun p => fderiv ℝ f p (0, 1)) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine Continuous.integrable_of_hasCompactSupport (by unfold energyDensity; fun_prop) ?_
  exact ((hs.fderiv_apply (𝕜 := ℝ) (1, 0)).comp_left (g := fun x : ℝ => x ^ 2) (by simp)).add
      ((hs.fderiv_apply (𝕜 := ℝ) (0, 1)).comp_left (g := fun x : ℝ => x ^ 2) (by simp))

lemma subcrit_of_strip (D : Set Plane) (ε : ℝ) (hD : D ⊆ Set.univ ×ˢ Set.Ioo (-ε) ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) : IsSubcritical D 1 := by
  intro f hc hs
  unfold quadraticForm
  have hfc : Continuous f := hc.continuous
  have hdc : Continuous (fun p => fderiv ℝ f p (0, 1)) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf2 : Integrable (fun p => f p ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hs.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have hd2 : Integrable (fun p => (fderiv ℝ f p (0, 1)) ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hs.fderiv_apply (𝕜 := ℝ) (0, 1)).comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have hE : ∫ p, (fderiv ℝ f p (0, 1)) ^ 2 ≤ ∫ p, energyDensity f p :=
    MeasureTheory.integral_mono hd2 (energy_int f hc hs) fun p => by
      unfold energyDensity; exact le_add_of_nonneg_left (sq_nonneg _)
  have hDs : ∫ p in D, f p ^ 2 ≤ ∫ p in Set.univ ×ˢ Set.Ioo (-ε) ε, f p ^ 2 :=
    MeasureTheory.setIntegral_mono_set hf2.integrableOn
      (Filter.Eventually.of_forall fun p => sq_nonneg _) (Filter.Eventually.of_forall hD)
  have hstrip := strip_2d f hc hs ε hε0
  rw [MeasureTheory.integral_add hf2 hd2] at hstrip
  have hA : 0 ≤ ∫ p, f p ^ 2 := MeasureTheory.integral_nonneg fun p => sq_nonneg _
  have hB : 0 ≤ ∫ p, (fderiv ℝ f p (0, 1)) ^ 2 := MeasureTheory.integral_nonneg fun p => sq_nonneg _
  nlinarith

def ell (a b : ℝ) : Set Plane := {p | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 - 1 < 0}

lemma ell_strip (L ε : ℝ) (hε : 0 < ε) : ell L ε ⊆ Set.univ ×ˢ Set.Ioo (-ε) ε := by
  intro p hp
  simp only [ell, Set.mem_setOf_eq] at hp
  refine ⟨Set.mem_univ _, ?_⟩
  have h1 : 0 ≤ p.1 ^ 2 / L ^ 2 := by positivity
  have h2 : p.2 ^ 2 / ε ^ 2 < 1 := by linarith
  rw [div_lt_one (by positivity)] at h2
  exact abs_lt.mp (abs_lt_of_sq_lt_sq' h2 hε.le |> fun h => abs_lt.mpr h)


lemma ell_open (a b : ℝ) : IsOpen (ell a b) :=
  isOpen_lt (by fun_prop) continuous_const

lemma ell_bdd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ell a b ⊆ Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b := by
  intro p hp
  simp only [ell, Set.mem_setOf_eq] at hp
  have h1 : 0 ≤ p.1 ^ 2 / a ^ 2 := by positivity
  have h2 : 0 ≤ p.2 ^ 2 / b ^ 2 := by positivity
  have h3 : p.1 ^ 2 / a ^ 2 < 1 := by linarith
  have h4 : p.2 ^ 2 / b ^ 2 < 1 := by linarith
  rw [div_lt_one (by positivity)] at h3 h4
  exact ⟨abs_lt.mp (abs_lt_of_sq_lt_sq' h3 ha.le |> fun h => abs_lt.mpr h),
    abs_lt.mp (abs_lt_of_sq_lt_sq' h4 hb.le |> fun h => abs_lt.mpr h)⟩

lemma ell_convex (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Convex ℝ (ell a b) := by
  intro x hx y hy s t hs ht hst
  simp only [ell, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have key : ∀ u w : ℝ, (s * u + t * w) ^ 2 ≤ s * u ^ 2 + t * w ^ 2 := by
    intro u w
    have : t = 1 - s := by linarith
    subst this
    nlinarith [sq_nonneg (u - w), mul_nonneg hs ht]
  have k1 : (s * x.1 + t * y.1) ^ 2 / a ^ 2 ≤ s * (x.1 ^ 2 / a ^ 2) + t * (y.1 ^ 2 / a ^ 2) := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (key _ _) (by positivity)
  have k2 : (s * x.2 + t * y.2) ^ 2 / b ^ 2 ≤ s * (x.2 ^ 2 / b ^ 2) + t * (y.2 ^ 2 / b ^ 2) := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (key _ _) (by positivity)
  set X := x.1 ^ 2 / a ^ 2 + x.2 ^ 2 / b ^ 2
  set Y := y.1 ^ 2 / a ^ 2 + y.2 ^ 2 / b ^ 2
  have hpos : 0 < s * (1 - X) + t * (1 - Y) := by
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h] at hst ⊢
      have : t = 1 := by linarith
      rw [this]; linarith
    · have := mul_pos h (by linarith : (0:ℝ) < 1 - X)
      have := mul_nonneg ht (by linarith : (0:ℝ) ≤ 1 - Y)
      linarith
  nlinarith

lemma ell_analytic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : AnalyticRegion (ell a b) := by
  refine ⟨ell_open a b, ?_, ?_, ?_⟩
  · exact (Metric.isBounded_Icc (-(max a b)) (max a b) |>.prod
      (Metric.isBounded_Icc (-(max a b)) (max a b))).subset fun p hp => by
      have := ell_bdd a b ha hb hp
      simp only [Set.mem_prod, Set.mem_Ioo, Set.mem_Icc] at this ⊢
      have := le_max_left a b
      have := le_max_right a b
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · exact (ell_convex a b ha hb).isConnected ⟨0, by simp [ell]⟩
  · intro p hp
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun q => q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2 - 1,
      ?_, ?_, rfl⟩
    · intro q _
      have h1 : AnalyticAt ℝ (fun q : Plane => q.1) q := analyticAt_fst
      have h2 : AnalyticAt ℝ (fun q : Plane => q.2) q := analyticAt_snd
      exact (((h1.pow 2).div analyticAt_const (by positivity)).add
        ((h2.pow 2).div analyticAt_const (by positivity))).sub analyticAt_const
    · have hpn : p ∉ ell a b := by
        rw [(ell_open a b).frontier_eq] at hp
        exact hp.2
      simp only [ell, Set.mem_setOf_eq, not_lt] at hpn
      have hd : HasFDerivAt (fun q : Plane => q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2 - 1)
          ((2 * p.1 / a ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * p.2 / b ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have h1 : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
          hasFDerivAt_fst
        have h2 : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          hasFDerivAt_snd
        have h3 := HasFDerivAt.mul_const (h1.pow 2) ((a ^ 2)⁻¹)
        have h4 := HasFDerivAt.mul_const (h2.pow 2) ((b ^ 2)⁻¹)
        have e : (fun q : Plane => q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2 - 1) =
            fun q => q.1 ^ 2 * (a ^ 2)⁻¹ + q.2 ^ 2 * (b ^ 2)⁻¹ - 1 := by
          ext q; simp [div_eq_mul_inv]
        rw [e]
        refine ((h3.add h4).sub_const 1).congr_fderiv ?_
        ext v <;> simp <;> ring
      rw [hd.fderiv]
      intro h0
      have := congrArg (fun L => L p) h0
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        ContinuousLinearMap.zero_apply] at this
      have e : 2 * p.1 / a ^ 2 * p.1 + 2 * p.2 / b ^ 2 * p.2 = 2 * (p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2) := by
        ring
      linarith


lemma vol_upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    volume (ell a b) ≤ ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 * b) := by
  calc volume (ell a b) ≤ volume (Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b) := measure_mono (ell_bdd a b ha hb)
    _ = ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 * b) := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ioo]
      congr 2 <;> ring

lemma vol_lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤ volume (ell a b) := by
  calc ENNReal.ofReal a * ENNReal.ofReal b = volume (Set.Ioo (-(a / 2)) (a / 2) ×ˢ Set.Ioo (-(b / 2)) (b / 2)) := by
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo,
          Real.volume_Ioo]
        congr 2 <;> ring
    _ ≤ volume (ell a b) := by
      apply measure_mono
      rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      simp only [ell, Set.mem_setOf_eq]
      have e1 : p.1 ^ 2 < (a / 2) ^ 2 := by nlinarith
      have e2 : p.2 ^ 2 < (b / 2) ^ 2 := by nlinarith
      have f1 : p.1 ^ 2 / a ^ 2 < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have f2 : p.2 ^ 2 / b ^ 2 < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith


noncomputable def psi : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def phiR (R t : ℝ) : ℝ := psi (t / R)

noncomputable def fR (R : ℝ) (p : Plane) : ℝ := phiR R p.1 * phiR R p.2

lemma psi_cd : ContDiff ℝ 1 (psi : ℝ → ℝ) := psi.contDiff

lemma psi_zero (t : ℝ) (ht : 1 ≤ |t|) : psi t = 0 := by
  apply Function.notMem_support.mp
  rw [psi.support_eq]
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
  exact ht

lemma phiR_cd (R : ℝ) : ContDiff ℝ 1 (phiR R) := psi_cd.comp (contDiff_id.div_const R)

lemma phiR_zero (R : ℝ) (hR : 0 < R) (t : ℝ) (ht : R ≤ |t|) : phiR R t = 0 := by
  apply psi_zero
  rw [abs_div, abs_of_pos hR, le_div_iff₀ hR, one_mul]
  exact ht

lemma phiR_deriv (R : ℝ) (t : ℝ) : deriv (phiR R) t = deriv psi (t / R) / R := by
  have h := ((psi_cd.differentiable one_ne_zero (t / R)).hasDerivAt).comp t
    ((hasDerivAt_id t).div_const R)
  have h' : HasDerivAt (phiR R) (deriv psi (t / R) / R) t := by
    refine h.congr_deriv ?_
    ring
  exact h'.deriv

lemma phiR_cs (R : ℝ) (hR : 0 < R) : HasCompactSupport (phiR R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun t ht => by
    apply phiR_zero R hR
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    exact ht.le

lemma fR_cd (R : ℝ) : ContDiff ℝ 1 (fR R) :=
  ((phiR_cd R).comp contDiff_fst).mul ((phiR_cd R).comp contDiff_snd)

lemma fR_cs (R : ℝ) (hR : 0 < R) : HasCompactSupport (fR R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R) fun p hp => by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def,
      Real.norm_eq_abs, lt_max_iff] at hp
    unfold fR
    rcases hp with h | h
    · rw [phiR_zero R hR _ h.le, zero_mul]
    · rw [phiR_zero R hR _ h.le, mul_zero]

lemma fR_out (R : ℝ) (hR : 0 < R) (p : Plane) (hp : p ∉ ell (2 * R) (2 * R)) : fR R p = 0 := by
  by_contra h
  unfold fR at h
  have h1 : |p.1| < R := by
    by_contra h'; exact h (by rw [phiR_zero R hR _ (not_lt.mp h'), zero_mul])
  have h2 : |p.2| < R := by
    by_contra h'; exact h (by rw [phiR_zero R hR _ (not_lt.mp h'), mul_zero])
  apply hp
  simp only [ell, Set.mem_setOf_eq]
  have e1 : p.1 ^ 2 < R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg p.1]
  have e2 : p.2 ^ 2 < R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg p.2]
  have f1 : p.1 ^ 2 / (2 * R) ^ 2 < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have f2 : p.2 ^ 2 / (2 * R) ^ 2 < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma sec_deriv1 (f : Plane → ℝ) (hc : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun x => f (x, y)) x = fderiv ℝ f (x, y) (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => ((x, y) : Plane)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hc.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x h1).deriv

lemma fR_energy (R : ℝ) (p : Plane) : energyDensity (fR R) p =
    (deriv (phiR R) p.1) ^ 2 * (phiR R p.2) ^ 2 + (phiR R p.1) ^ 2 * (deriv (phiR R) p.2) ^ 2 := by
  obtain ⟨x, y⟩ := p
  unfold energyDensity
  rw [← sec_deriv1 (fR R) (fR_cd R) x y, ← sec_deriv (fR R) (fR_cd R) x y]
  simp only [fR]
  rw [deriv_mul_const ((phiR_cd R).differentiable one_ne_zero x),
    deriv_const_mul _ ((phiR_cd R).differentiable one_ne_zero y)]
  ring


lemma I1 (R : ℝ) (hR : 0 < R) : ∫ t, phiR R t ^ 2 = R * ∫ t, psi t ^ 2 := by
  have := MeasureTheory.Measure.integral_comp_div (fun u => psi u ^ 2) R
  rw [abs_of_pos hR, smul_eq_mul] at this
  exact this

lemma I2 (R : ℝ) (hR : 0 < R) : ∫ t, deriv (phiR R) t ^ 2 = (∫ t, deriv psi t ^ 2) / R := by
  simp_rw [phiR_deriv, div_pow]
  rw [MeasureTheory.integral_div]
  have := MeasureTheory.Measure.integral_comp_div (fun u => deriv psi u ^ 2) R
  rw [abs_of_pos hR, smul_eq_mul] at this
  rw [this]
  field_simp

lemma phi_int (R : ℝ) (hR : 0 < R) : Integrable (fun t => phiR R t ^ 2) := by
  have hc : Continuous (phiR R) := (phiR_cd R).continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((phiR_cs R hR).comp_left (g := fun x : ℝ => x ^ 2) (by simp))

lemma dphi_int (R : ℝ) (hR : 0 < R) : Integrable (fun t => deriv (phiR R) t ^ 2) := by
  have hc : Continuous (deriv (phiR R)) := (phiR_cd R).continuous_deriv le_rfl
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((phiR_cs R hR).deriv.comp_left (g := fun x : ℝ => x ^ 2) (by simp))

lemma int_f2 (R : ℝ) : ∫ p, fR R p ^ 2 = (∫ t, phiR R t ^ 2) ^ 2 := by
  simp_rw [fR, mul_pow]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun t => phiR R t ^ 2) (fun t => phiR R t ^ 2)]
  ring

lemma int_E (R : ℝ) (hR : 0 < R) : ∫ p, energyDensity (fR R) p =
    2 * (∫ t, deriv (phiR R) t ^ 2) * ∫ t, phiR R t ^ 2 := by
  simp_rw [fR_energy]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_add ((dphi_int R hR).mul_prod (phi_int R hR))
      ((phi_int R hR).mul_prod (dphi_int R hR)),
    MeasureTheory.integral_prod_mul (fun t => deriv (phiR R) t ^ 2) (fun t => phiR R t ^ 2),
    MeasureTheory.integral_prod_mul (fun t => phiR R t ^ 2) (fun t => deriv (phiR R) t ^ 2)]
  ring

lemma B_ge : 1 ≤ ∫ t, psi t ^ 2 := by
  have hc : Continuous (psi : ℝ → ℝ) := psi_cd.continuous
  have hint : Integrable (fun t => psi t ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (psi.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  calc (1 : ℝ) = ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc]; norm_num
    _ = ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), psi t ^ 2 := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        intro t ht
        have : psi t = 1 := by
          apply psi.one_of_mem_closedBall
          rw [Real.closedBall_eq_Icc]
          change t ∈ Set.Icc (0 - 1 / 2) (0 + 1 / 2)
          simpa using ht
        simp [this]
    _ ≤ ∫ t, psi t ^ 2 :=
        MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => sq_nonneg _)


end OMA.S_arxiv_2502_01466

open OMA.S_arxiv_2502_01466

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro h
  have hM : 0 ≤ ∫ t, deriv psi t ^ 2 := MeasureTheory.integral_nonneg fun t => sq_nonneg _
  have hB := B_ge
  set M := ∫ t, deriv psi t ^ 2
  set B := ∫ t, psi t ^ 2
  set R := 2 * M + 1 with hRdef
  have hR : 0 < R := by linarith
  set L := 64 * R ^ 2 + 1 with hLdef
  have hL : 0 < L := by positivity
  have hvol : volume (ell (2 * R) (2 * R)) < volume (ell L (1 / 4)) := by
    calc volume (ell (2 * R) (2 * R)) ≤ ENNReal.ofReal (2 * (2 * R)) * ENNReal.ofReal (2 * (2 * R)) :=
          vol_upper _ _ (by positivity) (by positivity)
      _ < ENNReal.ofReal L * ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
      _ ≤ volume (ell L (1 / 4)) := vol_lower L (1 / 4) hL (by norm_num)
  have hsub := h (ell (2 * R) (2 * R)) (ell L (1 / 4)) (ell_analytic _ _ (by positivity) (by positivity))
    (ell_analytic L (1 / 4) hL (by norm_num)) hvol 1 one_pos
    (subcrit_of_strip _ (1 / 4) (ell_strip L (1 / 4) (by norm_num)) (by norm_num) le_rfl)
  have hQ := hsub (fR R) (fR_cd R) (fR_cs R hR)
  unfold quadraticForm at hQ
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [fR_out R hR p hp]; ring),
    int_E R hR, int_f2 R, I1 R hR, I2 R hR] at hQ
  have e : 2 * (M / R) * (R * B) = 2 * M * B := by field_simp
  rw [e] at hQ
  nlinarith
