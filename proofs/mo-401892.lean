import OMAStatements.S_mo_401892

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Mo401892

open OMA.S_mo_401892

noncomputable def Z (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

noncomputable def Hk (k : ℕ) (p : ℝ × ℝ) : ℝ := (Z p ^ k).re

noncomputable def Bb (p : ℝ × ℝ) : ℝ := (1 - p.1 ^ 2 - p.2 ^ 2) ^ 2

noncomputable def uk (k : ℕ) (p : ℝ × ℝ) : ℝ := Hk k p + Real.sqrt k * Bb p

lemma contDiff_Z : ContDiff ℝ ∞ Z := by
  unfold Z
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

lemma contDiff_uk (k : ℕ) : ContDiff ℝ ∞ (uk k) := by
  unfold uk Hk Bb
  exact (Complex.reCLM.contDiff.comp (contDiff_Z.pow k)).add
    (contDiff_const.mul (by fun_prop))

lemma normSq_Z (p : ℝ × ℝ) : Complex.normSq (Z p) = p.1 ^ 2 + p.2 ^ 2 :=
  Complex.normSq_add_mul_I p.1 p.2

lemma Hk_sq_le (k : ℕ) (p : ℝ × ℝ) : Hk k p ^ 2 ≤ (p.1 ^ 2 + p.2 ^ 2) ^ k := by
  have h := Complex.re_sq_le_normSq (Z p ^ k)
  rw [map_pow, normSq_Z] at h
  unfold Hk; nlinarith

lemma trace (k : ℕ) (θ : ℝ) : uk k (circlePoint θ) = Real.cos (k * θ) := by
  have hB : Bb (circlePoint θ) = 0 := by
    simp only [Bb, circlePoint]
    have := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hZ : Z (circlePoint θ) ^ k = Complex.cos (k * θ) + Complex.sin (k * θ) * Complex.I := by
    simp only [Z, circlePoint]
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_mul_I_pow]
  simp only [uk, Hk, hB, mul_zero, add_zero, hZ]
  rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have h1 : ((k : ℂ) * (θ : ℂ)) = ((k * θ : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  ring

/-! ### Partial derivatives -/

lemma deriv_fst (k : ℕ) (p : ℝ × ℝ) :
    fderiv ℝ (uk k) p ((1 : ℝ), (0 : ℝ)) =
      ((k : ℂ) * Z p ^ (k - 1)).re + Real.sqrt k * (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.1) := by
  obtain ⟨a, b⟩ := p
  have hslice : HasDerivAt (fun t : ℝ => uk k (t, b))
      (((k : ℂ) * Z (a, b) ^ (k - 1)).re + Real.sqrt k * (-4 * (1 - a ^ 2 - b ^ 2) * a)) a := by
    have hz : HasDerivAt (fun t : ℝ => (t : ℂ) + (b : ℂ) * Complex.I) 1 a :=
      ((hasDerivAt_id a).ofReal_comp).add_const _
    have hp := hz.pow k
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hp
    have hb : HasDerivAt (fun t : ℝ => (1 - t ^ 2 - b ^ 2) ^ 2)
        (-4 * (1 - a ^ 2 - b ^ 2) * a) a := by
      have h1 := (((hasDerivAt_pow 2 a).const_sub 1).sub_const (b ^ 2)).pow 2
      refine h1.congr_deriv ?_
      simp; ring
    have := hre.add (hb.const_mul (Real.sqrt k))
    refine this.congr_deriv ?_
    simp [Z]
  have h2 : HasDerivAt (fun t : ℝ => ((t, b) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  have hcomp := ((contDiff_uk k).differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt a h2
  exact hcomp.unique hslice

lemma deriv_snd (k : ℕ) (p : ℝ × ℝ) :
    fderiv ℝ (uk k) p ((0 : ℝ), (1 : ℝ)) =
      ((k : ℂ) * Z p ^ (k - 1) * Complex.I).re +
        Real.sqrt k * (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.2) := by
  obtain ⟨a, b⟩ := p
  have hslice : HasDerivAt (fun t : ℝ => uk k (a, t))
      (((k : ℂ) * Z (a, b) ^ (k - 1) * Complex.I).re +
        Real.sqrt k * (-4 * (1 - a ^ 2 - b ^ 2) * b)) b := by
    have hz : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) Complex.I b := by
      have := (((hasDerivAt_id b).ofReal_comp).mul_const Complex.I).const_add (a : ℂ)
      simpa using this
    have hp := hz.pow k
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt b hp
    have hb : HasDerivAt (fun t : ℝ => (1 - a ^ 2 - t ^ 2) ^ 2)
        (-4 * (1 - a ^ 2 - b ^ 2) * b) b := by
      have h1 := (((hasDerivAt_pow 2 b).const_sub (1 - a ^ 2))).pow 2
      refine h1.congr_deriv ?_
      simp; ring
    have := hre.add (hb.const_mul (Real.sqrt k))
    refine this.congr_deriv ?_
    simp [Z]
  have h2 : HasDerivAt (fun t : ℝ => ((a, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have hcomp := ((contDiff_uk k).differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt b h2
  exact hcomp.unique hslice

/-! ### The H^1 integrand -/

lemma integrand_le (k : ℕ) (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ unitDisk) :
    uk k p ^ 2 + fderiv ℝ (uk k) p ((1 : ℝ), (0 : ℝ)) ^ 2 +
        fderiv ℝ (uk k) p ((0 : ℝ), (1 : ℝ)) ^ 2 ≤
      (2 + 34 * k) + 2 * (k : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (k - 1) := by
  simp only [unitDisk, mem_setOf_eq] at hp
  rw [deriv_fst, deriv_snd]
  set s := p.1 ^ 2 + p.2 ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set w : ℂ := (k : ℂ) * Z p ^ (k - 1) with hw
  have hwn : w.re ^ 2 + (w * Complex.I).re ^ 2 = (k : ℝ) ^ 2 * s ^ (k - 1) := by
    have : (w * Complex.I).re = -w.im := by simp
    rw [this, neg_sq]
    have h := Complex.normSq_apply w
    have h2 : Complex.normSq w = (k : ℝ) ^ 2 * s ^ (k - 1) := by
      rw [hw, Complex.normSq_mul, map_pow, normSq_Z, Complex.normSq_natCast]; ring
    nlinarith [h, h2]
  have hH : Hk k p ^ 2 ≤ 1 := (Hk_sq_le k p).trans (pow_le_one₀ hs0 hp.le)
  have hB : Bb p ^ 2 ≤ 1 := by
    unfold Bb; rw [← pow_mul]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hB1 : (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.1) ^ 2 + (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.2) ^ 2
      ≤ 16 := by
    have e : (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.1) ^ 2 + (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.2) ^ 2 =
        16 * (1 - s) ^ 2 * s := by rw [hs]; ring
    rw [e]
    have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsk : Real.sqrt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have e1 := hsq2 (Hk k p) (Real.sqrt k * Bb p)
  have e2 := hsq2 w.re (Real.sqrt k * (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.1))
  have e3 := hsq2 (w * Complex.I).re (Real.sqrt k * (-4 * (1 - p.1 ^ 2 - p.2 ^ 2) * p.2))
  simp only [mul_pow, hsk] at e1 e2 e3
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold uk
  nlinarith [mul_le_mul_of_nonneg_left hB hk0, mul_le_mul_of_nonneg_left hB1 hk0]

/-! ### Integrals over the disk in polar coordinates -/

lemma measurableSet_unitDisk : MeasurableSet unitDisk :=
  measurableSet_lt (by fun_prop) measurable_const

lemma integral_disk_pow (m : ℕ) :
    ∫ p in unitDisk, (p.1 ^ 2 + p.2 ^ 2) ^ m = Real.pi / (m + 1) := by
  rw [← integral_indicator measurableSet_unitDisk, ← integral_comp_polarCoord_symm]
  have hcongr : EqOn (fun q : ℝ × ℝ => q.1 • unitDisk.indicator
      (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ m) (polarCoord.symm q))
      (fun q => (if q.1 < 1 then q.1 ^ (2 * m + 1) else 0) * (1 : ℝ)) polarCoord.target := by
    intro q hq
    have hq1 : 0 < q.1 := hq.1
    have hs : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq q.2; nlinarith
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    by_cases h : q.1 < 1
    · rw [if_pos h, indicator_of_mem]
      · rw [hs, ← pow_mul, pow_succ]; ring
      · show (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 < 1
        rw [hs]; nlinarith
    · rw [if_neg h, indicator_of_notMem]
      · simp
      · show ¬ ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 < 1)
        rw [hs]; nlinarith
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => if r < 1 then r ^ (2 * m + 1) else 0) (fun _ : ℝ => (1 : ℝ))]
  have h1 : ∫ r in Ioi (0 : ℝ), (if r < 1 then r ^ (2 * m + 1) else 0) = 1 / (2 * m + 2) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)]
    · rw [setIntegral_congr_fun measurableSet_Ioo (g := fun r : ℝ => r ^ (2 * m + 1))
        (fun r hr => by simp [hr.2]), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      push_cast; field_simp; ring
    · intro r hr
      have : ¬ r < 1 := fun h => hr.2 ⟨hr.1, h⟩
      simp [this]
  rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  field_simp; ring

lemma h1Sq_le (k : ℕ) (hk : 1 ≤ k) : h1Sq (uk k) ≤ 38 * Real.pi * k := by
  have hcont : Continuous fun p => uk k p ^ 2 + fderiv ℝ (uk k) p ((1 : ℝ), (0 : ℝ)) ^ 2 +
      fderiv ℝ (uk k) p ((0 : ℝ), (1 : ℝ)) ^ 2 := by
    have hd := (contDiff_uk k).continuous_fderiv (by simp)
    exact (((contDiff_uk k).continuous.pow 2).add ((hd.clm_apply continuous_const).pow 2)).add
      ((hd.clm_apply continuous_const).pow 2)
  have hsub : unitDisk ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    intro p hp
    simp only [unitDisk, mem_setOf_eq] at hp
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2]))
      (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1]))
  have hint1 : IntegrableOn (fun p => uk k p ^ 2 + fderiv ℝ (uk k) p ((1 : ℝ), (0 : ℝ)) ^ 2 +
      fderiv ℝ (uk k) p ((0 : ℝ), (1 : ℝ)) ^ 2) unitDisk :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hsub
  have hint2 : IntegrableOn (fun p : ℝ × ℝ =>
      (2 + 34 * (k : ℝ)) + 2 * (k : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (k - 1)) unitDisk :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ =>
      (2 + 34 * (k : ℝ)) + 2 * (k : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (k - 1)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set hsub
  have hmono := setIntegral_mono_on hint1 hint2 measurableSet_unitDisk
    (fun p hp => integrand_le k hk hp)
  have hfin : volume unitDisk ≠ ⊤ :=
    ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have h0 := integral_disk_pow 0
  simp only [pow_zero, Nat.cast_zero, zero_add, div_one] at h0
  have hvol : volume.real unitDisk = Real.pi := by
    rw [← h0, setIntegral_const, smul_eq_mul, mul_one]
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub hk]; ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrhs : ∫ p in unitDisk, ((2 + 34 * (k : ℝ)) + 2 * (k : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (k - 1)) =
      (2 + 34 * (k : ℝ)) * Real.pi + 2 * Real.pi * k := by
    have hc : IntegrableOn (fun _ : ℝ × ℝ => (2 + 34 * (k : ℝ))) unitDisk :=
      integrableOn_const (C := (2 + 34 * (k : ℝ))) hfin (by simp)
    rw [integral_add hc, setIntegral_const, integral_const_mul,
      integral_disk_pow, hvol, smul_eq_mul, hk1]
    · field_simp
    · exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        2 * (k : ℝ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ (k - 1)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set hsub
  unfold h1Sq
  rw [hrhs] at hmono
  refine hmono.trans ?_
  nlinarith [Real.pi_pos]

/-! ### The H^{1/2} lower bound -/

noncomputable def Gk (k : ℕ) (θ α : ℝ) : ℝ :=
  (Real.cos (k * θ) - Real.cos (k * α)) ^ 2 / (4 * Real.sin ((θ - α) / 2) ^ 2)

lemma abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    have h1 := Real.abs_cos_le_one x
    have h2 := Real.abs_cos_le_one (n * x)
    calc |Real.sin (n * x) * Real.cos x + Real.cos (n * x) * Real.sin x|
        ≤ |Real.sin (n * x)| * |Real.cos x| + |Real.cos (n * x)| * |Real.sin x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |Real.sin (n * x)| * 1 + 1 * |Real.sin x| := by
          gcongr
      _ ≤ (n + 1) * |Real.sin x| := by linarith

lemma Gk_nonneg (k : ℕ) (θ α : ℝ) : 0 ≤ Gk k θ α := by
  unfold Gk; positivity

lemma Gk_le (k : ℕ) (θ α : ℝ) : Gk k θ α ≤ (k : ℝ) ^ 2 := by
  unfold Gk
  set t := (θ - α) / 2 with ht
  have hcs : Real.cos (k * θ) - Real.cos (k * α) =
      -2 * Real.sin ((k * θ + k * α) / 2) * Real.sin (k * t) := by
    rw [Real.cos_sub_cos, ht]; ring_nf
  have hA := Real.abs_sin_le_one ((k * θ + k * α) / 2)
  have hB := abs_sin_nat_mul_le k t
  have hA2 : Real.sin ((k * θ + k * α) / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin ((k * θ + k * α) / 2))]
  have hB2 : Real.sin (k * t) ^ 2 ≤ (k : ℝ) ^ 2 * Real.sin t ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.sin t)]
    have := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [mul_pow] at this; exact this
  have hnum : (Real.cos (k * θ) - Real.cos (k * α)) ^ 2 ≤ 4 * ((k : ℝ) ^ 2 * Real.sin t ^ 2) := by
    rw [hcs, mul_pow, mul_pow]
    have h0 : 0 ≤ Real.sin (k * t) ^ 2 := sq_nonneg _
    nlinarith
  by_cases hs : Real.sin t = 0
  · rw [hs]; simp
  · have hpos : 0 < 4 * Real.sin t ^ 2 := by positivity
    rw [div_le_iff₀ hpos]; nlinarith

lemma measurable_Gk (k : ℕ) : Measurable (fun q : ℝ × ℝ => Gk k q.1 q.2) := by
  unfold Gk
  exact (by fun_prop : Continuous fun q : ℝ × ℝ =>
      (Real.cos (k * q.1) - Real.cos (k * q.2)) ^ 2).measurable.div
    (by fun_prop : Continuous fun q : ℝ × ℝ => 4 * Real.sin ((q.1 - q.2) / 2) ^ 2).measurable

lemma cos_ge_half {t : ℝ} (ht : |t| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos t := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos]) ht

lemma Gk_window (k : ℕ) (hk : 1 ≤ k) (j : ℕ) {θ α : ℝ}
    (hθ1 : (6 * j + 2) * Real.pi ≤ 3 * k * θ) (hθ2 : 3 * k * θ ≤ (6 * j + 4) * Real.pi)
    (hα1 : 6 * j * Real.pi ≤ 3 * k * α) (hα2 : 3 * k * α ≤ (6 * j + 1) * Real.pi) :
    9 * (k : ℝ) ^ 2 / (16 * Real.pi ^ 2) ≤ Gk k θ α := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  -- cos (k θ) ≤ -1/2
  have hc1 : Real.cos (k * θ) ≤ -(1 / 2) := by
    set t := k * θ - (2 * j + 1) * Real.pi with ht
    have he : k * θ = (t + Real.pi) + j * (2 * Real.pi) := by rw [ht]; ring
    rw [he, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    have : |t| ≤ Real.pi / 3 := by rw [abs_le]; constructor <;> nlinarith
    linarith [cos_ge_half this]
  -- cos (k α) ≥ 1/2
  have hc2 : 1 / 2 ≤ Real.cos (k * α) := by
    set s := k * α - 2 * j * Real.pi with hs
    have he : k * α = s + j * (2 * Real.pi) := by rw [hs]; ring
    rw [he, Real.cos_add_nat_mul_two_pi]
    exact cos_ge_half (by rw [abs_le]; constructor <;> nlinarith)
  have hnum : 1 ≤ (Real.cos (k * θ) - Real.cos (k * α)) ^ 2 := by nlinarith
  -- the half difference d
  set d := (θ - α) / 2 with hd
  have hkd1 : Real.pi / 6 ≤ k * d := by rw [hd]; nlinarith
  have hkd2 : k * d ≤ 2 * Real.pi / 3 := by rw [hd]; nlinarith
  have hd0 : 0 < d := by
    by_contra h
    have : (k : ℝ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkpos.le (not_lt.1 h)
    linarith
  have hdpi : d < Real.pi := by nlinarith
  have hsin0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 hdpi
  have hsinle : Real.sin d ≤ d := Real.sin_le hd0.le
  have hks : k * Real.sin d ≤ 2 * Real.pi / 3 := by nlinarith
  have hks0 : 0 ≤ k * Real.sin d := by positivity
  have hD : 0 < 4 * Real.sin d ^ 2 := by positivity
  unfold Gk
  rw [div_le_div_iff₀ (by positivity) hD]
  have : 36 * ((k : ℝ) * Real.sin d) ^ 2 ≤ 16 * Real.pi ^ 2 := by nlinarith
  nlinarith

lemma vol_real_Icc {a b : ℝ} (h : a ≤ b) : volume.real (Icc a b) = b - a := by
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

lemma mem_window {k : ℕ} (hk : 1 ≤ k) {A B x : ℝ} (hx : x ∈ Icc (A / (3 * k)) (B / (3 * k))) :
    A ≤ 3 * k * x ∧ 3 * k * x ≤ B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < 3 * k := by linarith
  obtain ⟨h1, h2⟩ := hx
  rw [div_le_iff₀ hkpos] at h1
  rw [le_div_iff₀ hkpos] at h2
  constructor <;> linarith

lemma hHalf_lower (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) / 8 ≤ hHalfSq (fun θ => Real.cos (k * θ)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  set I := Icc (0 : ℝ) (2 * Real.pi) with hI
  have hfinI : volume I ≠ ⊤ := by rw [hI, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hfinI
  have hL2 : 0 ≤ ∫ θ in I, Real.cos (k * θ) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
  have hGint : Integrable (fun q : ℝ × ℝ => Gk k q.1 q.2)
      ((volume.restrict I).prod (volume.restrict I)) :=
    Integrable.of_bound (measurable_Gk k).aestronglyMeasurable ((k : ℝ) ^ 2)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Gk_nonneg _ _ _)]; exact Gk_le _ _ _)
  have hFint : IntegrableOn (fun θ => ∫ α in I, Gk k θ α) I := hGint.integral_prod_left
  have hinner : ∀ θ, IntegrableOn (fun α => Gk k θ α) I := fun θ =>
    Integrable.of_bound
      ((measurable_Gk k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((k : ℝ) ^ 2) (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Gk_nonneg _ _ _)]; exact Gk_le _ _ _)
  have hFnn : ∀ θ, 0 ≤ ∫ α in I, Gk k θ α := fun θ =>
    setIntegral_nonneg measurableSet_Icc (fun _ _ => Gk_nonneg _ _ _)
  set W : ℕ → Set ℝ := fun j => Icc ((6 * j + 2) * Real.pi / (3 * k)) ((6 * j + 4) * Real.pi / (3 * k))
    with hW
  set V : ℕ → Set ℝ := fun j => Icc (6 * j * Real.pi / (3 * k)) ((6 * j + 1) * Real.pi / (3 * k))
    with hV
  have hWI : ∀ j ∈ Finset.range k, W j ⊆ I := by
    intro j hj x hx
    have hjk : (j : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    obtain ⟨h1, h2⟩ := mem_window hk hx
    constructor <;> nlinarith
  have hVI : ∀ j ∈ Finset.range k, V j ⊆ I := by
    intro j hj x hx
    have hjk : (j : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    obtain ⟨h1, h2⟩ := mem_window hk hx
    constructor <;> nlinarith
  have hvolW : ∀ j, volume.real (W j) = 2 * Real.pi / (3 * k) := by
    intro j; rw [hW, vol_real_Icc (by gcongr; linarith)]; field_simp; ring
  have hvolV : ∀ j, volume.real (V j) = Real.pi / (3 * k) := by
    intro j; rw [hV, vol_real_Icc (by gcongr; linarith)]; field_simp; ring
  set c0 : ℝ := 9 * (k : ℝ) ^ 2 / (16 * Real.pi ^ 2) with hc0
  -- lower bound of the inner integral on each window
  have hF_low : ∀ j ∈ Finset.range k, ∀ θ ∈ W j,
      c0 * (Real.pi / (3 * k)) ≤ ∫ α in I, Gk k θ α := by
    intro j hj θ hθ
    have hθw := mem_window hk hθ
    calc c0 * (Real.pi / (3 * k)) = c0 * volume.real (V j) := by rw [hvolV]
      _ ≤ ∫ α in V j, Gk k θ α := by
          refine setIntegral_ge_of_const_le_real measurableSet_Icc
            (by rw [hV, Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (fun α hα => ?_)
            ((hinner θ).mono_set (hVI j hj))
          have hαw := mem_window hk hα
          exact Gk_window k hk j (by linarith [hθw.1]) (by linarith [hθw.2])
            (by linarith [hαw.1]) (by linarith [hαw.2])
      _ ≤ ∫ α in I, Gk k θ α :=
          setIntegral_mono_set (hinner θ)
            (Eventually.of_forall fun _ => Gk_nonneg _ _ _) (hVI j hj).eventuallyLE
  have hdisj : Set.Pairwise (↑(Finset.range k)) (Function.onFun Disjoint W) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    obtain ⟨a1, a2⟩ := mem_window hk hx
    obtain ⟨b1, b2⟩ := mem_window hk hx'
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith
  have hsum : ∫ θ in ⋃ j ∈ Finset.range k, W j, (∫ α in I, Gk k θ α) =
      ∑ j ∈ Finset.range k, ∫ θ in W j, (∫ α in I, Gk k θ α) :=
    integral_biUnion_finset (Finset.range k) (fun j _ => measurableSet_Icc) hdisj
      (fun j hj => hFint.mono_set (hWI j hj))
  have hpiece : ∀ j ∈ Finset.range k,
      c0 * (Real.pi / (3 * k)) * (2 * Real.pi / (3 * k)) ≤ ∫ θ in W j, (∫ α in I, Gk k θ α) := by
    intro j hj
    rw [← hvolW j]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc
      (by rw [hW, Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (hF_low j hj)
      (hFint.mono_set (hWI j hj))
  have hmain : (k : ℝ) / 8 ≤ ∫ θ in I, ∫ α in I, Gk k θ α := by
    calc (k : ℝ) / 8 = ∑ j ∈ Finset.range k, c0 * (Real.pi / (3 * k)) * (2 * Real.pi / (3 * k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc0]; field_simp; ring
      _ ≤ ∑ j ∈ Finset.range k, ∫ θ in W j, (∫ α in I, Gk k θ α) := Finset.sum_le_sum hpiece
      _ = ∫ θ in ⋃ j ∈ Finset.range k, W j, (∫ α in I, Gk k θ α) := hsum.symm
      _ ≤ ∫ θ in I, ∫ α in I, Gk k θ α :=
          setIntegral_mono_set hFint (Eventually.of_forall fun θ => hFnn θ)
            (iUnion₂_subset fun j hj => hWI j hj).eventuallyLE
  unfold hHalfSq
  change (k : ℝ) / 8 ≤ (∫ θ in I, Real.cos (k * θ) ^ 2) + ∫ θ in I, ∫ α in I, Gk k θ α
  linarith

/-! ### The boundary L^r norm and the interior L^2 norm -/

lemma lr_le (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ lrCircle r (fun θ => Real.cos (k * θ)) ∧
      lrCircle r (fun θ => Real.cos (k * θ)) ≤ 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hr0 : 0 < r := by linarith
  have hcont : Continuous fun θ : ℝ => |Real.cos (k * θ)| ^ r :=
    (by fun_prop : Continuous fun θ : ℝ => |Real.cos (k * θ)|).rpow_const
      (fun _ => Or.inr hr0.le)
  have hint : IntegrableOn (fun θ : ℝ => |Real.cos (k * θ)| ^ r) (Icc 0 (2 * Real.pi)) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ ∫ θ in Icc 0 (2 * Real.pi), |Real.cos (k * θ)| ^ r :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hle : ∫ θ in Icc 0 (2 * Real.pi), |Real.cos (k * θ)| ^ r ≤ 2 * Real.pi := by
    have h1 : ∫ θ in Icc 0 (2 * Real.pi), |Real.cos (k * θ)| ^ r ≤
        ∫ θ in Icc 0 (2 * Real.pi), (1 : ℝ) :=
      setIntegral_mono_on hint (integrableOn_const (by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by simp)) measurableSet_Icc
        (fun θ _ => Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) hr0.le)
    rw [setIntegral_const, vol_real_Icc (by linarith), smul_eq_mul, mul_one] at h1
    linarith
  refine ⟨Real.rpow_nonneg hnn _, ?_⟩
  unfold lrCircle
  calc (∫ θ in Icc 0 (2 * Real.pi), |Real.cos (k * θ)| ^ r) ^ (1 / r)
      ≤ (2 * Real.pi) ^ (1 / r) := Real.rpow_le_rpow hnn hle (by positivity)
    _ ≤ (2 * Real.pi) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
          ((div_le_one hr0).2 hr)
    _ = 2 * Real.pi := Real.rpow_one _

lemma l2_lower (k : ℕ) (hk : 4 ≤ k) :
    1 / 2 * (Real.sqrt k / 2 - 1) ≤ (∫ p in unitDisk, uk k p ^ 2) ^ (1 / 2 : ℝ) := by
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 2 ≤ Real.sqrt k := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt hk4
  set Q : Set (ℝ × ℝ) := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4) with hQ
  have hQsub : Q ⊆ unitDisk := by
    intro p hp
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hp
    show p.1 ^ 2 + p.2 ^ 2 < 1
    nlinarith
  have hQvol : volume.real Q = 1 / 4 := by
    rw [hQ, Measure.volume_eq_prod, Measure.real, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hbound : ∀ p ∈ Q, (Real.sqrt k / 2 - 1) ^ 2 ≤ uk k p ^ 2 := by
    intro p hp
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hp
    have hs : p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 8 := by nlinarith
    have hB : 1 / 2 ≤ Bb p := by unfold Bb; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hH : -1 ≤ Hk k p := by
      have h := (Hk_sq_le k p).trans (pow_le_one₀ (by positivity) (by linarith))
      nlinarith [sq_nonneg (Hk k p + 1)]
    have hu : Real.sqrt k / 2 - 1 ≤ uk k p := by
      unfold uk; nlinarith [Real.sqrt_nonneg k]
    exact pow_le_pow_left₀ (by linarith) hu 2
  have hsub : unitDisk ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    intro p hp
    simp only [unitDisk, mem_setOf_eq] at hp
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2]))
      (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1]))
  have hint : IntegrableOn (fun p => uk k p ^ 2) unitDisk :=
    (((contDiff_uk k).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set hsub
  have hQmeas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have h1 : (Real.sqrt k / 2 - 1) ^ 2 * (1 / 4) ≤ ∫ p in unitDisk, uk k p ^ 2 := by
    calc (Real.sqrt k / 2 - 1) ^ 2 * (1 / 4) = (Real.sqrt k / 2 - 1) ^ 2 * volume.real Q := by
          rw [hQvol]
      _ ≤ ∫ p in Q, uk k p ^ 2 :=
          setIntegral_ge_of_const_le_real hQmeas
            ((measure_mono hQsub).trans_lt ((measure_mono hsub).trans_lt
              measure_closedBall_lt_top)).ne hbound (hint.mono_set hQsub)
      _ ≤ ∫ p in unitDisk, uk k p ^ 2 :=
          setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
            hQsub.eventuallyLE
  rw [← Real.sqrt_eq_rpow]
  calc 1 / 2 * (Real.sqrt k / 2 - 1) = Real.sqrt ((Real.sqrt k / 2 - 1) ^ 2 * (1 / 4)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
          show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        ring
    _ ≤ Real.sqrt (∫ p in unitDisk, uk k p ^ 2) := Real.sqrt_le_sqrt h1

theorem main_proof : type_of% @OMA.S_mo_401892.main := by
  refine ⟨2000, by norm_num, fun r hr K => ?_⟩
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hKK' : K ≤ K' := le_max_left _ _
  set k : ℕ := ⌈(8 * Real.pi * K' + 4) ^ 2⌉₊ + 4 with hk
  have hk4 : 4 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have htr : (fun θ => uk k (circlePoint θ)) = fun θ => Real.cos (k * θ) := funext (trace k)
  refine ⟨uk k, contDiff_uk k, ?_, ?_⟩
  · rw [htr]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    calc h1Sq (uk k) ≤ 38 * Real.pi * k := h1Sq_le k hk1
      _ ≤ 2000 * ((k : ℝ) / 8) := by nlinarith [Real.pi_le_four]
      _ ≤ 2000 * hHalfSq (fun θ => Real.cos (k * θ)) := by
          gcongr; exact hHalf_lower k hk1
  · rw [htr]
    obtain ⟨hlr0, hlr⟩ := lr_le k hr
    have hl2 := l2_lower k hk4
    have hkreal : (8 * Real.pi * K' + 4) ^ 2 ≤ (k : ℝ) := by
      have h1 := Nat.le_ceil ((8 * Real.pi * K' + 4) ^ 2)
      have h2 : (⌈(8 * Real.pi * K' + 4) ^ 2⌉₊ : ℝ) ≤ k := by rw [hk]; push_cast; linarith
      linarith
    have hsqrt : 8 * Real.pi * K' + 4 ≤ Real.sqrt k :=
      Real.le_sqrt_of_sq_le hkreal
    have hKlr : K * lrCircle r (fun θ => Real.cos (k * θ)) ≤ K' * (2 * Real.pi) :=
      (mul_le_mul_of_nonneg_right hKK' hlr0).trans (mul_le_mul_of_nonneg_left hlr hK'0)
    nlinarith [Real.pi_pos]

end Mo401892

theorem OMA.solution : type_of% @OMA.S_mo_401892.main := Mo401892.main_proof
