import OMAStatements.S_mo_79168

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_79168

private theorem derivativeSq {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℝ) :
    deriv (fun y => u y ^ 2) x = 2 * u x * deriv u x := by
  have hd := ((hu.differentiable one_ne_zero x).hasDerivAt.fun_pow 2).deriv
  simpa using hd

private theorem supportSq {u : ℝ → ℝ} (hc : HasCompactSupport u) :
    HasCompactSupport (fun x => u x ^ 2) := by
  rw [show (fun x => u x ^ 2) = u * u by funext x; simp [pow_two]]
  exact hc.mul_right

private theorem energy_integrable {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    Integrable (fun x => deriv u x ^ 2 + u x ^ 2) := by
  exact ((hu.continuous_deriv le_rfl).pow 2 |>.integrable_of_hasCompactSupport
    (supportSq hc.deriv)).add
    ((hu.continuous.pow 2).integrable_of_hasCompactSupport (supportSq hc))

private theorem continuousCauchy {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (x : ℝ) : u x ^ 2 ≤ energy u := by
  have h₁ := supportSq hc
  have h₂ := (h₁.integral_Iic_deriv_eq (hu.pow 2) x)
  have hi : Integrable (deriv (fun y => u y ^ 2)) :=
    ((hu.pow 2).continuous_deriv le_rfl).integrable_of_hasCompactSupport h₁.deriv
  have h : (∫ y in Iic x, deriv (fun z => u z ^ 2) y) ≤
      ∫ y in Iic x, (deriv u y ^ 2 + u y ^ 2) :=
    integral_mono hi.integrableOn (energy_integrable hu hc).integrableOn fun y => by
      rw [derivativeSq hu]
      nlinarith [sq_nonneg (u y - deriv u y)]
  rw [h₂] at h
  exact h.trans (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun y => by positivity) (energy_integrable hu hc))

private theorem step_measurable (a b : ℝ) : Measurable (step a b) :=
  measurable_const.ite measurableSet_Iic measurable_const

private theorem pointwise_bound {g u : ℝ → ℝ} {M : ℝ} (hg : ∀ x, |g x| ≤ M)
    (hM : 0 ≤ M) (x : ℝ) :
    (deriv u x + g x * u x) ^ 2 ≤ (2 * (1 + M ^ 2)) * (deriv u x ^ 2 + u x ^ 2) := by
  have hg₂ : g x ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2
  have hm := mul_le_mul_of_nonneg_right hg₂ (sq_nonneg (u x))
  have hn := mul_nonneg (sq_nonneg M) (sq_nonneg (deriv u x))
  nlinarith [sq_nonneg (deriv u x - g x * u x)]

private theorem residual_integrable {g u : ℝ → ℝ} {M : ℝ} (hm : Measurable g)
    (hg : ∀ x, |g x| ≤ M) (hM : 0 ≤ M) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun x => (deriv u x + g x * u x) ^ 2) := by
  apply ((energy_integrable hu hc).const_mul (2 * (1 + M ^ 2))).mono'
  · have hd := (hu.continuous_deriv le_rfl).measurable
    have hv := hu.continuous.measurable
    fun_prop
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pointwise_bound hg hM x

private theorem exists_test_function :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ 0 < energy u := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hd : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hc : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  refine ⟨b, hd, hc, ?_⟩
  have hz : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hp : 0 < ∫ x, b x ^ 2 :=
    (hd.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (supportSq hc) (fun _ => sq_nonneg _) (x := 0) (by simp [hz])
  exact hp.trans_le (integral_mono
    ((hd.continuous.pow 2).integrable_of_hasCompactSupport (supportSq hc))
    (energy_integrable hd hc) (fun x => le_add_of_nonneg_left (sq_nonneg (deriv (b : ℝ → ℝ) x))))

private theorem ratios_nonempty (g : ℝ → ℝ) : (ratios g).Nonempty := by
  obtain ⟨u, hu, hc, he⟩ := exists_test_function
  exact ⟨residual g u / energy u, ⟨u, hu, hc, he, rfl⟩⟩

private theorem ratios_bddBelow (g : ℝ → ℝ) : BddBelow (ratios g) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, _, he, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) he.le

private theorem step_coercive (a b : ℝ) (ha : 0 < a) (hb : b < 0)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    min 1 (min (a ^ 2) (b ^ 2)) * energy u ≤ residual (step a b) u := by
  let m := min 1 (min (a ^ 2) (b ^ 2))
  let q := fun x => u x ^ 2
  have hq : ContDiff ℝ 1 q := hu.pow 2
  have hqc : HasCompactSupport q := supportSq hc
  have hqi : Integrable (deriv q) :=
    (hq.continuous_deriv le_rfl).integrable_of_hasCompactSupport hqc.deriv
  have hm : ∀ x, |step a b x| ≤ max |a| |b| := fun x => by
    unfold step
    split <;> simp
  have hM : 0 ≤ max |a| |b| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hqi' : Integrable (fun x => step a b x * deriv q x) :=
    hqi.bdd_mul (c := max |a| |b|) (step_measurable a b).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hm x)
  have hcross : 0 ≤ ∫ x, step a b x * deriv q x := by
    have hl : (∫ x in Iic 0, step a b x * deriv q x) = a * q 0 := by
      calc
        _ = ∫ x in Iic 0, a * deriv q x := setIntegral_congr_fun measurableSet_Iic fun x hx => by
          simp only [step, if_pos (show x ≤ 0 from hx)]
        _ = _ := by rw [integral_const_mul, hqc.integral_Iic_deriv_eq hq]
    have hr : (∫ x in Ioi 0, step a b x * deriv q x) = b * (-q 0) := by
      calc
        _ = ∫ x in Ioi 0, b * deriv q x := setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          simp only [step, if_neg (not_le.mpr (show 0 < x from hx))]
        _ = _ := by rw [integral_const_mul, hqc.integral_Ioi_deriv_eq hq]
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hqi'.integrableOn hqi'.integrableOn,
      hl, hr]
    have h0 : 0 ≤ q 0 := sq_nonneg _
    nlinarith
  have hineq := integral_mono ((energy_integrable hu hc).const_mul m |>.add hqi')
    (residual_integrable (step_measurable a b) hm hM hu hc) fun x => by
      change m * (deriv u x ^ 2 + u x ^ 2) + step a b x * deriv (fun y => u y ^ 2) x ≤ _
      rw [derivativeSq hu]
      have h₁ : m ≤ 1 := min_le_left _ _
      have h₂ : m ≤ (step a b x) ^ 2 := by
        unfold m step
        split
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (deriv u x)),
        mul_le_mul_of_nonneg_right h₂ (sq_nonneg (u x))]
  change (∫ x, m * (deriv u x ^ 2 + u x ^ 2) + step a b x * deriv q x) ≤ _ at hineq
  rw [integral_add ((energy_integrable hu hc).const_mul m) hqi', integral_const_mul] at hineq
  exact (le_add_of_nonneg_right hcross).trans hineq

private theorem step_positive (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    0 < coercivitySq (step a b) := by
  have hm : 0 < min 1 (min (a ^ 2) (b ^ 2)) :=
    lt_min zero_lt_one (lt_min (sq_pos_of_pos ha) (sq_pos_of_neg hb))
  apply hm.trans_le
  refine le_csInf (ratios_nonempty _) ?_
  rintro r ⟨u, hu, hc, he, rfl⟩
  exact (le_div_iff₀ he).2 (step_coercive a b ha hb hu hc)

private theorem integrate_quadratic {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (p c : ℝ) :
    (∫ x, (p * deriv u x + c * u x) ^ 2) =
      p ^ 2 * (∫ x, deriv u x ^ 2) + c ^ 2 * (∫ x, u x ^ 2) := by
  let q := fun x => u x ^ 2
  have hq : ContDiff ℝ 1 q := hu.pow 2
  have hqc : HasCompactSupport q := supportSq hc
  have hdi : Integrable (deriv q) :=
    (hq.continuous_deriv le_rfl).integrable_of_hasCompactSupport hqc.deriv
  have hz : (∫ x, deriv q x) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hdi.integrableOn hdi.integrableOn,
      hqc.integral_Iic_deriv_eq hq, hqc.integral_Ioi_deriv_eq hq, add_neg_cancel]
  have h1 : Integrable (fun x => deriv u x ^ 2) :=
    ((hu.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport (supportSq hc.deriv)
  have h2 : Integrable (fun x => u x ^ 2) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport hqc
  have h12 : Integrable (fun x => p ^ 2 * deriv u x ^ 2 + c ^ 2 * u x ^ 2) :=
    (h1.const_mul (p ^ 2)).add (h2.const_mul (c ^ 2))
  calc
    _ = ∫ x, (p ^ 2 * deriv u x ^ 2 + c ^ 2 * u x ^ 2) + (p * c) * deriv q x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change _ = _ + (p * c) * deriv (fun y => u y ^ 2) x
        rw [derivativeSq hu]
        ring
    _ = _ := by
      rw [integral_add h12 (hdi.const_mul (p * c)),
        integral_add (h1.const_mul (p ^ 2)) (h2.const_mul (c ^ 2))]
      simp only [integral_const_mul, hz, mul_zero, add_zero]

/-- Dilations of a bump supported in the positive half-line test the right tail
for positive dilation and the left tail for negative dilation. -/
private theorem step_dilation_bounds (a b : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ s : ℝ, s ≠ 0 →
        coercivitySq (step a b) * (s ^ 2 * A + B) ≤
          s ^ 2 * A + (if 0 < s then b else a) ^ 2 * B := by
  let v : ContDiffBump (3 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hv : ContDiff ℝ 1 (v : ℝ → ℝ) := v.contDiff
  have hc : HasCompactSupport (v : ℝ → ℝ) := v.hasCompactSupport
  have v3 : v 3 = 1 := v.one_of_mem_closedBall (by simp [v])
  have v0 : v 0 = 0 := v.zero_of_le_dist (by norm_num [v, Real.dist_eq])
  let A := ∫ x, deriv (v : ℝ → ℝ) x ^ 2
  let B := ∫ x, v x ^ 2
  have hA : 0 < A := by
    obtain ⟨y, _, hd⟩ := exists_deriv_eq_slope (f := (v : ℝ → ℝ))
      (show (0 : ℝ) < 3 by norm_num) hv.continuous.continuousOn
      (hv.differentiable one_ne_zero).differentiableOn
    apply ((hv.continuous_deriv le_rfl).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (supportSq hc.deriv) (fun _ => sq_nonneg _) (x := y)
    change deriv (v : ℝ → ℝ) y ^ 2 ≠ 0
    rw [hd, v3, v0]
    norm_num
  have hB : 0 < B :=
    (hv.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (supportSq hc) (fun _ => sq_nonneg _) (x := 3) (by simp [v3])
  refine ⟨A, B, hA, hB, fun s hs => ?_⟩
  let u := fun x : ℝ => v (s * x)
  let c := if 0 < s then b else a
  have hu : ContDiff ℝ 1 u := hv.comp (by fun_prop)
  have huc : HasCompactSupport u :=
    hc.comp_homeomorph (Homeomorph.smul (Units.mk0 s hs))
  have hd (x : ℝ) : deriv u x = s * deriv (v : ℝ → ℝ) (s * x) := by
    have hinner : HasDerivAt (fun y : ℝ => s * y) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    simpa only [Function.comp_def, mul_comm, u] using
      (((hv.differentiable one_ne_zero (s * x)).hasDerivAt).comp x hinner).deriv
  have hstep (x : ℝ) : step a b x * u x = c * u x := by
    by_cases hx : u x = 0
    · simp [hx]
    have hy : 0 < s * x := by
      by_contra! h
      apply hx
      apply v.zero_of_le_dist
      change 2 ≤ dist (s * x) (3 : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    rcases mul_pos_iff.mp hy with ⟨hs', hx'⟩ | ⟨hs', hx'⟩
    · simp [step, c, hs', not_le.mpr hx']
    · simp [step, c, hx'.le, not_lt.mpr hs'.le]
  have hE : energy u = |s⁻¹| * (s ^ 2 * A + B) := by
    have h1 : Integrable (fun x => deriv (v : ℝ → ℝ) x ^ 2) :=
      ((hv.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport (supportSq hc.deriv)
    have h2 : Integrable (fun x => v x ^ 2) :=
      (hv.continuous.pow 2).integrable_of_hasCompactSupport (supportSq hc)
    unfold energy
    simp_rw [hd, u, mul_pow]
    rw [Measure.integral_comp_mul_left (fun y => s ^ 2 * deriv (v : ℝ → ℝ) y ^ 2 + v y ^ 2)]
    rw [integral_add (h1.const_mul _) h2, integral_const_mul, smul_eq_mul]
  have hR : residual (step a b) u = |s⁻¹| * (s ^ 2 * A + c ^ 2 * B) := by
    unfold residual
    simp_rw [hd, hstep, u]
    rw [Measure.integral_comp_mul_left (fun y => (s * deriv (v : ℝ → ℝ) y + c * v y) ^ 2),
      integrate_quadratic hv hc, smul_eq_mul]
  have hs' : 0 < |s⁻¹| := abs_pos.mpr (inv_ne_zero hs)
  have he : 0 < energy u := by rw [hE]; positivity
  have hk : coercivitySq (step a b) ≤ residual (step a b) u / energy u :=
    csInf_le (ratios_bddBelow _) ⟨u, hu, huc, he, rfl⟩
  have hh := (le_div_iff₀ he).mp hk
  rw [hE, hR, mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh hs'

private theorem limit_le_of_pos {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℝ, 0 < t → f t ≤ g t) : f 0 ≤ g 0 :=
  le_of_tendsto_of_tendsto hf.continuousWithinAt hg.continuousWithinAt
    (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)
      fun t ht => h t ht)

private theorem step_exact (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    coercivitySq (step a b) = min 1 (min (a ^ 2) (b ^ 2)) := by
  refine le_antisymm ?_ (le_csInf (ratios_nonempty _) ?_)
  · obtain ⟨A, B, hA, hB, h⟩ := step_dilation_bounds a b
    let k := coercivitySq (step a b)
    have ha' : k * B ≤ a ^ 2 * B := by
      have hh := limit_le_of_pos (f := fun t => k * (t ^ 2 * A + B))
        (g := fun t => t ^ 2 * A + a ^ 2 * B) (by fun_prop) (by fun_prop) fun t ht => by
          simpa [k, neg_sq, show ¬ 0 < -t by linarith] using h (-t) (by linarith)
      simpa using hh
    have hb' : k * B ≤ b ^ 2 * B := by
      have hh := limit_le_of_pos (f := fun t => k * (t ^ 2 * A + B))
        (g := fun t => t ^ 2 * A + b ^ 2 * B) (by fun_prop) (by fun_prop) fun t ht => by
          simpa [k, ht] using h t ht.ne'
      simpa using hh
    have h1 : k * A ≤ 1 * A := by
      have hh := limit_le_of_pos (f := fun t => k * (A + t ^ 2 * B))
        (g := fun t => A + t ^ 2 * (b ^ 2 * B)) (by fun_prop) (by fun_prop) fun t ht => by
          have hi := h t⁻¹ (inv_ne_zero ht.ne')
          rw [if_pos (inv_pos.mpr ht)] at hi
          have hunit : t ^ 2 * t⁻¹ ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
          calc
            k * (A + t ^ 2 * B) = k * ((t ^ 2 * t⁻¹ ^ 2) * A + t ^ 2 * B) := by
              rw [hunit, one_mul]
            _ = t ^ 2 * (k * (t⁻¹ ^ 2 * A + B)) := by ring
            _ ≤ t ^ 2 * (t⁻¹ ^ 2 * A + b ^ 2 * B) :=
              mul_le_mul_of_nonneg_left hi (sq_nonneg t)
            _ = (t ^ 2 * t⁻¹ ^ 2) * A + t ^ 2 * (b ^ 2 * B) := by ring
            _ = A + t ^ 2 * (b ^ 2 * B) := by rw [hunit, one_mul]
      simpa using hh
    exact le_min (le_of_mul_le_mul_right h1 hA)
      (le_min (le_of_mul_le_mul_right ha' hB) (le_of_mul_le_mul_right hb' hB))
  · rintro r ⟨u, hu, hc, he, rfl⟩
    exact (le_div_iff₀ he).2 (step_coercive a b ha hb hu hc)

private theorem square_difference (p q e : ℝ) (he : 0 < e) :
    |(p + q) ^ 2 - p ^ 2| ≤ e * p ^ 2 + (1 + e⁻¹) * q ^ 2 := by
  have hp : 0 ≤ (e * p - q) ^ 2 / e := div_nonneg (sq_nonneg _) he.le
  have hn : 0 ≤ (e * p + q) ^ 2 / e := div_nonneg (sq_nonneg _) he.le
  have heq : (e * p - q) ^ 2 / e = e * p ^ 2 + e⁻¹ * q ^ 2 - 2 * p * q := by
    field_simp
    <;> ring
  have heq' : (e * p + q) ^ 2 / e = e * p ^ 2 + e⁻¹ * q ^ 2 + 2 * p * q := by
    field_simp
    <;> ring
  rw [heq] at hp
  rw [heq'] at hn
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg q], by nlinarith⟩

private theorem ratio_comparison {f : ℝ → ℝ} {T a b scale M e : ℝ} (hT : 0 < T)
    (hscale : 0 < scale) (hM : 0 ≤ M) (he : 0 < e) (hf : Continuous f)
    (hfM : ∀ x, |f x| ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hLeft : ∀ x < -T, f x = a) (hRight : ∀ x > T, f x = b)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hE : 0 < energy u) :
    |residual (fun x => f (scale * x)) u / energy u -
      residual (step a b) u / energy u| ≤
      e * (2 * (1 + M ^ 2)) + (1 + e⁻¹) * (2 * M) ^ 2 * (2 * T / scale) := by
  let g := fun x => f (scale * x)
  let J := Icc (-T / scale) (T / scale)
  let C := (1 + e⁻¹) * (2 * M) ^ 2 * energy u
  let err := fun x => (g x - step a b x) * u x
  have hstep : ∀ x, |step a b x| ≤ M := fun x => by
    by_cases h : x ≤ 0 <;> simp [step, h, ha, hb]
  have hg : Measurable g := by unfold g; fun_prop
  have hdi := residual_integrable hg (fun _ => hfM _) hM hu hc
  have hsi := residual_integrable (step_measurable a b) hstep hM hu hc
  have h0 : 0 ≤ 1 + e⁻¹ := by positivity
  have hJ : MeasurableSet J := measurableSet_Icc
  have hpoint (x : ℝ) :
      |(deriv u x + g x * u x) ^ 2 - (deriv u x + step a b x * u x) ^ 2| ≤
        e * (2 * (1 + M ^ 2)) * (deriv u x ^ 2 + u x ^ 2) + J.indicator (fun _ => C) x := by
    have hd := square_difference (deriv u x + step a b x * u x) (err x) e he
    have hadd : (deriv u x + step a b x * u x) + err x = deriv u x + g x * u x := by
      unfold err
      ring
    rw [hadd] at hd
    refine hd.trans (add_le_add ?_ ?_)
    · calc
        _ ≤ e * ((2 * (1 + M ^ 2)) * (deriv u x ^ 2 + u x ^ 2)) :=
          mul_le_mul_of_nonneg_left (pointwise_bound hstep hM x) he.le
        _ = _ := by ring
    · by_cases hx : x ∈ J
      · rw [Set.indicator_of_mem hx]
        have hgdiff : |g x - step a b x| ≤ 2 * M := by
          have hh : |g x - step a b x| ≤ |g x| + |step a b x| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g x) (-(step a b x))
          linarith [hfM (scale * x), hstep x]
        have hgdiff' : (g x - step a b x) ^ 2 ≤ (2 * M) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgdiff 2
        have hu' := continuousCauchy hu hc x
        unfold err C
        rw [mul_pow, mul_assoc]
        gcongr
      · rw [Set.indicator_of_notMem hx]
        have hzero : g x = step a b x := by
          have hh : x < -T / scale ∨ T / scale < x := by
            simpa only [J, mem_Icc, not_and_or, not_le] using hx
          rcases hh with h | h
          · have hh := (lt_div_iff₀ hscale).1 h
            have hx0 : x ≤ 0 := (lt_trans h (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hscale)).le
            exact (hLeft (scale * x) (by linarith)).trans (by simp [step, hx0])
          · have hh := (div_lt_iff₀ hscale).1 h
            have hx0 : 0 < x := lt_trans (div_pos hT hscale) h
            exact (hRight (scale * x) (by linarith)).trans (by simp [step, not_le.mpr hx0])
        simp [err, hzero]
  have hiJ : Integrable (J.indicator fun _ => C) := by
    rw [integrable_indicator_iff hJ]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint := (norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
    (fun x => (deriv u x + g x * u x) ^ 2 - (deriv u x + step a b x * u x) ^ 2))
  have hil : |residual g u - residual (step a b) u| ≤
      (e * (2 * (1 + M ^ 2))) * energy u + C * (2 * T / scale) := by
    unfold residual
    rw [← integral_sub hdi hsi, ← Real.norm_eq_abs]
    apply hint.trans
    have hh := integral_mono ((hdi.sub hsi).norm)
      (((energy_integrable hu hc).const_mul (e * (2 * (1 + M ^ 2)))).add hiJ)
      (fun x => by simpa only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] using hpoint x)
    change (∫ x, ‖(deriv u x + g x * u x) ^ 2 - (deriv u x + step a b x * u x) ^ 2‖) ≤
      (∫ x, (e * (2 * (1 + M ^ 2))) * (deriv u x ^ 2 + u x ^ 2) + J.indicator (fun _ => C) x) at hh
    rw [integral_add ((energy_integrable hu hc).const_mul _) hiJ, integral_const_mul,
      integral_indicator hJ, setIntegral_const, smul_eq_mul] at hh
    have hmass : volume.real J = 2 * T / scale := by
      change volume.real (Icc (-T / scale) (T / scale)) = _
      have hpos := div_pos hT hscale
      rw [neg_div, Real.volume_real_Icc_of_le (by linarith : -(T / scale) ≤ T / scale)]
      ring
    rw [hmass, mul_comm (2 * T / scale) C] at hh
    exact hh
  change _ ≤ _
  rw [← sub_div, abs_div, abs_of_pos hE]
  apply (div_le_iff₀ hE).2
  refine hil.trans_eq ?_
  unfold C
  ring

private theorem infs_close {g h : ℝ → ℝ} {δ : ℝ}
    (hp : ∀ u, ContDiff ℝ 1 u → HasCompactSupport u → 0 < energy u →
      |residual g u / energy u - residual h u / energy u| ≤ δ) :
    |coercivitySq g - coercivitySq h| ≤ δ := by
  have hlo : coercivitySq h - δ ≤ coercivitySq g := by
    refine le_csInf (ratios_nonempty _) ?_
    rintro r ⟨u, hu, hc, he, rfl⟩
    have hh : coercivitySq h ≤ residual h u / energy u :=
      csInf_le (ratios_bddBelow _) ⟨u, hu, hc, he, rfl⟩
    linarith [(abs_le.mp (hp u hu hc he)).1]
  have hhi : coercivitySq g - δ ≤ coercivitySq h := by
    refine le_csInf (ratios_nonempty _) ?_
    rintro r ⟨u, hu, hc, he, rfl⟩
    have hh : coercivitySq g ≤ residual g u / energy u :=
      csInf_le (ratios_bddBelow _) ⟨u, hu, hc, he, rfl⟩
    linarith [(abs_le.mp (hp u hu hc he)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bounded_profile {f : ℝ → ℝ} {T a b : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hLeft : ∀ x < -T, f x = a) (hRight : ∀ x > T, f x = b) :
    ∃ M : ℝ, 0 ≤ M ∧ |a| ≤ M ∧ |b| ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := -T) (b := T)).exists_isMaxOn
    ⟨0, by constructor <;> linarith⟩ hf.abs.continuousOn
  let M := max (|f z|) (max |a| |b|)
  refine ⟨M, le_trans (abs_nonneg _) (le_max_left _ _), le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _), fun x => ?_⟩
  by_cases hl : x < -T
  · rw [hLeft _ hl]
    exact le_max_of_le_right (le_max_left _ _)
  · by_cases hr : T < x
    · rw [hRight _ hr]
      exact le_max_of_le_right (le_max_right _ _)
    · exact (hz ⟨not_lt.mp hl, not_lt.mp hr⟩).trans (le_max_left _ _)

theorem fastScaling (f : ℝ → ℝ) (T a b : ℝ) (hT : 0 < T)
    (ha : 0 < a) (hb : b < 0) (hf : Continuous f)
    (hLeft : ∀ x < -T, f x = a) (hRight : ∀ x > T, f x = b) :
    Tendsto (fun scale => inverseNorm (fun x => f (scale * x))) atTop
      (𝓝 ((Real.sqrt (min 1 (min (a ^ 2) (b ^ 2))))⁻¹)) := by
  have hpos := step_positive a b ha hb
  obtain ⟨M, hM, haM, hbM, hfM⟩ := bounded_profile hT hf hLeft hRight
  have hlim : Tendsto (fun scale => coercivitySq (fun x => f (scale * x))) atTop
      (𝓝 (coercivitySq (step a b))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B := 2 * (1 + M ^ 2)
    let e := ε / (4 * (B + 1))
    have hB : 0 < B := by unfold B; positivity
    have he : 0 < e := by unfold e; positivity
    have heB : e * B ≤ ε / 4 := by
      calc
        _ ≤ e * (B + 1) := by gcongr <;> linarith
        _ = _ := by unfold e; field_simp
    let V := (1 + e⁻¹) * (2 * M) ^ 2 * (2 * T)
    have hV : 0 ≤ V := by positivity
    filter_upwards [eventually_ge_atTop (1 + 4 * V / ε)] with scale hscale
    have hscalepos : 0 < scale := by
      have : 0 ≤ 4 * V / ε := by positivity
      linarith
    have htail : V / scale ≤ ε / 4 := (div_le_iff₀ hscalepos).2 (by
      have h := (div_le_iff₀ hε).1 (show 4 * V / ε ≤ scale by linarith)
      nlinarith)
    rw [Real.dist_eq]
    have hinf := infs_close (g := fun x => f (scale * x)) (h := step a b)
      (fun u hu hc hEu => ratio_comparison hT hscalepos hM he hf hfM haM hbM hLeft hRight hu hc hEu)
    have heq : (1 + e⁻¹) * (2 * M) ^ 2 * (2 * T / scale) = V / scale := by
      simp only [V, mul_div_assoc]
    rw [heq] at hinf
    exact hinf.trans_lt (by dsimp [B] at heB; linarith)
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hlim
  rw [← step_exact a b ha hb]
  exact hsqrt.inv₀ (Real.sqrt_ne_zero'.mpr hpos)

end OMA.S_mo_79168

theorem OMA.solution : type_of% @OMA.S_mo_79168.main := OMA.S_mo_79168.fastScaling
