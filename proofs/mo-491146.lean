import OMAStatements.S_mo_491146
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open OMA.S_mo_491146 MeasureTheory

private lemma measurable_boxMuller : Measurable boxMuller := by
  unfold boxMuller
  have h1 : Measurable (fun p : ℝ × ℝ => Real.sqrt (-2 * Real.log p.1)) :=
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp measurable_fst)))
  have h2 : Measurable (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2)) :=
    Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)
  have h3 : Measurable (fun p : ℝ × ℝ => Real.sin (2 * Real.pi * p.2)) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul measurable_snd)
  exact (h1.mul h2).prodMk (h1.mul h3)

private lemma lintegral_Ioo_period (h : ℝ → ENNReal) (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ) :
    ∫⁻ v in Set.Ioo (0 : ℝ) 1, h (2 * Real.pi * v) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (2 * Real.pi)⁻¹ * h θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by linarith
  have hsplit1 : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 : Set ℝ) := by
    rw [Filter.eventuallyEq_set, ae_iff]
    refine measure_mono_null (t := ({1 / 2} : Set ℝ)) ?_ (by simp)
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union] at hx
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply hx
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨h1, hlt⟩
      · right; exact ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hsplit2 : (Set.Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo (-Real.pi) 0 : Set ℝ) := by
    rw [Filter.eventuallyEq_set, ae_iff]
    refine measure_mono_null (t := ({0} : Set ℝ)) ?_ (by simp)
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union] at hx
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply hx
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; exact ⟨h1, hlt⟩
      · left; exact ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [setLIntegral_congr hsplit1, setLIntegral_congr hsplit2]
  have hd1 : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  have hd2 : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ioo (-Real.pi) 0) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.1, hx2.2]
  rw [lintegral_union measurableSet_Ioo hd1, lintegral_union measurableSet_Ioo hd2]
  congr 1
  · have himg : (fun θ => θ / (2 * Real.pi)) '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (0 : ℝ) (1 / 2) := by
      ext v
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
        constructor
        · exact div_pos h1 h2pi
        · rw [div_lt_div_iff₀ h2pi (by norm_num : (0 : ℝ) < 2)]; linarith
      · rintro ⟨h1, h2⟩
        refine ⟨2 * Real.pi * v, ⟨by nlinarith, by nlinarith⟩, ?_⟩
        field_simp
    rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := fun θ => θ / (2 * Real.pi))
      (f' := fun _ => (2 * Real.pi)⁻¹) measurableSet_Ioo
      (fun θ _ => ((hasDerivAt_id θ).div_const (2 * Real.pi)).hasDerivWithinAt.congr_deriv (by simp))
      (fun a _ b _ hab => by dsimp only at hab; field_simp at hab; linarith)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [abs_of_pos (inv_pos.2 h2pi), mul_div_cancel₀ _ h2pi.ne']
  · have himg : (fun θ => (θ + 2 * Real.pi) / (2 * Real.pi)) '' Set.Ioo (-Real.pi) 0 =
        Set.Ioo (1 / 2 : ℝ) 1 := by
      ext v
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
        constructor
        · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2pi]; linarith
        · rw [div_lt_one h2pi]; linarith
      · rintro ⟨h1, h2⟩
        refine ⟨2 * Real.pi * v - 2 * Real.pi, ⟨by nlinarith, by nlinarith⟩, ?_⟩
        field_simp; ring
    rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := fun θ => (θ + 2 * Real.pi) / (2 * Real.pi))
      (f' := fun _ => (2 * Real.pi)⁻¹) measurableSet_Ioo
      (fun θ _ => (((hasDerivAt_id θ).add_const (2 * Real.pi)).div_const (2 * Real.pi)).hasDerivWithinAt.congr_deriv (by simp))
      (fun a _ b _ hab => by dsimp only at hab; field_simp at hab; linarith)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [abs_of_pos (inv_pos.2 h2pi), mul_div_cancel₀ _ h2pi.ne', hper θ]

private lemma lintegral_Ioo_exp_sq (g : ℝ → ENNReal) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
        g (Real.exp (-(r ^ 2) / 2)) := by
  let f : ℝ → ℝ := fun r => Real.exp (-(r ^ 2) / 2)
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, f]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 ?_⟩
      nlinarith
    · rintro ⟨hu0, hu1⟩
      have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
      refine ⟨Real.sqrt (-2 * Real.log u), Real.sqrt_pos.2 (by linarith), ?_⟩
      rw [Real.sq_sqrt (by linarith)]
      have : -(-2 * Real.log u) / 2 = Real.log u := by ring
      rw [this, Real.exp_log hu0]
  have hf' : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (-r * Real.exp (-(r ^ 2) / 2)) (Set.Ioi 0) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-r) r := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      exact (hp.neg.div_const 2).congr_deriv (by ring)
    exact (h1.exp.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    simp only [f, Real.exp_eq_exp] at hab
    have hsq : a ^ 2 = b ^ 2 := by linarith
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    nlinarith
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have habs : |-r * Real.exp (-(r ^ 2) / 2)| = r * Real.exp (-(r ^ 2) / 2) := by
    rw [abs_mul, abs_neg, abs_of_pos hr0, abs_of_pos (Real.exp_pos _)]
  rw [habs]

private lemma boxMuller_2D :
    (uniform01.prod uniform01).map boxMuller = stdGaussian2D := by
  ext S hS
  rw [Measure.map_apply measurable_boxMuller hS]
  rw [stdGaussian2D, withDensity_apply _ hS]
  have h1 : (uniform01.prod uniform01) (boxMuller ⁻¹' S) =
      ∫⁻ p : ℝ × ℝ, (boxMuller ⁻¹' S).indicator 1 p ∂(uniform01.prod uniform01) := by
    simp [lintegral_indicator (measurable_boxMuller hS)]
  rw [h1]
  simp only [uniform01]
  rw [lintegral_prod _ ((measurable_one.indicator (measurable_boxMuller hS)).aemeasurable)]
  have hinner : ∀ u : ℝ,
      ∫⁻ v in Set.Ioo (0 : ℝ) 1, (boxMuller ⁻¹' S).indicator 1 (u, v) =
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            S.indicator 1 (Real.sqrt (-2 * Real.log u) * Real.cos θ,
                           Real.sqrt (-2 * Real.log u) * Real.sin θ) := by
    intro u
    let h : ℝ → ENNReal := fun θ =>
      S.indicator 1 (Real.sqrt (-2 * Real.log u) * Real.cos θ,
                     Real.sqrt (-2 * Real.log u) * Real.sin θ)
    have hper : ∀ θ, h (θ + 2 * Real.pi) = h θ := by
      intro θ
      simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have heq : ∀ v : ℝ, (boxMuller ⁻¹' S).indicator 1 (u, v) = h (2 * Real.pi * v) := by
      intro v
      by_cases hm : boxMuller (u, v) ∈ S
      · have h1 : (u, v) ∈ boxMuller ⁻¹' S := hm
        rw [Set.indicator_of_mem h1, show h (2 * Real.pi * v) = S.indicator 1 (boxMuller (u, v)) from rfl,
            Set.indicator_of_mem hm]; rfl
      · have h1 : (u, v) ∉ boxMuller ⁻¹' S := hm
        rw [Set.indicator_of_notMem h1, show h (2 * Real.pi * v) = S.indicator 1 (boxMuller (u, v)) from rfl,
            Set.indicator_of_notMem hm]
    simp_rw [heq]
    exact lintegral_Ioo_period h hper
  simp_rw [hinner]
  rw [lintegral_Ioo_exp_sq]
  have hstep : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
        (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            S.indicator 1 (Real.sqrt (-2 * Real.log (Real.exp (-(r ^ 2) / 2))) * Real.cos θ,
                           Real.sqrt (-2 * Real.log (Real.exp (-(r ^ 2) / 2))) * Real.sin θ)) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r *
          S.indicator (fun x : ℝ × ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)))
            (polarCoord.symm (r, θ)) := by
    intro r hr
    have hr0 : 0 < r := hr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hsqrt : Real.sqrt (-2 * Real.log (Real.exp (-(r ^ 2) / 2))) = r := by
      rw [Real.log_exp]
      have : -2 * (-(r ^ 2) / 2) = r ^ 2 := by ring
      rw [this, Real.sqrt_sq hr0.le]
    rw [hsqrt]
    have hpol : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
    rw [hpol]
    have hnorm : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc
        (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    by_cases hm : (r * Real.cos θ, r * Real.sin θ) ∈ S
    · simp only [Set.indicator_of_mem hm, Pi.one_apply, mul_one, hnorm]
      rw [← ENNReal.ofReal_mul (mul_nonneg hr0.le (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul hr0.le]
      congr 1; ring
    · simp only [Set.indicator_of_notMem hm, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
  let F : ℝ × ℝ → ENNReal :=
    S.indicator fun x : ℝ × ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2))
  have hFmeas : Measurable F := by
    refine Measurable.indicator ?_ hS
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg.div_const 2)))
  have hpol_symm_meas : Measurable (fun p : ℝ × ℝ => polarCoord.symm p) :=
    (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
      (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
  have hpol_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hFmeas.comp hpol_symm_meas)
  have hprod_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) =
      (volume : Measure (ℝ × ℝ)).restrict polarCoord.target := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (polarCoord.symm p))
        hpol_meas.aemeasurable, hprod_eq]
  have hcomp := lintegral_comp_polarCoord_symm F
  simp only [smul_eq_mul] at hcomp
  rw [hcomp, lintegral_indicator hS]

theorem OMA.solution : type_of% @OMA.S_mo_491146.main := by
  refine ⟨boxMuller_2D, ?_⟩
  have hcomp : (fun p => (boxMuller p).2) = Prod.snd ∘ boxMuller := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_boxMuller, boxMuller_2D]
  ext T hT
  rw [Measure.map_apply measurable_snd hT, stdGaussian2D, stdGaussian1D,
      withDensity_apply _ (measurable_snd hT), withDensity_apply _ hT]
  rw [← lintegral_indicator (measurable_snd hT), Measure.volume_eq_prod]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (Prod.snd ⁻¹' T).indicator (fun x : ℝ × ℝ =>
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2))) p) := by
    refine Measurable.indicator ?_ (measurable_snd hT)
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp
        (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg.div_const 2)))
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  rw [← lintegral_indicator hT]
  have hgauss : ∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) = 1 := by
    have hnonneg : ∀ x : ℝ, 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := fun x =>
      mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine (h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
      congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
    have hval : ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) = 1 := by
      rw [integral_const_mul]
      have heq : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) =
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        ext x; congr 1; ring
      rw [heq, integral_gaussian (1 / 2 : ℝ)]
      have h2pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [h2pi, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith [Real.pi_pos]))]
    rw [hval, ENNReal.ofReal_one]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ T
  · have hmem : ∀ x : ℝ, (x, y) ∈ Prod.snd ⁻¹' T := fun _ => hy
    simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem _)]
    have hfac : ∀ x : ℝ,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2)) *
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) := by
      intro x
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
      congr 1
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by linarith [Real.pi_pos])
      calc
        (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-(y ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)) := by
              rw [hsq, ← Real.exp_add]; congr 2; ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) := by
              rw [mul_inv]; ring
    simp_rw [hfac]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgauss, mul_one]
  · have hnmem : ∀ x : ℝ, (x, y) ∉ Prod.snd ⁻¹' T := fun _ => hy
    simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem (hnmem _), lintegral_zero]
