import OMAReductions.R_oeis_a383856_R1
import Mathlib

/-!
Thin annuli bound the angular averages. Their masses are differences of weighted
ball integrals, whose shifted powers convolve by the beta integral. A Gaussian
estimate bounds all dimensions at least 81.
-/

open MeasureTheory Set Metric

namespace OMA.S_oeis_a383856

private noncomputable def condFn (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, max 0 (1 - (length : ℝ) * |x i| / (10 * ‖x‖))

lemma fitProbability_eq_div (length d : ℕ) :
    fitProbability length d =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, condFn length d x) /
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := rfl

lemma condFn_nonneg (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ condFn length d x :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

lemma condFn_le_one (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    condFn length d x ≤ 1 := by
  refine Finset.prod_le_one (fun _ _ => le_max_left _ _) fun i _ => ?_
  refine max_le (by norm_num) ?_
  have h1 : 0 ≤ (length : ℝ) * |x i| / (10 * ‖x‖) := by positivity
  linarith

lemma condFn_smul (length d : ℕ) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    condFn length d (r • x) = condFn length d x := by
  simp only [condFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hnorm : ‖r • x‖ = r * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hxi : |(r • x) i| = r * |x i| := by
    simp [abs_mul, abs_of_pos hr]
  rw [hnorm, hxi]
  have hr0 : r ≠ 0 := hr.ne'
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · have : (length : ℝ) * (r * |x i|) / (10 * (r * ‖x‖)) =
        (length : ℝ) * |x i| / (10 * ‖x‖) := by
      field_simp [hr0, hx]
    rw [this]

lemma condFn_measurable (length d : ℕ) : Measurable (condFn length d) := by
  unfold condFn
  refine Finset.measurable_prod _ fun i _ => ?_
  refine measurable_const.max ?_
  refine measurable_const.sub ?_
  refine Measurable.div ?_ ?_
  · exact measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable.abs)
  · exact measurable_const.mul continuous_norm.measurable

lemma fitProbability_nonneg (length d : ℕ) : 0 ≤ fitProbability length d := by
  rw [fitProbability_eq_div]
  refine div_nonneg (setIntegral_nonneg measurableSet_ball fun x _ => condFn_nonneg length d x)
    ENNReal.toReal_nonneg

lemma fitProbability_one (length : ℕ) (h : 10 ≤ length) :
    fitProbability length 1 = 0 := by
  rw [fitProbability_eq_div]
  have hzero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, condFn length 1 x = 0 := by
    have h_ae : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
        condFn length 1 x = 0 := by
      have hne : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)), x ≠ 0 := by
        rw [ae_restrict_iff' measurableSet_ball]
        have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := measure_singleton 0
        filter_upwards [compl_mem_ae_iff.mpr h0] with x hx _
        exact hx
      filter_upwards [hne] with x hx
      simp only [condFn, Fin.prod_univ_one]
      have hnorm : ‖x‖ = |x 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      have hpos : 0 < |x 0| := by
        rw [← hnorm]
        exact norm_pos_iff.mpr hx
      have hlen : (10 : ℝ) ≤ (length : ℝ) := by exact_mod_cast h
      have hle : 1 - (length : ℝ) * |x 0| / (10 * ‖x‖) ≤ 0 := by
        rw [hnorm]
        have : (length : ℝ) * |x 0| / (10 * |x 0|) = (length : ℝ) / 10 := by
          field_simp [hpos.ne']
        rw [this]
        linarith
      exact max_eq_left hle
    rw [integral_eq_zero_of_ae h_ae]
  rw [hzero, zero_div]

lemma condFn_le_exp_neg_sum (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    condFn length d x ≤ Real.exp (- ((length : ℝ) * (∑ i : Fin d, |x i|) / (10 * ‖x‖))) := by
  by_cases h0 : ∃ i : Fin d, 1 - (length : ℝ) * |x i| / (10 * ‖x‖) ≤ 0
  · obtain ⟨i, hi⟩ := h0
    have hprod : condFn length d x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact max_eq_left hi
    rw [hprod]
    exact (Real.exp_pos _).le
  · push Not at h0
    calc condFn length d x
        = ∏ i : Fin d, (1 - (length : ℝ) * |x i| / (10 * ‖x‖)) := by
          refine Finset.prod_congr rfl fun i _ => max_eq_right (h0 i).le
      _ ≤ ∏ i : Fin d, Real.exp (- ((length : ℝ) * |x i| / (10 * ‖x‖))) := by
          refine Finset.prod_le_prod (fun i _ => (h0 i).le) fun i _ => ?_
          have := Real.add_one_le_exp (- ((length : ℝ) * |x i| / (10 * ‖x‖)))
          linarith
      _ = Real.exp (∑ i : Fin d, - ((length : ℝ) * |x i| / (10 * ‖x‖))) := by
          rw [Real.exp_sum]
      _ = Real.exp (- ((length : ℝ) * (∑ i : Fin d, |x i|) / (10 * ‖x‖))) := by
          congr 1
          rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]

lemma integral_radial_mul_ball {d : ℕ} (hd : 0 < d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_smul : ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = g x) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, g x =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g u.1 ∂volume.toSphere) / (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [← integral_indicator measurableSet_ball]
  conv_lhs =>
    rw [← restrict_compl_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 0,
      ← integral_subtype_comap (measurableSet_singleton _).compl]
  have hemb := Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)))
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  have h_eq : ∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator g x.1 ∂(Measure.comap Subtype.val volume) =
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ),
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator g
          ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p).1
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1))) := by
    rw [← hmp.integral_comp hemb (fun p =>
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator g
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p).1)]
    simp only [Homeomorph.symm_apply_apply]
  rw [h_eq]
  have hfn : (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) =>
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator g
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p).1) =
      fun p => g p.1.1 * (Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)) p.2 := by
    ext ⟨u, r⟩
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hval : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm (u, r)).1 = r.1 • u.1 := rfl
    rw [hval]
    by_cases hr : r.1 < 1
    · have hmem : r.1 • u.1 ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg r.2.out.le, hu, mul_one]
        exact hr
      simp [hmem, show r < ⟨1, mem_Ioi.2 one_pos⟩ from hr, hg_smul r.1 r.2.out u.1]
    · have hmem : r.1 • u.1 ∉ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg r.2.out.le, hu, mul_one]
        exact hr
      simp [hmem, show ¬ r < ⟨1, mem_Ioi.2 one_pos⟩ from hr]
  rw [hfn, hfin]
  rw [integral_prod_mul (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => g u.1)
    (g := fun r : Ioi (0 : ℝ) => (Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)) r)]
  have hvol : ∫ r : Ioi (0 : ℝ), (Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)) r
      ∂(Measure.volumeIoiPow (d - 1)) = 1 / (d : ℝ) := by
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.volumeIoiPow_apply_Iio]
    have hd1 : (↑(d - 1) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
    simp only [one_pow, hd1, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / d)]
  rw [hvol, mul_one_div]

lemma fitProbability_eq_toSphere (length d : ℕ) (hd : 0 < d) :
    fitProbability length d =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, condFn length d u.1 ∂volume.toSphere) /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [fitProbability_eq_div, integral_radial_mul_ball hd _ (fun r hr x => condFn_smul length d hr x)]
  rw [div_div, ← Measure.real_def,
    Measure.toSphere_real_apply_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    hfin, mul_comm]

lemma integral_radial_factor {d : ℕ} (hd : 0 < d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → ℝ)
    (hg_smul : ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = g x) :
    ∫ x : EuclideanSpace ℝ (Fin d), g x * w ‖x‖ =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g u.1 ∂volume.toSphere) *
        (∫ r : Ioi (0 : ℝ), w r.1 ∂(Measure.volumeIoiPow (d - 1))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  conv_lhs =>
    rw [← restrict_compl_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 0,
      ← integral_subtype_comap (measurableSet_singleton _).compl]
  have hemb := Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)))
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  have h_eq : ∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
        g x.1 * w ‖x.1‖ ∂(Measure.comap Subtype.val volume) =
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ),
        (fun q => g q.1 * w ‖q.1‖)
          ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1))) := by
    rw [← hmp.integral_comp hemb (fun p =>
      (fun q => g q.1 * w ‖q.1‖)
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p))]
    simp only [Homeomorph.symm_apply_apply]
  rw [h_eq]
  have hfn : (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) =>
      g ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p).1 *
        w ‖((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm p).1‖) =
      fun p => g p.1.1 * w p.2.1 := by
    ext ⟨u, r⟩
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hval : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm (u, r)).1 = r.1 • u.1 := rfl
    rw [hval, hg_smul r.1 r.2 u.1, norm_smul, Real.norm_of_nonneg r.2.out.le, hu, mul_one]
  rw [hfn, hfin]
  rw [integral_prod_mul (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => g u.1)
    (g := fun r : Ioi (0 : ℝ) => w r.1)]

lemma integral_gaussian_euclidean (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (- ‖x‖ ^ 2) = (√Real.pi) ^ d := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hemb]
  have hfn : (fun v : Fin d → ℝ => Real.exp (- ‖WithLp.toLp 2 v‖ ^ 2)) =
      fun v => ∏ i : Fin d, Real.exp (- (v i) ^ 2) := by
    ext v
    have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hfn, integral_fintype_prod_volume_eq_prod (f := fun _ (t : ℝ) => Real.exp (- t ^ 2))]
  have hg : (∫ t : ℝ, Real.exp (- t ^ 2)) = √Real.pi := by
    simpa using integral_gaussian 1
  simp [hg]

lemma fitProbability_eq_gaussian (length d : ℕ) (hd : 0 < d) :
    fitProbability length d =
      (∫ x : EuclideanSpace ℝ (Fin d), condFn length d x * Real.exp (- ‖x‖ ^ 2)) /
        (√Real.pi) ^ d := by
  have h1 := integral_radial_factor hd (condFn length d) (fun r => Real.exp (-r ^ 2))
    (fun r hr x => condFn_smul length d hr x)
  have h2 := integral_radial_factor hd (fun _ => (1 : ℝ)) (fun r => Real.exp (-r ^ 2)) (fun _ _ _ => rfl)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h2
  rw [integral_gaussian_euclidean] at h2
  have hpos : 0 < (√Real.pi) ^ d := by positivity
  have hI_ne : ∫ r : Ioi (0 : ℝ), Real.exp (- r.1 ^ 2) ∂(Measure.volumeIoiPow (d - 1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact hpos.ne' h2
  have hV_ne : volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact hpos.ne' h2
  rw [fitProbability_eq_toSphere length d hd, h1, h2]
  field_simp [hI_ne, hV_ne]

private noncomputable def ballMoment (n : ℕ) (s : ℝ) : ℝ :=
  if 0 < s then s ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) else 0

private noncomputable def momentDensity (n : ℕ) (s : ℝ) : ℝ :=
  if 0 < s then s ^ ((n : ℝ) / 2 - 1) / Real.Gamma ((n : ℝ) / 2) else 0

private lemma integral_sq_abs (f : ℝ → ℝ) :
    (∫ x : ℝ, |x| * f (x ^ 2)) = ∫ y in Ioi (0 : ℝ), f y := by
  have himage : (fun x : ℝ => x ^ 2) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos (mem_Ioi.mp hx) 2
    · intro hy
      exact ⟨√y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    exact pow_left_inj₀ hx.le hy.le (by decide : (2 : ℕ) ≠ 0) |>.mp hxy
  have he := integral_image_eq_integral_abs_deriv_smul (f := fun x : ℝ => x ^ 2)
    (f' := fun x => 2 * x) measurableSet_Ioi
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt) hinj f
  rw [himage] at he
  rw [show (fun x : ℝ => |x| * f (x ^ 2)) = (fun x => |x| * f (|x| ^ 2)) by
    ext x; rw [sq_abs], integral_comp_abs (f := fun x => x * f (x ^ 2)),
    ← integral_const_mul, he]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (by norm_num) (le_of_lt (by exact hx)))]
    ring

private lemma integral_beta_real {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..s, t ^ (a - 1) * (s - t) ^ (b - 1)) =
      s ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hs
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)] at h
  have hcast : (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) *
      ((s : ℂ) - t) ^ ((b : ℂ) - 1)) =ᵐ[volume.restrict (Ioc 0 s)]
      (fun t : ℝ => ((t ^ (a - 1) * (s - t) ^ (b - 1) : ℝ) : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h₁ : 0 ≤ t := ht.1.le
    have h₂ : 0 ≤ s - t := sub_nonneg.mpr ht.2
    push_cast [Complex.ofReal_cpow h₁, Complex.ofReal_cpow h₂]
    rfl
  rw [intervalIntegral.integral_of_le hs.le, integral_congr_ae hcast,
    ← intervalIntegral.integral_of_le hs.le] at h
  have hc : Complex.ofReal (∫ t in (0 : ℝ)..s, t ^ (a - 1) * (s - t) ^ (b - 1)) =
      ∫ t : ℝ in 0..s, Complex.ofReal (t ^ (a - 1) * (s - t) ^ (b - 1)) := by
    rw [intervalIntegral.integral_ofReal]
  rw [← hc] at h
  have hg : Complex.Gamma ((a : ℂ) + (b : ℂ)) = Complex.ofReal (Real.Gamma (a + b)) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [hg] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow hs.le,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.Gamma_ofReal] using h

private lemma integral_momentDensity {n k : ℕ} (hn : 0 < n) {j : ℝ} (hj : 0 ≤ j) (s : ℝ) :
    (∫ x : ℝ, (|x| * momentDensity n (x ^ 2 - j)) * ballMoment k (s - x ^ 2)) =
      ballMoment (n + k) (s - j) := by
  simp_rw [mul_assoc]
  rw [integral_sq_abs (fun t => momentDensity n (t - j) * ballMoment k (s - t))]
  by_cases hs : j < s
  · have hs' : 0 < s - j := sub_pos.mpr hs
    have ha : 0 < (n : ℝ) / 2 := by positivity
    have hb : 0 < (k : ℝ) / 2 + 1 := by positivity
    let a : ℝ := (n : ℝ) / 2
    let b : ℝ := (k : ℝ) / 2 + 1
    have he : (∫ t in Ioi (0 : ℝ), momentDensity n (t - j) * ballMoment k (s - t)) =
        ∫ t in Ioo j s, momentDensity n (t - j) * ballMoment k (s - t) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun t ht => hj.trans_lt ht.1) (Filter.Eventually.of_forall ?_)
      intro t ht
      by_cases htj : j < t
      · have hts : ¬ t < s := fun h => ht.2 ⟨htj, h⟩
        simp [ballMoment, sub_pos, hts]
      · simp [momentDensity, sub_pos, htj]
    rw [he]
    have he' : (∫ t in Ioo j s, momentDensity n (t - j) * ballMoment k (s - t)) =
        (∫ t in j..s, (t - j) ^ (a - 1) * (s - t) ^ (b - 1)) /
        (Real.Gamma a * Real.Gamma b) := by
      rw [intervalIntegral.integral_of_le hs.le, ← restrict_Ioo_eq_restrict_Ioc, ← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [momentDensity, ballMoment, sub_pos.mpr ht.1, sub_pos.mpr ht.2, if_true, a, b,
        add_sub_cancel_right]
      ring
    rw [he']
    have htrans :
        (∫ t in j..s, (t - j) ^ (a - 1) * (s - t) ^ (b - 1)) =
          ∫ u in (0 : ℝ)..(s-j), u ^ (a - 1) * (s-j-u) ^ (b - 1) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun t : ℝ => (t - j) ^ (a - 1) * (s - t) ^ (b - 1)) (a := 0) (b := s-j) j
      rw [zero_add, sub_add_cancel] at h
      rw [← h]
      congr 1
      ext t
      rw [add_sub_cancel_right, show s - (t + j) = s - j - t by ring]
    rw [htrans, integral_beta_real hs' ha hb, ballMoment, if_pos hs']
    have hAB : a + b = ((n + k : ℕ) : ℝ) / 2 + 1 := by push_cast; dsimp [a, b]; ring
    have hAB' : a + b - 1 = ((n + k : ℕ) : ℝ) / 2 := by rw [hAB]; ring
    rw [hAB', ← hAB]
    have hgan : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hgbn : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    calc
      _ = (s - j) ^ ((↑(n + k) : ℝ) / 2) *
          (Real.Gamma a * Real.Gamma b) / (Real.Gamma a * Real.Gamma b) /
          Real.Gamma (a + b) := by ring
      _ = _ := by rw [mul_div_cancel_right₀ _ (mul_ne_zero hgan hgbn)]
  · rw [ballMoment, if_neg (by simpa [sub_pos] using hs)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t _
    by_cases h : j < t
    · have h' : ¬ t < s := fun ht => hs (h.trans ht)
      simp [ballMoment, sub_pos, h']
    · simp [momentDensity, sub_pos, h]

private def quadraticBall (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) :=
  {x | ∑ i, (x i) ^ 2 < s}

private lemma measurableSet_quadraticBall (d : ℕ) (s : ℝ) :
    MeasurableSet (quadraticBall d s) := by
  apply measurableSet_lt
  · fun_prop
  · exact measurable_const

private noncomputable def weightedBall (d : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in quadraticBall d s, ∏ i, f (x i)

private lemma coord_sq_le_sum {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma integrableOn_weightedBall {d : ℕ} {f : ℝ → ℝ} {C s : ℝ} (hf : Measurable f)
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |f t| ≤ C) (hs : s ≤ 8 / 3) :
    IntegrableOn (fun x : Fin d → ℝ => ∏ i, f (x i)) (quadraticBall d s) := by
  have hsub : quadraticBall d s ⊆ Set.pi univ (fun _ => Icc (-2 : ℝ) 2) := by
    intro x hx i _
    have hi := (coord_sq_le_sum x i).trans_lt hx
    have habs : |x i| ≤ 2 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    exact abs_le.mp habs
  have hfin : volume (quadraticBall d s) < ⊤ := by
    refine (measure_mono hsub).trans_lt ?_
    exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  refine (integrableOn_const (C := C ^ d) hfin.ne).mono' ?_ ?_
  · exact (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_quadraticBall d s)] with x hx
    rw [Real.norm_eq_abs, Finset.abs_prod,
      show C ^ d = ∏ _i : Fin d, C by simp]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
      hC _ (((coord_sq_le_sum x i).trans_lt hx).le.trans hs)

private lemma weightedBall_succ {d : ℕ} {f : ℝ → ℝ} {C s : ℝ} (hf : Measurable f)
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |f t| ≤ C) (hs : s ≤ 8 / 3) :
    weightedBall (d + 1) f s = ∫ t : ℝ, f t * weightedBall d f (s - t ^ 2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
  have hi := (integrable_indicator_iff (measurableSet_quadraticBall (d + 1) s)).2
    (integrableOn_weightedBall (d := d + 1) hf hC hs)
  let F : (Fin (d + 1) → ℝ) → ℝ := (quadraticBall (d + 1) s).indicator
    (fun x => ∏ i, f (x i))
  have hi' : Integrable (F ∘ e.symm) ((volume : Measure ℝ).prod volume) :=
    (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hi
  rw [weightedBall, ← integral_indicator (measurableSet_quadraticBall _ _)]
  change (∫ x, F x ∂Measure.pi (fun _ => volume)) = _
  rw [← hm.symm.integral_comp' F]
  change (∫ z, (F ∘ e.symm) z ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ hi']
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [weightedBall, ← integral_indicator (measurableSet_quadraticBall _ _), ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hz : (e.symm (t, x)) 0 = t := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hsucc (i : Fin d) : (e.symm (t, x)) i.succ = x i := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmem : e.symm (t, x) ∈ quadraticBall (d + 1) s ↔ x ∈ quadraticBall d (s - t ^ 2) := by
    simp only [quadraticBall, mem_ofPred_eq, Fin.sum_univ_succ, hz, hsucc]
    constructor <;> intro h <;> linarith
  by_cases hx : x ∈ quadraticBall d (s - t ^ 2)
  · simp [F, indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), Fin.prod_univ_succ, hz, hsucc]
  · simp [F, indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]

private abbrev Kernel := AddMonoidAlgebra ℝ (ℕ × ℕ)

private noncomputable def evaluateKernel (f : ℕ × ℕ → ℝ) : Kernel →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun m => LinearMap.mulRight ℝ (f m)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma evaluateKernel_apply (f : ℕ × ℕ → ℝ) (p : Kernel) :
    evaluateKernel f p = ∑ m ∈ p.coeff.support, p.coeff m * f m := rfl

@[simp] private lemma evaluateKernel_single (f : ℕ × ℕ → ℝ) (m : ℕ × ℕ) (c : ℝ) :
    evaluateKernel f (.single m c) = c * f m := by
  change (Finsupp.single m c).sum (fun a b => b * f a) = c * f m
  rw [Finsupp.sum_single_index (zero_mul _)]

private noncomputable def evalBall (s : ℝ) := evaluateKernel
  (fun m => ballMoment m.2 (s - (m.1 : ℝ)))

private noncomputable def densityTerm (x : ℝ) (m : ℕ × ℕ) : ℝ :=
  if x = 0 ∧ m = (0, 1) then (√Real.pi)⁻¹ else
    |x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ))

private noncomputable def evalDensity (x : ℝ) := evaluateKernel (densityTerm x)

private lemma integral_kernel_term {m q : ℕ × ℕ} (hm : 0 < m.2) (s : ℝ) :
    (∫ x : ℝ, (|x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ))) *
      ballMoment q.2 (s - x ^ 2 - (q.1 : ℝ))) =
      ballMoment (m.2 + q.2) (s - ((m.1 + q.1 : ℕ) : ℝ)) := by
  have h := integral_momentDensity (k := q.2) hm (j := (m.1 : ℝ)) (by positivity)
    (s - (q.1 : ℝ))
  have hr : s - ((m.1 + q.1 : ℕ) : ℝ) = s - (q.1 : ℝ) - (m.1 : ℝ) := by
    push_cast
    ring
  rw [hr, ← h]
  congr 1
  ext x
  rw [show s - x ^ 2 - (q.1 : ℝ) = s - (q.1 : ℝ) - x ^ 2 by ring]

private lemma integrable_kernel_term {m q : ℕ × ℕ} (hm : 0 < m.2) (s : ℝ) :
    Integrable (fun x : ℝ => (|x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ))) *
      ballMoment q.2 (s - x ^ 2 - (q.1 : ℝ))) := by
  by_cases hs : 0 < s - ((m.1 + q.1 : ℕ) : ℝ)
  · by_contra hn
    have he := integral_kernel_term (q := q) hm s
    rw [integral_undef hn, ballMoment, if_pos hs] at he
    exact (div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos (by positivity))).ne' he.symm
  · have he (x : ℝ) : (|x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ))) *
        ballMoment q.2 (s - x ^ 2 - (q.1 : ℝ)) = 0 := by
      by_cases hx : 0 < x ^ 2 - (m.1 : ℝ)
      · have hnx : ¬ 0 < s - x ^ 2 - (q.1 : ℝ) := by push_cast at hs; linarith
        simp [ballMoment, hnx]
      · simp [momentDensity, hx]
    simp_rw [he]
    exact integrable_zero _ _ _

private lemma evalBall_mul (p q : Kernel) (hp : ∀ m ∈ p.coeff.support, 0 < m.2) (s : ℝ) :
    (∫ x : ℝ, evalDensity x p * evalBall (s - x ^ 2) q) = evalBall s (p * q) := by
  have hchange : (fun x : ℝ => evalDensity x p * evalBall (s - x ^ 2) q) =ᵐ[volume]
      (fun x => evaluateKernel (fun m => |x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ))) p *
        evalBall (s - x ^ 2) q) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hn : x ≠ 0 := hx
    have he : densityTerm x = fun m => |x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ)) :=
      funext fun m => by simp [densityTerm, hn]
    simp only [evalDensity, he]
  rw [integral_congr_ae hchange]
  unfold evalBall
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, map_sum, evaluateKernel_single]
  simp_rw [evaluateKernel_apply, Finset.sum_mul, Finset.mul_sum]
  have hi (m : ℕ × ℕ) (hm : m ∈ p.coeff.support) (u : ℕ × ℕ) :
      Integrable (fun x : ℝ =>
          (p.coeff m * (|x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ)))) *
          (q.coeff u * ballMoment u.2 (s - x ^ 2 - (u.1 : ℝ)))) := by
    have h := (integrable_kernel_term (q := u) (hp m hm) s).const_mul (p.coeff m * q.coeff u)
    convert h using 1
    ext x
    ring
  rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ fun u _ => hi m hm u)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (fun u _ => hi m hm u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc
    _ = ∫ x : ℝ, (p.coeff m * q.coeff u) *
        ((|x| * momentDensity m.2 (x ^ 2 - (m.1 : ℝ))) *
          ballMoment u.2 (s - x ^ 2 - (u.1 : ℝ))) := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    _ = _ := by
      rw [integral_const_mul, integral_kernel_term (q := u) (hp m hm)]
      rfl

private lemma weightedBall_eq_evalBall (p : Kernel) (hp : ∀ m ∈ p.coeff.support, 0 < m.2)
    (hf : Measurable (fun x => evalDensity x p)) {C : ℝ}
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |evalDensity t p| ≤ C) (d : ℕ) {s : ℝ} (hs : s ≤ 8 / 3) :
    weightedBall d (fun x => evalDensity x p) s = evalBall s (p ^ d) := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def]
    simp only [evalBall, evaluateKernel_single, Prod.snd_zero, Prod.fst_zero, Nat.cast_zero,
      sub_zero, one_mul]
    by_cases h : 0 < s
    · have he : quadraticBall 0 s = univ := by ext x; simp [quadraticBall, h]
      have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) univ = 1
        rw [Measure.pi_univ]
        simp
      simp [weightedBall, he, ballMoment, h, measureReal_def, hv]
    · have he : quadraticBall 0 s = ∅ := by ext x; simp [quadraticBall, h]
      simp [weightedBall, he, ballMoment, h]
  | succ d ih =>
    rw [weightedBall_succ hf hC hs, pow_succ']
    have he (t : ℝ) := ih ((sub_le_self s (sq_nonneg t)).trans hs)
    simp_rw [he]
    exact evalBall_mul p (p ^ d) hp s

open scoped Pointwise

private lemma norm_sq_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma weightedBall_eq_euclidean (d : ℕ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    weightedBall d f (r ^ 2) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, ∏ i, f (x i) := by
  rw [weightedBall, ← integral_indicator (measurableSet_quadraticBall d _),
    ← integral_indicator measurableSet_ball,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : WithLp.toLp 2 x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r ↔
      x ∈ quadraticBall d (r ^ 2) := by
    rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le (by decide : (2 : ℕ) ≠ 0),
      norm_sq_eq_sum]
    rfl
  by_cases hx : x ∈ quadraticBall d (r ^ 2)
  · rw [indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mp hx)]

private lemma volume_ball_real {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      (√Real.pi) ^ d * ballMoment d (r ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity), ballMoment, if_pos (sq_pos_of_pos hr),
    ← Real.rpow_natCast_mul hr.le,
    show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring,
    Real.rpow_natCast]
  ring

private lemma integral_cond_ball (length d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, condFn length d x) =
      fitProbability length d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) 1
  have hv : volume.real B ≠ 0 := (ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
    measure_ball_lt_top.ne).ne'
  have he (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ x, f (r • x) = f x) :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, f x) = r ^ d * ∫ x in B, f x := by
    have h := Measure.setIntegral_comp_smul_of_pos volume f B hr
    rw [show r • B = ball 0 r by
        simp [B, _root_.smul_ball hr.ne', Real.norm_of_nonneg hr.le],
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d by simp, smul_eq_mul] at h
    simp_rw [hf] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  have h₁ := he (condFn length d) (condFn_smul length d hr)
  have h₂ := he (fun _ => 1) (fun _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h₂
  rw [h₁, h₂, fitProbability_eq_div, ← Measure.real_def]
  change _ = (∫ x in B, condFn length d x) / volume.real B * (r ^ d * volume.real B)
  field_simp

private noncomputable def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

private lemma tent_le_one (t : ℝ) : tent t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

private lemma tent_prod_le_add {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hle : ∀ i ∈ s, a i ≤ b i + ε) :
    (∏ i ∈ s, a i) ≤ (∏ i ∈ s, b i) + s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ]
    have hmem (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have ha' := ha i (Finset.mem_insert_self _ _)
    have hbp : 0 ≤ ∏ j ∈ s, b j := Finset.prod_nonneg (fun j hj => (hb j (hmem j hj)).1)
    have hbp' : (∏ j ∈ s, b j) ≤ 1 :=
      Finset.prod_le_one (fun j hj => (hb j (hmem j hj)).1) (fun j hj => (hb j (hmem j hj)).2)
    calc
      _ ≤ a i * ((∏ j ∈ s, b j) + s.card * ε) :=
        mul_le_mul_of_nonneg_left (ih (fun j hj => ha j (hmem j hj))
          (fun j hj => hb j (hmem j hj)) (fun j hj => hle j (hmem j hj))) ha'.1
      _ = a i * (∏ j ∈ s, b j) + a i * (s.card * ε) := by ring
      _ ≤ (b i + ε) * (∏ j ∈ s, b j) + 1 * (s.card * ε) :=
        add_le_add (mul_le_mul_of_nonneg_right (hle _ (Finset.mem_insert_self _ _)) hbp)
          (mul_le_mul_of_nonneg_right ha'.2 (by positivity))
      _ = b i * (∏ j ∈ s, b j) + ε * (∏ j ∈ s, b j) + s.card * ε := by ring
      _ ≤ b i * (∏ j ∈ s, b j) + (s.card + 1) * ε := by
        linarith [mul_le_mul_of_nonneg_left hbp' hε]

private lemma annulus_comparison {d length : ℕ} {a b C ε : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ^ 2 ≤ 8 / 3) (hf : Measurable f)
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |f t| ≤ C) (hε : 0 ≤ ε)
    (ht : ∀ t, t ^ 2 ≤ b ^ 2 → tent t ≤ f t ∧ f t ≤ 1 ∧ f t ≤ tent t + ε) :
    let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) b) -
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) a)
    let W := weightedBall d f (b ^ 2) - weightedBall d f (a ^ 2)
    ((length : ℝ) / 10 ≤ a → W ≤ (fitProbability length d + d * ε) * V) ∧
    (b ≤ (length : ℝ) / 10 → fitProbability length d * V ≤ W) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A := ball (0 : E) b \ ball (0 : E) a
  let F : E → ℝ := fun x => ∏ i : Fin d, f (x i)
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hsub : ball (0 : E) a ⊆ ball (0 : E) b := ball_subset_ball hab.le
  have hb' : 0 < b := ha.trans hab
  have hi {r : ℝ} (hr : 0 < r) (hr3 : r ^ 2 ≤ 8 / 3) :
      IntegrableOn F (ball (0 : E) r) := by
    let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have hm := PiLp.volume_preserving_toLp (Fin d)
    rw [← integrable_indicator_iff measurableSet_ball]
    apply (hm.integrable_comp_emb e.measurableEmbedding).mp
    have he : (ball (0 : E) r).indicator F ∘ e =
        (quadraticBall d (r ^ 2)).indicator (fun x => ∏ i, f (x i)) := by
      ext x
      have hh : e x ∈ ball (0 : E) r ↔ x ∈ quadraticBall d (r ^ 2) := by
        rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le
          (by decide : (2 : ℕ) ≠ 0), norm_sq_eq_sum]
        rfl
      by_cases hx : x ∈ quadraticBall d (r ^ 2)
      · rw [Function.comp_apply, indicator_of_mem (hh.mpr hx), indicator_of_mem hx]
        rfl
      · rw [Function.comp_apply, indicator_of_notMem (mt hh.mp hx), indicator_of_notMem hx]
    change Integrable ((ball (0 : E) r).indicator F ∘ e) volume
    rw [he, integrable_indicator_iff (measurableSet_quadraticBall _ _)]
    exact integrableOn_weightedBall hf hC hr3
  have hc : IntegrableOn (condFn length d) (ball (0 : E) b) := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      (condFn_measurable length d).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (condFn_nonneg _ _ x)]
    exact condFn_le_one _ _ x
  have hv : volume.real A = volume.real (ball (0 : E) b) - volume.real (ball (0 : E) a) := by
    have h := setIntegral_sdiff (μ := (volume : Measure E)) (f := fun _ : E => (1 : ℝ))
      measurableSet_ball (integrableOn_const measure_ball_lt_top.ne) hsub
    simpa [A, setIntegral_const] using h
  have hw : (∫ x in A, F x) = weightedBall d f (b ^ 2) - weightedBall d f (a ^ 2) := by
    rw [setIntegral_sdiff measurableSet_ball (hi hb' hb) hsub,
      weightedBall_eq_euclidean d f hb', weightedBall_eq_euclidean d f ha]
  have hcond : (∫ x in A, condFn length d x) = fitProbability length d * volume.real A := by
    rw [setIntegral_sdiff measurableSet_ball hc hsub,
      integral_cond_ball length d hb', integral_cond_ball length d ha, hv, mul_sub]
  have hratio (x : E) (hx : x ∈ A) :
      0 < ‖x‖ ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
    have h₁ := mem_ball_zero_iff.mp hx.1
    have h₂ : a ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (mem_ball_zero_iff.mpr h)
    exact ⟨ha.trans_le h₂, h₂, h₁.le⟩
  have hcoord (x : E) (hx : x ∈ A) (i : Fin d) : (x i) ^ 2 ≤ b ^ 2 := by
    calc
      _ ≤ ∑ j : Fin d, (x j) ^ 2 := coord_sq_le_sum (fun j => x j) i
      _ = ‖x‖ ^ 2 := (norm_sq_eq_sum x).symm
      _ ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hratio x hx).2.2 _
  have hind₁ : IntegrableOn F A := (hi hb' hb).mono_set sdiff_subset
  have hind₂ : IntegrableOn (condFn length d) A := hc.mono_set sdiff_subset
  have hconst : IntegrableOn (fun _ : E => (d : ℝ) * ε) A :=
    integrableOn_const ((measure_mono (sdiff_subset : A ⊆ ball (0 : E) b)).trans_lt
      measure_ball_lt_top).ne
  dsimp only
  rw [← hv, ← hw, ← hcond]
  constructor
  · intro hl
    have h := setIntegral_mono_on hind₁ (hind₂.add hconst) hA (fun x hx => by
      have hr := hratio x hx
      have ht' (i : Fin d) := ht (x i) (hcoord x hx i)
      have htc : (∏ i : Fin d, tent (x i)) ≤ condFn length d x := by
        unfold condFn
        refine Finset.prod_le_prod (fun i _ => tent_nonneg (x i)) (fun i _ => ?_)
        apply max_le_max le_rfl
        have hh : (length : ℝ) * |x i| / (10 * ‖x‖) ≤ |x i| := by
          apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hr.1)).2
          nlinarith [mul_le_mul_of_nonneg_right (hl.trans hr.2.1) (abs_nonneg (x i))]
        linarith
      have hprod := tent_prod_le_add Finset.univ (fun i => f (x i)) (fun i => tent (x i)) hε
        (fun i _ => ⟨(tent_nonneg _).trans (ht' i).1, (ht' i).2.1⟩)
        (fun i _ => ⟨tent_nonneg _, tent_le_one _⟩) (fun i _ => (ht' i).2.2)
      rw [Finset.card_univ, Fintype.card_fin] at hprod
      exact hprod.trans (add_le_add_left htc _))
    change (∫ x in A, F x) ≤ ∫ x in A, condFn length d x + (d : ℝ) * ε at h
    rw [integral_add hind₂ hconst, hcond, setIntegral_const, smul_eq_mul, mul_comm
      (volume.real A) (d * ε), ← add_mul] at h
    exact h
  · intro hl
    refine setIntegral_mono_on hind₂ hind₁ hA fun x hx => ?_
    have hr := hratio x hx
    unfold condFn F
    refine Finset.prod_le_prod (fun _ _ => le_max_left _ _) fun i _ => ?_
    refine le_trans (max_le_max le_rfl ?_) (ht _ (hcoord x hx i)).1
    have hh : |x i| ≤ (length : ℝ) * |x i| / (10 * ‖x‖) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hr.1)).2
      nlinarith [mul_le_mul_of_nonneg_right (hr.2.2.trans hl) (abs_nonneg (x i))]
    linarith

private def invSqrtCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => invSqrtCoeff n * ((n : ℚ) + 1 / 2) / ((n : ℚ) + 1)

private lemma invSqrtCoeff_cast (n : ℕ) :
    (invSqrtCoeff n : ℝ) = Ring.multichoose (1 / 2 : ℝ) n := by
  induction n with
  | zero => simp [invSqrtCoeff]
  | succ n ih =>
    push_cast [invSqrtCoeff]
    rw [ih]
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) (n + 1)
    rw [ascPochhammer_succ_right] at h
    simp only [Polynomial.smeval_mul, Polynomial.smeval_add, Polynomial.smeval_X, nsmul_eq_mul] at h
    rw [← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul, Nat.factorial_succ]
      at h
    simp only [Nat.cast_mul, Nat.cast_succ] at h
    have H : (n.factorial : ℝ) ≠ 0 := by positivity
    apply (div_eq_iff (by positivity : (n : ℝ) + 1 ≠ 0)).2
    apply mul_left_cancel₀ H
    simpa [Polynomial.smeval_natCast, mul_assoc, mul_comm, mul_left_comm, add_comm] using h.symm

private lemma invSqrtCoeff_bounds (n : ℕ) : 0 ≤ (invSqrtCoeff n : ℝ) ∧ (invSqrtCoeff n : ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [invSqrtCoeff]
  | succ n ih =>
    push_cast [invSqrtCoeff]
    constructor
    · exact div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity)
    · apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_right ih.2 (by positivity : 0 ≤ (n : ℝ) + 1 / 2)
      linarith

private lemma inv_sqrt_series {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => (invSqrtCoeff n : ℝ) * z ^ n) (1 / √(1 - z)) := by
  have he : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_one] using hz
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum he
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    ← Ring.multichoose_eq, ← invSqrtCoeff_cast, Real.sqrt_eq_rpow] using h

private lemma inv_sqrt_truncation {z : ℝ} (hz : |z| ≤ 1 / 2) (N : ℕ) :
    |1 / √(1 - z) - ∑ j ∈ Finset.range N, (invSqrtCoeff j : ℝ) * z ^ j|
      ≤ 2 * (1 / 2 : ℝ) ^ N := by
  let f : ℕ → ℝ := fun n => (invSqrtCoeff n : ℝ) * z ^ n
  have hf : HasSum f (1 / √(1 - z)) := inv_sqrt_series (hz.trans_lt (by norm_num))
  have hs : ∑ j ∈ Finset.range N, f j + ∑' j, f (j + N) = 1 / √(1 - z) :=
    (hf.summable.sum_add_tsum_nat_add N).trans hf.tsum_eq
  have he : 1 / √(1 - z) - ∑ j ∈ Finset.range N, f j = ∑' j, f (j + N) := by linarith
  change |1 / √(1 - z) - ∑ j ∈ Finset.range N, f j| ≤ _
  rw [he, ← Real.norm_eq_abs]
  have hsum : Summable (fun j => f (j + N)) := (summable_nat_add_iff N).2 hf.summable
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  have hgeom : Summable (fun j => (1 / 2 : ℝ) ^ (j + N)) :=
    (summable_nat_add_iff N).2 (summable_geometric_of_abs_lt_one (by norm_num))
  calc
    _ ≤ ∑' j, (1 / 2 : ℝ) ^ (j + N) := hsum.norm.tsum_mono hgeom fun j => by
      change ‖f (j + N)‖ ≤ _
      rw [Real.norm_eq_abs, show f (j + N) = (invSqrtCoeff (j + N) : ℝ) * z ^ (j + N) by rfl,
        abs_mul, abs_of_nonneg (invSqrtCoeff_bounds _).1, abs_pow]
      exact (mul_le_of_le_one_left (by positivity) (invSqrtCoeff_bounds _).2).trans
        (pow_le_pow_left₀ (abs_nonneg z) hz _)
    _ = _ := by
      simp only [pow_add, tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private noncomputable def capPolynomial (sharp : Bool) : Polynomial ℚ :=
  if sharp then
    Polynomial.C (1 + 1 / 2 ^ 35) -
      Polynomial.C (3 / 4) * ∑ j ∈ Finset.range 36, Polynomial.C (invSqrtCoeff j) *
        (Polynomial.C (7 / 16) - Polynomial.C (9 / 16) * Polynomial.X) ^ j
  else Polynomial.C (1 / 2) * Polynomial.X

private lemma capPolynomial_degree (sharp : Bool) : (capPolynomial sharp).natDegree < 36 := by
  cases sharp
  · norm_num [capPolynomial, Polynomial.natDegree_mul]
  · have hbase : (Polynomial.C (7 / 16 : ℚ) - Polynomial.C (9 / 16) * Polynomial.X).natDegree ≤ 1 := by
      calc
        _ ≤ max (Polynomial.C (7 / 16 : ℚ)).natDegree
          (Polynomial.C (9 / 16 : ℚ) * Polynomial.X).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by norm_num [Polynomial.natDegree_mul]
    have hp : (∑ j ∈ Finset.range 36, Polynomial.C (invSqrtCoeff j) *
        (Polynomial.C (7 / 16) - Polynomial.C (9 / 16) * Polynomial.X) ^ j).natDegree ≤ 35 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j hj
      refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
      exact (Nat.mul_le_mul_left _ hbase).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_right]
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans ?_) (by decide : 35 < 36)
    simpa using hp

private noncomputable def capCoeff (sharp : Bool) (j : ℕ) : ℚ := (capPolynomial sharp).coeff j

private noncomputable def capValue (sharp : Bool) (y : ℝ) : ℝ :=
  (capPolynomial sharp).eval₂ (Rat.castHom ℝ) y

private lemma capValue_sum (sharp : Bool) (y : ℝ) :
    capValue sharp y = ∑ j ∈ Finset.range 36, (capCoeff sharp j : ℝ) * y ^ j := by
  unfold capValue capCoeff
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow' (capPolynomial sharp) (capPolynomial_degree sharp)]
  simp [Polynomial.eval₂_finsetSum]

private lemma capValue_sharp {t : ℝ} (h₁ : 1 ≤ t) (h₂ : t ≤ 8 / 3) :
    1 - 1 / √t ≤ capValue true (t - 1) ∧
      capValue true (t - 1) ≤ 1 - 1 / √t + 1 / 2 ^ 34 := by
  let z : ℝ := 1 - (9 / 16) * t
  have hz : |z| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hroot : √(1 - z) = (3 / 4) * √t := by
    rw [show 1 - z = (9 / 16) * t by dsimp [z]; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 16)]
    norm_num
  have hpos : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have he : 1 / √t = (3 / 4) * (1 / √(1 - z)) := by rw [hroot]; field_simp
  have hpoly : capValue true (t - 1) = 1 + 1 / 2 ^ 35 -
      (3 / 4) * ∑ j ∈ Finset.range 36, (invSqrtCoeff j : ℝ) * z ^ j := by
    simp only [capValue, capPolynomial, if_true, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Rat.coe_castHom, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    rw [show (7 : ℝ) / 16 - 9 / 16 * (t - 1) = z by dsimp [z]; ring]
  rw [hpoly, he]
  have h := abs_le.mp (inv_sqrt_truncation hz 36)
  constructor <;> linarith

private lemma capValue_coarse {t : ℝ} (ht : 1 ≤ t) :
    1 - 1 / √t ≤ capValue false (t - 1) := by
  have hs : 1 ≤ √t := by simpa using Real.sqrt_le_sqrt ht
  have he := Real.sq_sqrt (by linarith : 0 ≤ t)
  have hprod : 0 ≤ (√t - 1) ^ 2 * (√t + 2) := by positivity
  have hp : 0 < √t := by linarith
  change 1 - 1 / √t ≤ capValue false (t - 1)
  have hr : capValue false (t - 1) = (t - 1) / 2 := by simp [capValue, capPolynomial]; ring
  rw [hr]
  apply (le_of_mul_le_mul_right · hp)
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith [congrArg (fun z : ℝ => z * √t) he]

private def capDegree (sharp : Bool) : ℕ := if sharp then 36 else 2

private lemma capPolynomial_degree' (sharp : Bool) :
    (capPolynomial sharp).natDegree < capDegree sharp := by
  cases sharp
  · norm_num [capDegree, capPolynomial, Polynomial.natDegree_mul]
  · exact capPolynomial_degree true

private lemma capValue_sum' (sharp : Bool) (y : ℝ) :
    capValue sharp y = ∑ j ∈ Finset.range (capDegree sharp), (capCoeff sharp j : ℝ) * y ^ j := by
  unfold capValue capCoeff
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow' (capPolynomial sharp) (capPolynomial_degree' sharp)]
  simp [Polynomial.eval₂_finsetSum]

private noncomputable def baseKernel : Kernel :=
  .single (0, 1) √Real.pi + .single (0, 2) (-1)

private noncomputable def capKernel (sharp : Bool) : Kernel :=
  ∑ j ∈ Finset.range (capDegree sharp),
    .single (1, 2*j+2) ((capCoeff sharp j : ℝ) * j.factorial)

private noncomputable def polynomialKernel (sharp : Bool) : Kernel := baseKernel + capKernel sharp

private noncomputable def tentApprox (sharp : Bool) (x : ℝ) : ℝ :=
  1 - |x| + if 1 < x ^ 2 then |x| * capValue sharp (x ^ 2 - 1) else 0

private lemma densityTerm_one (x : ℝ) : densityTerm x (0, 1) = (√Real.pi)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, densityTerm]
  · have hs : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    simp only [densityTerm, hx, false_and, if_false, momentDensity, Nat.cast_zero,
      Nat.cast_one, sub_zero, if_pos hs, Real.Gamma_one_half_eq]
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
    have hn : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp

private lemma densityTerm_two (x : ℝ) : densityTerm x (0, 2) = |x| := by
  by_cases hx : x = 0
  · simp [hx, densityTerm, momentDensity]
  · have hs : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    norm_num [densityTerm, hx, momentDensity, hs]

private lemma densityTerm_cap (x : ℝ) (j : ℕ) :
    densityTerm x (1, 2*j+2) =
      if 1 < x ^ 2 then |x| * (x ^ 2 - 1) ^ j / (j.factorial : ℝ) else 0 := by
  have hn : (↑(2*j+2) : ℝ) / 2 = (j : ℝ) + 1 := by push_cast; ring
  simp only [densityTerm, Prod.mk.injEq, one_ne_zero, false_and, and_false, if_false, momentDensity,
    Prod.fst, Prod.snd, Nat.cast_one, hn, add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial, sub_pos]
  split <;> rename_i h
  · ring
  · simp

private lemma evalDensity_polynomialKernel (sharp : Bool) (x : ℝ) :
    evalDensity x (polynomialKernel sharp) = tentApprox sharp x := by
  simp only [evalDensity, polynomialKernel, baseKernel, capKernel, map_add, map_sum,
    evaluateKernel_single, densityTerm_one, densityTerm_two]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', neg_one_mul, ← sub_eq_add_neg, tentApprox]
  congr 1
  by_cases hx : 1 < x ^ 2
  · rw [if_pos hx, capValue_sum', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    rw [densityTerm_cap, if_pos hx]
    field_simp
    <;> ring
  · simp [densityTerm_cap, hx]

private lemma tentApprox_measurable (sharp : Bool) : Measurable (tentApprox sharp) := by
  unfold tentApprox
  simp_rw [capValue_sum']
  apply Measurable.add (by fun_prop)
  apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

private lemma tentApprox_bounds (sharp : Bool) {x : ℝ} (hx : x ^ 2 ≤ 8 / 3) :
    tent x ≤ tentApprox sharp x ∧ tentApprox sharp x ≤ 1 ∧
      tentApprox sharp x ≤ tent x + (if sharp then 1 / 2 ^ 33 else 1) := by
  by_cases ht : 1 < x ^ 2
  · have ha : 1 < |x| := by nlinarith [sq_abs x, abs_nonneg x]
    have h2 : |x| ≤ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hroot : √(x ^ 2) = |x| := Real.sqrt_sq_eq_abs _
    have hid : |x| * (1 - 1 / |x|) = |x| - 1 := by
      field_simp [ha.ne']
    have htent : tent x = 0 := max_eq_left (by linarith)
    rw [tentApprox, if_pos ht, htent]
    cases sharp
    · have h := capValue_coarse ht.le
      rw [hroot] at h
      have hl := mul_le_mul_of_nonneg_left h (abs_nonneg x)
      rw [hid] at hl
      have hp : capValue false (x ^ 2 - 1) ≤ 1 := by
        simp [capValue, capPolynomial]
        linarith
      have hu := mul_le_mul_of_nonneg_left hp (abs_nonneg x)
      norm_num at hu ⊢
      constructor <;> linarith
    · obtain ⟨hl, hu⟩ := capValue_sharp ht.le hx
      rw [hroot] at hl hu
      have hl' := mul_le_mul_of_nonneg_left hl (abs_nonneg x)
      have hu' := mul_le_mul_of_nonneg_left hu (abs_nonneg x)
      rw [hid] at hl'
      rw [mul_add, hid] at hu'
      norm_num at hu'
      refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · have ha : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, le_of_not_gt ht]
    have he : tentApprox sharp x = tent x := by
      simp [tentApprox, tent, ht, max_eq_right (sub_nonneg.mpr ha)]
    rw [he]
    refine ⟨le_rfl, tent_le_one x, le_add_of_nonneg_right ?_⟩
    cases sharp <;> norm_num

private lemma support_baseKernel {m : ℕ × ℕ} (hm : m ∈ baseKernel.coeff.support) : m.2 > 0 := by
  by_contra hn
  have he : m ≠ (0, 1) ∧ m ≠ (0, 2) := by
    constructor <;> rintro rfl <;> simp at hn
  simpa [baseKernel, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he.1, he.2,
    Ne.symm he.1, Ne.symm he.2] using hm

private lemma support_capKernel {sharp : Bool} {m : ℕ × ℕ} (hm : m ∈ (capKernel sharp).coeff.support) :
    m.1 = 1 ∧ 0 < m.2 := by
  by_contra hn
  have h : ∀ j : ℕ, (1, 2*j+2) ≠ m := by
    intro j he
    subst m
    exact hn ⟨rfl, by omega⟩
  have hz : (capKernel sharp).coeff m = 0 := by
    simp [capKernel, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply, fun j => (h j).symm]
  exact (Finsupp.mem_support_iff.mp hm) hz

private lemma weightedBall_tentApprox (sharp : Bool) (d : ℕ) {s : ℝ} (hs : s ≤ 8 / 3) :
    weightedBall d (tentApprox sharp) s = evalBall s ((polynomialKernel sharp) ^ d) := by
  rw [show tentApprox sharp = fun x => evalDensity x (polynomialKernel sharp) from
    (funext (evalDensity_polynomialKernel sharp)).symm]
  refine weightedBall_eq_evalBall _ ?_ ?_ (C := 1) ?_ _ hs
  · intro m hm
    have hh := Finsupp.support_add (g₁ := baseKernel.coeff) (g₂ := (capKernel sharp).coeff)
      (by simpa only [polynomialKernel, AddMonoidAlgebra.coeff_add] using hm : m ∈ _)
    rcases Finset.mem_union.mp hh with h | h
    · exact support_baseKernel h
    · exact (support_capKernel h).2
  · simpa only [evalDensity_polynomialKernel] using tentApprox_measurable sharp
  · intro x hx
    obtain ⟨hl, hu, _⟩ := tentApprox_bounds sharp hx
    rw [evalDensity_polynomialKernel, abs_of_nonneg ((tent_nonneg _).trans hl)]
    exact hu

private lemma integral_cond_radial {d : ℕ} (hd : 0 < d) (length : ℕ) (g : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), condFn length d x * g ‖x‖) =
      fitProbability length d * ∫ x : EuclideanSpace ℝ (Fin d), g ‖x‖ := by
  have h := integral_radial_factor hd (fun _ => (1 : ℝ)) g (fun _ _ _ => rfl)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  have hV : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ ≠ 0 := by
    have hg := integral_radial_factor hd (fun _ => (1 : ℝ)) (fun r => Real.exp (-r ^ 2))
      (fun _ _ _ => rfl)
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, integral_gaussian_euclidean] at hg
    intro hz
    rw [hz, zero_mul] at hg
    have hh : 0 < (√Real.pi) ^ d := by positivity
    exact hh.ne' hg
  rw [integral_radial_factor hd (condFn length d) g (fun r hr x => condFn_smul length d hr x),
    fitProbability_eq_toSphere length d hd, h]
  field_simp

private lemma integral_gaussian_prod (d : ℕ) (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f (x i)) * Real.exp (- ‖x‖ ^ 2)) =
      (∫ t : ℝ, f t * Real.exp (-t ^ 2)) ^ d := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have h (x : Fin d → ℝ) :
      (∏ i : Fin d, f ((WithLp.toLp 2 x) i)) * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2) =
        ∏ i : Fin d, f (x i) * Real.exp (-(x i) ^ 2) := by
    rw [norm_sq_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  simp_rw [h]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun x : ℝ => f x * Real.exp (-x ^ 2)))

private lemma integrable_gaussian_prod (d : ℕ) {f : ℝ → ℝ}
    (hf : Integrable fun t : ℝ => f t * Real.exp (-t ^ 2)) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => (∏ i : Fin d, f (x i)) * Real.exp (- ‖x‖ ^ 2) := by
  apply ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp
  convert Integrable.fintype_prod (ι := Fin d) (μ := fun _ => volume) (fun _ => hf) using 1
  ext x
  simp only [Function.comp_apply, norm_sq_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
    Finset.prod_mul_distrib]
  rfl

private lemma integrable_gaussian_euclidean (d : ℕ) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => Real.exp (- ‖x‖ ^ 2) := by
  have h : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  simpa using integrable_gaussian_prod d (f := fun _ => 1) (by simpa using h)

private lemma gaussian_ball_lower {d : ℕ} (hd : 81 ≤ d) :
    (√Real.pi) ^ d / 2 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ((4 / 5 : ℝ) * √(d : ℝ)),
        Real.exp (- ‖x‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (4 / 5) * √(d : ℝ)
  let a : ℝ := √3 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hasq : a ^ 2 = 3 / 4 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : R ^ 2 / 4 = (4 / 25) * d := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hg := integrable_gaussian_euclidean d
  have hscale : Integrable (fun x : E => Real.exp (- ‖a • x‖ ^ 2)) := by
    exact (integrable_comp_smul_iff volume (fun x : E => Real.exp (-‖x‖ ^ 2)) ha.ne').2 hg
  have hA := integral_mono_of_nonneg (μ := volume) (f := fun x : E =>
      (ball (0 : E) R)ᶜ.indicator (fun x => Real.exp (- ‖x‖ ^ 2)) x)
      (g := fun x => Real.exp (- R ^ 2 / 4) * Real.exp (- ‖a • x‖ ^ 2))
      (Filter.Eventually.of_forall fun x => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x)
      (hscale.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  · rw [integral_indicator measurableSet_ball.compl, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun x : E => Real.exp (-‖x‖ ^ 2)) a (hR := ha.le),
      show Module.finrank ℝ E = d by simp [E], smul_eq_mul, integral_gaussian_euclidean] at hA
    have hsplit := integral_add_compl (s := ball (0 : E) R) measurableSet_ball hg
    rw [integral_gaussian_euclidean] at hsplit
    have hratio : Real.exp (-(4 / 25 : ℝ)) * a⁻¹ ≤ 99 / 100 := by
      have ha' : a⁻¹ ≤ 29 / 25 := by
        rw [← one_div]
        apply (div_le_iff₀ ha).2
        nlinarith [sq_nonneg (a - 25 / 29)]
      have h_exp : (733 / 625 : ℝ) ≤ Real.exp (4 / 25) := by
        have h := Real.sum_le_exp_of_nonneg (x := (4 / 25 : ℝ)) (by norm_num) 3
        norm_num [Finset.sum_range_succ] at h ⊢
        exact h
      rw [Real.exp_neg, mul_comm, div_eq_mul_inv]
      rw [← div_eq_mul_inv a⁻¹]
      apply (div_le_iff₀ (Real.exp_pos _)).2
      linarith
    have hh : Real.exp (-R ^ 2 / 4) * (a ^ d)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [neg_div, hR', ← inv_pow]
      rw [show -(4 / 25 * (d : ℝ)) = d * (-(4 / 25 : ℝ)) by ring, Real.exp_nat_mul, ← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) hratio _).trans ?_
      refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num) hd).trans ?_
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (√Real.pi) ^ d)
    change (√Real.pi) ^ d / 2 ≤ ∫ x in ball (0 : E) R, Real.exp (- ‖x‖ ^ 2)
    linarith [hA, hsplit]
  · dsimp only
    by_cases hx : x ∈ (ball (0 : E) R)ᶜ
    · rw [indicator_of_mem hx, ← Real.exp_add, norm_smul, Real.norm_of_nonneg ha.le]
      simp only [mul_pow, hasq]
      apply Real.exp_le_exp.mpr
      have hx' : R ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
      have := pow_le_pow_left₀ hR hx' 2
      linarith
    · rw [indicator_of_notMem hx]
      positivity

private lemma gaussian_tent_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) :
    (∫ x : ℝ, tent (c * x) * Real.exp (-x ^ 2)) ≤ √Real.pi * (1 - c / 2) := by
  let A := Iio ((1 / c) ^ 2)
  have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have ht : Integrable (fun x : ℝ => tent (c * x) * Real.exp (-x ^ 2)) :=
    hg.bdd_mul (by unfold tent; fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _)]
      exact tent_le_one _)
  let F : ℝ → ℝ := fun x => c * (|x| * A.indicator (fun y => Real.exp (-y)) (x ^ 2))
  have hi : Integrable F := by
    have h : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2)) := by
      simpa [Real.rpow_one, Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := 1) (by norm_num) (by norm_num)).norm
    have hm : Measurable (A.indicator (fun y : ℝ => Real.exp (-y))) :=
      (show Measurable (fun y : ℝ => Real.exp (-y)) by fun_prop).indicator measurableSet_Iio
    apply (h.const_mul c).mono' ((measurable_const.mul
      (measurable_id.abs.mul (hm.comp (measurable_id.pow_const 2)))).aestronglyMeasurable)
    filter_upwards with x
    by_cases hx : x ^ 2 ∈ A
    · simp [F, hx, Real.norm_of_nonneg (by positivity : 0 ≤ c * (|x| * Real.exp (-x ^ 2)))]
    · simp [F, hx]
      positivity
  have hpos : (0 : ℝ) < 1 / c := by positivity
  have hle : (∫ x : ℝ, F x) ≤ ∫ x : ℝ, Real.exp (-x ^ 2) - tent (c * x) * Real.exp (-x ^ 2) := by
    refine integral_mono hi (hg.sub ht) fun x => ?_
    by_cases hx : x ^ 2 ∈ A
    · have hxx : |x| < 1 / c := by
        have hxx := (pow_lt_pow_iff_left₀ (abs_nonneg x) hpos.le (by decide : (2 : ℕ) ≠ 0)).mp
        apply hxx
        rwa [sq_abs]
      have hcx : |c * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos hc]
        exact ((lt_div_iff₀' hc).mp hxx).le
      have hcx' : c * |x| ≤ 1 := by simpa [abs_mul, abs_of_pos hc] using hcx
      simp only [F, indicator_of_mem hx, tent, abs_mul, abs_of_pos hc,
        max_eq_right (sub_nonneg.mpr hcx')]
      exact le_of_eq (by ring)
    · simp only [F, indicator_of_notMem hx, mul_zero, ge_iff_le]
      exact sub_nonneg.mpr (mul_le_of_le_one_left (Real.exp_nonneg _) (tent_le_one _))
  have hF : (∫ x : ℝ, F x) = c * (1 - Real.exp (- ((1 / c) ^ 2))) := by
    rw [show F = _ from rfl, integral_const_mul, integral_sq_abs]
    congr 1
    have he := integral_inter_add_sdiff (μ := (volume : Measure ℝ))
      (s := Ioi 0) (t := A) (f := fun y => Real.exp (-y)) measurableSet_Iio
      (integrableOn_exp_neg_Ioi 0)
    have hneg : Ioi (0 : ℝ) \ A = Ici ((1 / c) ^ 2) := by
      ext x
      simp only [A, mem_sdiff, mem_Ioi, mem_Iio, not_lt, mem_Ici]
      exact ⟨And.right, fun hh => ⟨(sq_pos_of_pos hpos).trans_le hh, hh⟩⟩
    rw [hneg, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi, integral_exp_neg_Ioi_zero] at he
    rw [setIntegral_indicator (t := A) measurableSet_Iio]
    linarith
  have hsmall : Real.exp (-((1 / c) ^ 2)) ≤ 1 / 10 := by
    have h4 : 4 ≤ 1 / c := (le_div_iff₀ hc).2 (by linarith)
    have he := Real.add_one_le_exp ((1 / c) ^ 2)
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    nlinarith
  have hsqrt : √Real.pi ≤ 9 / 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have hsub : √Real.pi * (c / 2) ≤ c * (1 - Real.exp (-((1 / c) ^ 2))) := by
    have hprod := mul_le_mul_of_nonneg_left (show √Real.pi / 2 ≤
      1 - Real.exp (-((1 / c) ^ 2)) by linarith) hc.le
    linarith
  rw [hF, integral_sub hg ht, show (∫ x : ℝ, Real.exp (-x ^ 2)) = √Real.pi by
    simpa using integral_gaussian 1] at hle
  linarith

private lemma fitProbability_tail {length d : ℕ} (hl : 1 ≤ length) (hl' : length ≤ 16) (hd : 81 ≤ d) :
    fitProbability length d ≤ 2 * Real.exp (-((9 : ℝ) / 16 * length)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (4 / 5) * √(d : ℝ)
  let c : ℝ := ((length : ℝ) / 10) / R
  let W : ℝ → ℝ := fun r => if r < R then Real.exp (-r ^ 2) else 0
  have hd0 : 0 < d := by omega
  have h9 : (9 : ℝ) ≤ √(d : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (81 : ℝ) ≤ d by exact_mod_cast hd)
    have hs : √(81 : ℝ) = 9 := by norm_num
    rwa [hs] at h
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c ≤ 1 / 4 := by
    apply (div_le_iff₀ hR).2
    have h16 : (length : ℝ) ≤ 16 := by exact_mod_cast hl'
    dsimp [R]
    linarith
  have htw : Integrable (fun x : ℝ => tent (c * x) * Real.exp (-x ^ 2)) := by
    have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    exact hg.bdd_mul (by unfold tent; fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (tent_nonneg _)]
      exact tent_le_one _)
  have hi : Integrable (fun x : E => condFn length d x * W ‖x‖) := by
    apply (integrable_gaussian_euclidean d).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((condFn_measurable length d).mul (show Measurable (fun x : E => W ‖x‖) by
        apply Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        · fun_prop
        · exact measurable_const)).aestronglyMeasurable
    · by_cases hx : ‖x‖ < R
      · dsimp only [W]
        rw [if_pos hx, Real.norm_of_nonneg (mul_nonneg (condFn_nonneg _ _ _) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (condFn_le_one _ _ _)
      · simpa [W, hx] using Real.exp_nonneg (-‖x‖ ^ 2)
  have h := integral_mono hi (integrable_gaussian_prod d htw) (g := fun x : E =>
    (∏ i, tent (c * x i)) * Real.exp (- ‖x‖ ^ 2)) fun x => ?_
  · rw [integral_cond_radial hd0, integral_gaussian_prod d (fun x => tent (c * x))] at h
    have hW : (fun x : E => W ‖x‖) = (ball (0 : E) R).indicator (fun x => Real.exp (- ‖x‖ ^ 2)) := by
      ext x
      simp [W, indicator, mem_ball_zero_iff]
    rw [hW, integral_indicator measurableSet_ball] at h
    have hp := mul_le_mul_of_nonneg_left (gaussian_ball_lower hd) (fitProbability_nonneg length d)
    have hnon : 0 ≤ ∫ t : ℝ, tent (c * t) * Real.exp (-t ^ 2) :=
      integral_nonneg fun x => mul_nonneg (tent_nonneg _) (Real.exp_nonneg _)
    have hb := pow_le_pow_left₀ hnon (gaussian_tent_bound hc hc') d
    have he := pow_le_pow_left₀ (show 0 ≤ 1 - c / 2 by linarith)
      (show 1 - c / 2 ≤ Real.exp (-c / 2) by linarith [Real.add_one_le_exp (-c / 2)]) d
    have hgpos : 0 < (√Real.pi) ^ d := by positivity
    have hh := hp.trans (h.trans hb)
    rw [mul_pow] at hh
    have h' : fitProbability length d ≤ 2 * ((1 - c / 2) ^ d) := by
      exact le_of_mul_le_mul_right (show fitProbability length d * (√Real.pi)^d ≤
        (2 * (1 - c / 2)^d) * (√Real.pi)^d by linarith) hgpos
    apply h'.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply he.trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have heq : (d : ℝ) * (c / 2) = (5 / 8) * ((length : ℝ) / 10) * √(d : ℝ) := by
      dsimp [c, R]
      have hsq := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
      field_simp
      nlinarith
    linarith [mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ (5 / 8) * (length / 10 : ℝ) by positivity)]
  · dsimp only [W]
    by_cases h : ‖x‖ < R
    · rw [if_pos h]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      by_cases hx : x = 0
      · simp [hx, condFn, tent]
      · unfold condFn
        refine Finset.prod_le_prod (fun _ _ => le_max_left _ _) fun i _ => ?_
        apply max_le_max le_rfl
        have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hscale : c ≤ ((length : ℝ) / 10) / ‖x‖ :=
          div_le_div_of_nonneg_left (by positivity) hn h.le
        have hh := mul_le_mul_of_nonneg_right hscale (abs_nonneg (x i))
        rw [abs_mul, abs_of_pos hc]
        have he : (length : ℝ) * |x i| / (10 * ‖x‖) = ((length : ℝ) / 10 / ‖x‖) * |x i| := by
          ring
        rw [he]
        linarith
    · rw [if_neg h, mul_zero]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => tent_nonneg _) (Real.exp_nonneg _)

private def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  by_cases hk : k ≤ n
  · rw [fastChoose, if_pos hk, Nat.choose_eq_factorial_div_factorial hk]
  · simp [fastChoose, hk, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private lemma add_pow_rev {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    (x + y) ^ n = ∑ i ∈ Finset.range (n + 1), x ^ (n-i) * y ^ i * (n.choose i : R) := by
  rw [add_comm x y, add_pow]
  simp_rw [mul_comm (y ^ _) (x ^ _)]

private def capRationalCoeff (sharp : Bool) (j : ℕ) : ℚ :=
  if sharp then
    (if j = 0 then 1 + 1 / 2 ^ 35 else 0) -
      (3 / 4) * ∑ k ∈ Finset.range 36, invSqrtCoeff k *
        ((fastChoose k j : ℚ) * (7 / 16) ^ (k-j) * (-(9 / 16)) ^ j)
  else if j = 1 then 1 / 2 else 0

private lemma coeff_binomial (a b : ℚ) (k j : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff j =
      (fastChoose k j : ℚ) * a ^ (k-j) * b ^ j := by
  have he (i : ℕ) :
      Polynomial.C a ^ (k-i) * (Polynomial.C b * Polynomial.X) ^ i *
          (k.choose i : Polynomial ℚ) =
      Polynomial.C (a ^ (k-i) * b ^ i * k.choose i) * Polynomial.X ^ i := by
    rw [mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, ← Polynomial.C_eq_natCast]
    rw [mul_comm _ (Polynomial.C (k.choose i : ℚ)), ← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [add_pow_rev]
  simp_rw [he, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : j ≤ k
  · rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr (by omega : j < k + 1), fastChoose_eq]
    ring
  · rw [Finset.sum_ite_eq]
    simp [fastChoose, hk, show j ∉ Finset.range (k+1) by simp; omega]

private lemma capRationalCoeff_eq (sharp : Bool) (j : ℕ) :
    capRationalCoeff sharp j = capCoeff sharp j := by
  cases sharp
  · simp [capRationalCoeff, capCoeff, capPolynomial, Polynomial.coeff_X, eq_comm (a := j)]
  · simp only [capRationalCoeff, capCoeff, capPolynomial, if_true, Polynomial.coeff_sub,
      Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg, coeff_binomial]

private def capBasis (sharp : Bool) (j : ℕ) : ℚ :=
  if j < capDegree sharp then capRationalCoeff sharp j * j.factorial else 0

private def capTerms (sharp : Bool) (b : ℕ) : ℕ := if b = 0 then 1 else b * (capDegree sharp - 1) + 1

private def capPowerCoeff (sharp : Bool) (b j : ℕ) : ℚ :=
  if b = 0 then if j = 0 then 1 else 0
  else if b = 1 then capBasis sharp j
  else ∑ i ∈ Finset.range (j+1), capBasis sharp i * capBasis sharp (j-i)

private def sharpCapBasis : Array ℚ := #[
  23957341282548080320351457276602322965961427034802853 / 822752278660603021077484591278675252491367932816789931674304512,
  411376139329729703236844465579086272095773823787207119644458591 / 822752278660603021077484591278675252491367932816789931674304512,
  -308532104484567720770766050549309941694363006047763368217932257 / 411376139330301510538742295639337626245683966408394965837152256,
  771330260654955825212430357471638098878048556755345094299691215 / 411376139330301510538742295639337626245683966408394965837152256,
  -84364246521324844345993604438700969112625352707049763015785825 / 12855504354071922204335696738729300820177623950262342682411008,
  379639078990311324907628622544051359546467236015575544729042545 / 12855504354071922204335696738729300820177623950262342682411008,
  -1044006862278607398698365520353374281078729793660304141796564625 / 6427752177035961102167848369364650410088811975131171341205504,
  6786021271227782220774295633218778745298189594037302110786007075 / 6427752177035961102167848369364650410088811975131171341205504,
  -12723572381223295511463020561949559600032762242356722684769333275 / 1606938044258990275541962092341162602522202993782792835301376,
  108142535156561350357839459764487836893830122187356266994179853175 / 1606938044258990275541962092341162602522202993782792835301376,
  -513541134109930075487460273314440726055196600385639566379114762725 / 803469022129495137770981046170581301261101496891396417650688,
  5387638701755079612807924930851756079211539115333953699649554676275 / 803469022129495137770981046170581301261101496891396417650688,
  -7726476679490482470958860190532951194530771987918738922719291547575 / 100433627766186892221372630771322662657637687111424552206336,
  96017693618629887165593339542468632134986629003163519900588322529375 / 100433627766186892221372630771322662657637687111424552206336,
  -639791158416806256201452937789305812346435437551004591963658025946875 / 50216813883093446110686315385661331328818843555712276103168,
  9041400632076375647931379509912537707049683411971118706568469387225625 / 50216813883093446110686315385661331328818843555712276103168,
  -33445322085766578933553701006692406753995517801888561818846957949721875 / 12554203470773361527671578846415332832204710888928069025792,
  510959390781536008633283062759087306448360190086887817091109810936134375 / 12554203470773361527671578846415332832204710888928069025792,
  -3971471780670744005203343680672107056156811593748071224597431261043940625 / 6277101735386680763835789423207666416102355444464034512896,
  61914155376099226468442277350701849997022858589914183034786150798905459375 / 6277101735386680763835789423207666416102355444464034512896,
  -59668724162430224606124776829337379925770199514966432029888941713377290625 / 392318858461667547739736838950479151006397215279002157056,
  898403418313325047007036237626617436311631525431844297998300182484008990625 / 392318858461667547739736838950479151006397215279002157056,
  -6525784414923475308789894711943434223028698096651567602556932564815208215625 / 196159429230833773869868419475239575503198607639501078528,
  90453207360772353410129223852958612106361572743326616240884683564360193046875 / 196159429230833773869868419475239575503198607639501078528,
  -295837514277548883377213524479169954136347678136113955645639765946119954109375 / 49039857307708443467467104868809893875799651909875269632,
  3613432167166407809314883936746537542803251161914730371159283265764854955046875 / 49039857307708443467467104868809893875799651909875269632,
  -20369538250605953603817777773066960312156493150870948469871560996245235809515625 / 24519928653854221733733552434404946937899825954937634816,
  209342053745498179523281208437613676518911879252541886077762501000055914943609375 / 24519928653854221733733552434404946937899825954937634816,
  -241639961508358440875402687817841253890687257629030624137298899019194536999140625 / 3064991081731777716716694054300618367237478244367204352,
  1970441606786931037951390093462073641841557190182528235575776012313925406674765625 / 3064991081731777716716694054300618367237478244367204352,
  -6940675867201452438293864586506776793969335120090490989225104437831364708349453125 / 1532495540865888858358347027150309183618739122183602176,
  41024864952942565073618081064003019522856691806260371425944263330264067581003984375 / 1532495540865888858358347027150309183618739122183602176,
  -48786572045437769838831120625437519056983543651354633245598074045055781448104765625 / 383123885216472214589586756787577295904684780545900544,
  174958931401947879165896329022561462397898803579590080137127693820333607480139453125 / 383123885216472214589586756787577295904684780545900544,
  -210110256552694812021970120755599960324819827285651091631898711391485009667466796875 / 191561942608236107294793378393788647952342390272950272,
  253356251105288307311929019396558398760607985911435588161959417037111050492226953125 / 191561942608236107294793378393788647952342390272950272
]

private def sharpCapSquare : Array ℚ := #[
  573954201328482498093515896360764805412425335026158179644478770307079626215208423162088096313700576939609 / 676921312041214565326761275425557544784286395355423968547480366360991530225982818124993751490268451683933401113623918903558144,
  9855478565419384395486446917482630896487135263704824522636619274858572180947697688410499650283327870308861607160123 / 338460656020607282663380637712778772392143197677711984273740183180495765112991409062496875745134225841966700556811959451779072,
  169230327980266749876061146929900405061643433692792945315081662140633170354231610664447880371140420168893875111448304296388397 / 676921312041214565326761275425557544784286395355423968547480366360991530225982818124993751490268451683933401113623918903558144,
  -31730686495914807752343975378854786798764591128927165090128132837929752762758851455511867388213762862437558042833322494658373 / 42307582002575910332922579714097346549017899709713998034217522897561970639123926132812109468141778230245837569601494931472384,
  206249462104714736069391969932706269624692539482298673076837850063872582249517880791692624524069854273765278535631076946206457 / 84615164005151820665845159428194693098035799419427996068435045795123941278247852265624218936283556460491675139202989862944768,
  -793267156929448495091646470685727013173124307450955026948402028605473373831248790851147963632046987807110902664044237094289295 / 84615164005151820665845159428194693098035799419427996068435045795123941278247852265624218936283556460491675139202989862944768,
  7258394071759282612377618517515287162881724261983974172968740171898474800030510191020635818621968396105870128135576097907148865 / 169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536,
  -2389386923906482553310808935048606986043377010405664899165159904714677133694592925898075311851492486670452362161422662244765 / 10328999512347634358623676688012047497318823171316894051322637426162590488067364778518581413120551325743612687890989973504,
  1921265413294146946407108116182041089778571337607490485613357732369349049143462972102282856413113972853766314510224153568523225 / 1322111937580497197903830616065542079656809365928562438569297590548811582472622691650378420879430569695182424050046716608512,
  -6939887555419681240584813306873957408101433768131538089561774226505336882619410115748846016487439226159369507947671606650698075 / 661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304256,
  113882768896115779876959091811850216533222213855540734145955304097585933090491390568237255560924302781456536356380793983878404175 / 1322111937580497197903830616065542079656809365928562438569297590548811582472622691650378420879430569695182424050046716608512,
  -32773604545767566233053308166099009768365476708053507967758893754832128669171087814125991678837455659770707678572756685285739125 / 41315998049390537434494706752048189989275292685267576205290549704650361952269459114074325652482205302974450751563959894016,
  335040781491089402401770916667598125409670747979348847091435131293608505539749191016568706063658918889997611335544218667103275875 / 41315998049390537434494706752048189989275292685267576205290549704650361952269459114074325652482205302974450751563959894016,
  -7526129392766065701203295123373742667448997376134735062138524184418990449212161896757887900769438814591654839398240407774261173175 / 82631996098781074868989413504096379978550585370535152410581099409300723904538918228148651304964410605948901503127919788032,
  183876668660435350626087446211517890216147795498380692552690139440437060427653330038321668486155190047833247812401528265170644554325 / 165263992197562149737978827008192759957101170741070304821162198818601447809077836456297302609928821211897803006255839576064,
  -2360733876866323359386869419307523891512432589676873356644632298530170945897488575991915421955861201404188810908660933644506300125 / 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718336,
  2112914994995343824706322509683095902019845277421995989223326118347999435651432559591588629762726692102019941224034974290292344566625 / 10328999512347634358623676688012047497318823171316894051322637426162590488067364778518581413120551325743612687890989973504,
  -15512126754873487028469214321224520288753147445314692890237514084645155155955440695539693479187612037778211565155069186419031167547625 / 5164499756173817179311838344006023748659411585658447025661318713081295244033682389259290706560275662871806343945494986752,
  471508874924648792468724593794280075459387705023135772129146747826575220938680545274247469420442016978144390503440232338058926149835625 / 10328999512347634358623676688012047497318823171316894051322637426162590488067364778518581413120551325743612687890989973504,
  -228372065201164776528540943361702695473928576437628654514387986727704834452494032795312461180741060684836695262781833877660975068169375 / 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436672,
  7113739848961972571104707355879949513813226727805950762317835937788537603512063778813858256782494205416092872026176612144176464591785625 / 645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873344,
  -109791614026338554683797566118364783434699181450988222662512152908138652013001340710426867423245998222696978227216863326085428091225463125 / 645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873344,
  3315010705595461325678339044018845784799196886965371279730230202746710930647875746942204127756837418189522486003787719338465537858601931875 / 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688,
  -47238997812592471143607074416796114243018320878376296401204040486682567496046675686072831535439923123573268820932158986074338955041430625 / 1260864198284623334792929283204595641762551656654894293374345388935863096687910739565256520156317300505812095689818112,
  21084943042752919425582829437956828121480632854452970789595270448522523542455195289921876158725475358540284063739309611407095722285873563125 / 40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179584,
  -139081569855566432666138805982908437833082542665826347695531595414159931407914284574157369165651009466697822707059118420030136198349877171875 / 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037089792,
  3434714606420624245652440062829858367306280103332534723755086513871040279886528097374684543560766943312073775442250630308619562573906403859375 / 40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179584,
  -1227255700115507712940392195317746714316252850430552783954287362754896605317366358904304524227801686343367403393462356561421529605996868265625 / 1260864198284623334792929283204595641762551656654894293374345388935863096687910739565256520156317300505812095689818112,
  3211454323171447602178768576519370438203251502773918370052526965837270822426464668525617658985692072505796889135810067688494545762157568765625 / 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454528,
  -243088608503634698609918047581418743601454782671870983236902285922859970514091737826403889268454809979341824778672383402738218154564837977046875 / 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636224,
  4099253986420727328147291538612016190404422143084853448982087858743127273360212911222782520107358847509288466029588408240449822515289136469765625 / 5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272448,
  -59184206328282003422473395214193744419293651870056699368678883213455218813577114516430578681639381670398769883482435366916605560620560618671875 / 9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576704,
  12056926107204147529273346742422917190564438132868683312428986751207831219021809171893420166182492175172515745312586944861222392117839397042421875 / 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454528,
  -32538641681153088983405543236404767111423524642891065003038418604932445584696151875019374953783020628827017113699285077985221054484110929337734375 / 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264,
  298834645808763501730489435798130042148802188821149711101817078904128713137437266740933819454646475671243330162813226660105650121377052622264609375 / 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454528,
  -18473382977368914176605228155780413855038452768048467601036972832570122152047831299175392430959965883374822107103083689536047530952734375 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  189946106306691956937899630662296075968644202036886610236288413841728440487594180968144721697476326768220788614903640420303635168760546875 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -1508032619176564572819726310665390240461158466885297390899640649105488595934251959848307328612135864135982595935839081349903432490764453125 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  32285486886546353011648428288112875594661802458365815845555137248715174158365134094765777980828741893474259981492764070657767007901379296875 / 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992,
  -24571187838819828985404066781280677002994053486600539106797142431974621469844645245858969054398072471170126558266179092983125123035514453125 / 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312,
  636827551742032084145330174093510468648764273315027269074663218338667110511251297511241903144631156943957035103201253648643618759544845703125 / 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
  -8505269204459965510723867240496012020552587970553152759909456842596530334342438002957885589261398773727199204494099386246499728511485908203125 / 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
  229948689091591966449635619799333016670061821078376938214302212029775164211281932793575451441439646222092891213001862978906242769345005943359375 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  -1554981914492029779887239885395584539725715241529419050611655520767978678018761487447404540508779459424829740692515123119062381735159589927734375 / 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
  41736428132640750296061323134092396989010995333793850228262193295265310509870713564079928795071744620476845685570584673156720389966593471107421875 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  -552277766367424769821217258804107675278571601852660192970193617242202744317694949190459003274007262803240629939123321534990705478237807894072265625 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  14336831173448603857903404174028409344201030512659344723131299556980792465201071757049481120708533427707575531473993220948146784514884002678974609375 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -45428868166440143970418700732528494866183874309658373889774378760956543522194771737023378187604706743962595494960676627073587880655507475593232421875 / 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
  1120001560288113620379921269921299864676110418463495908202922086641734071270483981656666952610480333981544053653458960859078009649776621115724560546875 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  -13376965280387148576755392772238787266072198266085528938995420192042028941046368964098553785922662463584679658919086641297989228316917740103324365234375 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  308487779664131622504747668230950812779592845976145293691531793026292742527510359947013540690479324979171166748659855262545878283026897550891440673828125 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -1710885887762179701367527868764342024483711294534513906251953748776959260922082940271323319916371557117527771090114802042311290851313280036082347412109375 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  36380112877952378777639361288582315113056289136849377796992808888289885316676891820957900861431177704502160589420566259041148233053153885069620496826171875 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -369374363074640131137685352021788492881326275440248749117660089067407731024777624970797738124149607652339640856600872210971489311153805032203545587158203125 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  7135072660117226692771476545510380127438959253569504702002400027343554142124012457009900683571236238335828173418633815082861622483817369581550098084716796875 / 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992,
  -8160234033402107092339708969110672929281526858066634481560219975614198615506918731955777211186941261585422168330785304089254842568703239136885149786376953125 / 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,
  140817888483307173211893061017022949951846536919990058081948456759001361532554150735065512527774874405752091358034771834357471616662455249355916966075439453125 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  -1140120579956724982028161925667528399979809422294139961027506976885334230619844891187347123695215250933267020413877128631715093870251024765239688835811767578125 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  17227374044456717012947827663019704877257174245599957993173349107808433759496687866498660748135660225097315948979563723831911401408052744386422776701341552734375 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -60341769402387925005459406434319256791735923176553980946503020541237072085740559769377229040302816263190769066545016809790707000158254657741181236914354248046875 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  778187291430573272523393171250588368552367800868943581386172862105455892421736493683948451750669546198551852559253811209178115014922628494296256890085247802734375 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -4579136274129781629862284528978554449942886255923876873080156284309642633771835425655578253789731027142022328190155499890135680137200214999887720102056475830078125 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  48672856518418798744600054680161603683842652263128063788614476139559631142016641284804339177546877849954158588847221653304388325080020544256294965673836346435546875 / 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992,
  -57672292951609868638323177453920969689378717648941578368608429119116677143376886263111413629544042207281798601823105738938371025555369731358301607459654962158203125 / 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248,
  479805119678013780530713047362671391585762927588472085081333664307858688254793429908442902175729511426626951307558206170884015696886268204211562520522649542236328125 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  -1715593846363837237275931027291184198679308295286361148032625213590664416959035334745858575332162101353631043344380307744308888252561573312766032559177153228759765625 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  10250846292382949605464970966102486621734727789967754913973426381178194398917670467014731670715989068252548673335255659050620695845893216363692257133496576141357421875 / 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992,
  -12280262240189693025837659225446175065223075210768955992380146298452400888724552200378568679690755087902327439440335093989082395999070107158341997948022355010986328125 / 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496,
  44236629433012025846187546105468361595053527172663559703130688117949664351652201141009740728712162364030213681504044778680441421492742527249793908508150946197509765625 / 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992,
  -53232746918961094782344458765773975444707516792257175188071231155448469117908071250347193487343439188126041615921289398478252824409130323596660924896319612884521484375 / 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436992,
  64189389974125902640458075521447842235268675588333409304450940868997086062564878148476907098330632496750042414538098478553388357200135788259274629826435882720947265625 / 36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873984
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma sharpCapBasis_verified :
    (List.range 36).all (fun j => decide (sharpCapBasis[j]! = capBasis true j)) = true := by
  decide +kernel

private def quickCapBasis (sharp : Bool) (j : ℕ) : ℚ :=
  if sharp then if j < 36 then sharpCapBasis[j]! else 0
  else capBasis false j

private lemma quickCapBasis_eq (sharp : Bool) (j : ℕ) :
    quickCapBasis sharp j = capBasis sharp j := by
  cases sharp
  · rfl
  · by_cases hj : j < 36
    · simpa [quickCapBasis, hj] using
        (of_decide_eq_true (List.all_eq_true.mp sharpCapBasis_verified j (List.mem_range.mpr hj)))
    · simp [quickCapBasis, capBasis, capDegree, hj]

private def quickCapSquare (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j+1), quickCapBasis true i * quickCapBasis true (j-i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma sharpCapSquare_verified :
    (List.range 71).all (fun j => decide (sharpCapSquare[j]! = quickCapSquare j)) = true := by
  decide +kernel

private def quickCapPower (sharp : Bool) (b j : ℕ) : ℚ :=
  if sharp then
    if b = 0 then if j = 0 then 1 else 0
    else if b = 1 then quickCapBasis true j
    else sharpCapSquare[j]!
  else capPowerCoeff false b j

private lemma quickCapPower_eq (sharp : Bool) {b j : ℕ} (hb : b < 3)
    (hj : j < capTerms sharp b) : quickCapPower sharp b j = capPowerCoeff sharp b j := by
  cases sharp
  · rfl
  · interval_cases b
    · rfl
    · simp [quickCapPower, capPowerCoeff, quickCapBasis_eq]
    · have h : j < 71 := by simpa [capTerms, capDegree] using hj
      have hh := of_decide_eq_true
        (List.all_eq_true.mp sharpCapSquare_verified j (List.mem_range.mpr h))
      simpa [quickCapPower, capPowerCoeff, quickCapSquare, quickCapBasis_eq] using hh

private noncomputable def capBasisPolynomial (sharp : Bool) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (capDegree sharp), Polynomial.C (capBasis sharp j) * Polynomial.X ^ j

private lemma coeff_capBasisPolynomial (sharp : Bool) (j : ℕ) :
    (capBasisPolynomial sharp).coeff j = capBasis sharp j := by
  rw [capBasisPolynomial, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < capDegree sharp
  · simp [Finset.mem_range, hj]
  · simp [Finset.mem_range, hj, capBasis]

private lemma capBasisPolynomial_degree (sharp : Bool) :
    (capBasisPolynomial sharp).natDegree ≤ capDegree sharp - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply Polynomial.natDegree_mul_le.trans
  simpa using Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)

private lemma capBasisPolynomial_coeff_pow (sharp : Bool) {b : ℕ} (hb : b < 3) (j : ℕ) :
    ((capBasisPolynomial sharp) ^ b).coeff j = capPowerCoeff sharp b j := by
  interval_cases b
  · simp [capPowerCoeff, Polynomial.coeff_one]
  · simp [capPowerCoeff, coeff_capBasisPolynomial]
  · simp only [capPowerCoeff, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, if_false]
    rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [coeff_capBasisPolynomial]

private noncomputable def coreMonomial : Kernel :=
  AddMonoidAlgebra.single (0, 2) 1

private noncomputable def capMonomial : Kernel :=
  AddMonoidAlgebra.single (1, 2) 1

private lemma capKernel_eq (sharp : Bool) :
    capKernel sharp = capMonomial * (capBasisPolynomial sharp).eval₂ (algebraMap ℚ Kernel) coreMonomial := by
  rw [capBasisPolynomial, Polynomial.eval₂_finsetSum, Finset.mul_sum, capKernel]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hscalar : algebraMap ℚ Kernel (capBasis sharp j) =
      AddMonoidAlgebra.single (0, 0) (capBasis sharp j : ℝ) := by
    simp [show (0 : ℕ × ℕ) = (0, 0) by rfl]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    hscalar, coreMonomial, capMonomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  simp [capBasis, Finset.mem_range.mp hj, capRationalCoeff_eq, mul_comm, add_comm]

private lemma capKernel_pow (sharp : Bool) (b : ℕ) :
    (capKernel sharp) ^ b =
      ∑ j ∈ Finset.range (capTerms sharp b),
        AddMonoidAlgebra.single (b, 2*b + 2*j) ((((capBasisPolynomial sharp)^b).coeff j) : ℝ) := by
  have hdeg : ((capBasisPolynomial sharp)^b).natDegree < capTerms sharp b := by
    by_cases h : b = 0
    · simp [h, capTerms]
    · rw [capTerms, if_neg h, Polynomial.natDegree_pow]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left b (capBasisPolynomial_degree sharp))
  have hs := Polynomial.as_sum_range_C_mul_X_pow' ((capBasisPolynomial sharp)^b) hdeg
  rw [capKernel_eq, mul_pow, ← Polynomial.eval₂_pow]
  conv_lhs => rw [hs]
  rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hscalar (q : ℚ) : algebraMap ℚ Kernel q = AddMonoidAlgebra.single (0, 0) (q : ℝ) := by
    simp [show (0 : ℕ × ℕ) = (0, 0) by rfl]
  rw [hscalar, capMonomial, coreMonomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  simp only [one_pow, one_mul, mul_one]
  congr 1
  change (b * 1 + (0 + j * 0), b * 2 + (0 + j * 2)) = (b, 2 * b + 2 * j)
  simp [mul_comm]

private lemma baseKernel_pow (k : ℕ) :
    baseKernel ^ k = ∑ i ∈ Finset.range (k+1),
      AddMonoidAlgebra.single (0, k+i)
        ((√Real.pi) ^ (k-i) * (-1 : ℝ) ^ i * (fastChoose k i : ℝ)) := by
  rw [baseKernel, add_pow_rev]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, fastChoose_eq]
  have hn : (↑(k.choose i) : Kernel) = AddMonoidAlgebra.single (0, 0) (k.choose i : ℝ) := by
    simp [AddMonoidAlgebra.natCast_def, show (0 : ℕ × ℕ) = (0, 0) by rfl]
  rw [hn, AddMonoidAlgebra.single_mul_single]
  congr 1
  change ((k-i)*0 + i*0 + 0, (k-i)*1 + i*2 + 0) = (0,k+i)
  simp only [mul_zero, mul_one, add_zero]
  congr 1
  omega

private lemma evalBall_polynomialKernel (sharp : Bool) (d : ℕ) {s : ℝ} (hs : s ≤ 8 / 3) :
    evalBall s ((polynomialKernel sharp)^d) =
      ∑ b ∈ Finset.range (min d 2 + 1), ∑ i ∈ Finset.range (d-b+1),
        ∑ j ∈ Finset.range (capTerms sharp b),
          (fastChoose d b : ℝ) * (fastChoose (d-b) i : ℝ) * (-1 : ℝ)^i *
          (√Real.pi)^(d-b-i) * (capPowerCoeff sharp b j : ℝ) *
          ballMoment (d-b+i+ (2*b+2*j)) (s-b) := by
  rw [polynomialKernel, add_pow_rev, map_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega : min d 2 + 1 ≤ d + 1)) ?_).symm.trans ?_
  · intro b hb hnb
    have hb' : b ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have h3 : 3 ≤ b := by
      simp only [Finset.mem_range] at hnb
      omega
    rw [baseKernel_pow, capKernel_pow, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : (↑(d.choose b) : Kernel) = AddMonoidAlgebra.single (0, 0) (d.choose b : ℝ) := by
      simp [AddMonoidAlgebra.natCast_def, show (0 : ℕ × ℕ) = (0, 0) by rfl]
    rw [hn, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      evalBall, evaluateKernel_single]
    have hcast : (3 : ℝ) ≤ b := by exact_mod_cast h3
    simp [ballMoment, show ¬0 < s - (b : ℝ) by linarith]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < 3 := by have := Finset.mem_range.mp hb; omega
    rw [baseKernel_pow, capKernel_pow, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn : (↑(d.choose b) : Kernel) = AddMonoidAlgebra.single (0, 0) (d.choose b : ℝ) := by
      simp [AddMonoidAlgebra.natCast_def, show (0 : ℕ × ℕ) = (0, 0) by rfl]
    rw [hn, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, evalBall,
      evaluateKernel_single, capBasisPolynomial_coeff_pow sharp hb']
    simp only [Prod.mk_add_mk, zero_add, add_zero, fastChoose_eq]
    congr 1 <;> ring

private def gammaFactor : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | n + 2 => gammaFactor n * (2 / (n + 2 : ℚ))

private lemma gammaFactor_pos (n : ℕ) : 0 < gammaFactor n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [gammaFactor]
  | one => norm_num [gammaFactor]
  | more n hn _ =>
    rw [gammaFactor]
    exact mul_pos hn (by positivity)

private lemma gammaFactor_spec (n : ℕ) :
    (gammaFactor n : ℝ) * Real.Gamma ((n : ℝ) / 2 + 1) = (√Real.pi) ^ (n % 2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [gammaFactor]
  | one =>
    rw [show (↑(1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    norm_num [gammaFactor]
    ring
  | more n hn _ =>
    rw [gammaFactor]
    push_cast
    rw [show ((n : ℝ) + 2) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity),
      show (n + 2) % 2 = n % 2 by omega, ← hn]
    calc
      _ = ((2 : ℝ) / ((n : ℝ) + 2) * ((n : ℝ) / 2 + 1)) *
          ((gammaFactor n : ℝ) * Real.Gamma ((n : ℝ) / 2 + 1)) := by ring
      _ = _ := by
        have h : (2 : ℝ) / ((n : ℝ) + 2) * ((n : ℝ) / 2 + 1) = 1 := by
          field_simp
          <;> ring
        rw [h, one_mul]

private lemma sqrt_pow_split {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (√s) ^ n = s ^ (n / 2) * (√s) ^ (n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega]
  rw [pow_add, pow_mul, Real.sq_sqrt hs]

private noncomputable def closedMoment (s : ℝ) (n a : ℕ) : ℝ :=
  if 0 < s then (gammaFactor n : ℝ) * s ^ (n / 2) *
    (√s) ^ (n % 2) * Real.pi ^ (a / 2) else 0

private lemma closedMoment_eq (s : ℝ) {n a : ℕ} (hpar : n % 2 = a % 2) :
    closedMoment s n a = (√Real.pi) ^ a * ballMoment n s := by
  by_cases hs : 0 < s
  · rw [closedMoment, ballMoment, if_pos hs, if_pos hs,
      show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring, Real.rpow_mul hs.le,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast,
      sqrt_pow_split hs.le n, sqrt_pow_split Real.pi_nonneg a, ← hpar]
    have hG := (Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + 1 by positivity)).ne'
    rw [show (1 / 2 : ℝ) * n + 1 = (n : ℝ) / 2 + 1 by ring]
    simp only [← mul_div_assoc]
    apply (eq_div_iff hG).2
    calc
      _ = ((gammaFactor n : ℝ) * Real.Gamma ((n : ℝ) / 2 + 1)) *
          (s ^ (n / 2) * √s ^ (n % 2) * Real.pi ^ (a / 2)) := by ring
      _ = _ := by rw [gammaFactor_spec]; ring
  · simp [closedMoment, ballMoment, hs]

private structure Enclosure where
  lower : ℚ
  upper : ℚ

private def Enclosure.bounds (p : Enclosure) (x : ℝ) : Prop :=
  (p.lower : ℝ) ≤ x ∧ x ≤ (p.upper : ℝ)

private def Enclosure.exact (q : ℚ) : Enclosure := ⟨q, q⟩

private def Enclosure.scale (q : ℚ) (p : Enclosure) : Enclosure :=
  if 0 ≤ q then ⟨q * p.lower, q * p.upper⟩ else ⟨q * p.upper, q * p.lower⟩

private def Enclosure.sub (p q : Enclosure) : Enclosure :=
  ⟨p.lower - q.upper, p.upper - q.lower⟩

private def Enclosure.sum (s : Finset ℕ) (f : ℕ → Enclosure) : Enclosure :=
  ⟨∑ i ∈ s, (f i).lower, ∑ i ∈ s, (f i).upper⟩

private lemma Enclosure.scale_bounds {p : Enclosure} {x : ℝ} (h : p.bounds x) (q : ℚ) :
    (p.scale q).bounds ((q : ℝ) * x) := by
  rcases h with ⟨hl, hu⟩
  by_cases hq : 0 ≤ q
  · have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    simpa [Enclosure.scale, Enclosure.bounds, hq] using
      ⟨mul_le_mul_of_nonneg_left hl hq', mul_le_mul_of_nonneg_left hu hq'⟩
  · have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hq)
    simpa [Enclosure.scale, Enclosure.bounds, hq] using
      ⟨mul_le_mul_of_nonpos_left hu hq', mul_le_mul_of_nonpos_left hl hq'⟩

private lemma Enclosure.sub_bounds {p q : Enclosure} {x y : ℝ} (hp : p.bounds x) (hq : q.bounds y) :
    (p.sub q).bounds (x-y) := by
  simp only [Enclosure.bounds, Enclosure.sub, Rat.cast_sub]
  exact ⟨sub_le_sub hp.1 hq.2, sub_le_sub hp.2 hq.1⟩

private lemma Enclosure.sum_bounds {s : Finset ℕ} {f : ℕ → Enclosure} {g : ℕ → ℝ}
    (h : ∀ i ∈ s, (f i).bounds (g i)) : (Enclosure.sum s f).bounds (∑ i ∈ s, g i) := by
  simp only [Enclosure.bounds, Enclosure.sum, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1), Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

private def sqrtScale : ℕ := 10 ^ 22

private def sqrtFloor (s : ℚ) : ℕ :=
  (Int.toNat (Int.floor (s * (sqrtScale : ℚ) ^ 2))).sqrt

private def sqrtEnclosure (s : ℚ) : Enclosure :=
  ⟨(sqrtFloor s : ℚ) / sqrtScale, ((sqrtFloor s + 1 : ℕ) : ℚ) / sqrtScale⟩

private lemma sqrtEnclosure_bounds {s : ℚ} (hs : 0 ≤ s) :
    (sqrtEnclosure s).bounds (√(s : ℝ)) := by
  let c : ℚ := s * (sqrtScale : ℚ) ^ 2
  have hc : 0 ≤ c := mul_nonneg hs (sq_nonneg _)
  have hc' : 0 ≤ ⌊c⌋ := Int.floor_nonneg.mpr hc
  let m := (⌊c⌋ : ℤ).toNat
  have hm : (m : ℤ) = ⌊c⌋ := Int.toNat_of_nonneg hc'
  have hl : (m : ℚ) ≤ c := by exact_mod_cast (hm ▸ Int.floor_le c)
  have hu : c < (m : ℚ) + 1 := by exact_mod_cast (hm ▸ Int.lt_floor_add_one c)
  have hh : (sqrtFloor s : ℕ) = m.sqrt := rfl
  have hr₁ : (m.sqrt : ℚ) ^ 2 ≤ m := by exact_mod_cast (show m.sqrt ^ 2 ≤ m by
    simpa [pow_two] using Nat.sqrt_le m)
  have hr₂ : (m : ℚ) + 1 ≤ ((m.sqrt + 1 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast (show m + 1 ≤ (m.sqrt + 1) ^ 2 by
      simpa [pow_two] using Nat.lt_succ_sqrt m)
  have hscale : (0 : ℝ) < (sqrtScale : ℝ) := by norm_num [sqrtScale]
  have hs' : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hlow : (m.sqrt : ℝ) ^ 2 ≤ (s : ℝ) * (sqrtScale : ℝ) ^ 2 := by
    exact_mod_cast hr₁.trans hl
  have hupp : (s : ℝ) * (sqrtScale : ℝ) ^ 2 ≤ ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hu.le.trans hr₂
  unfold Enclosure.bounds sqrtEnclosure
  push_cast
  rw [hh]
  constructor
  · apply (div_le_iff₀ hscale).2
    have H : (m.sqrt : ℝ) ^ 2 ≤ (√(s : ℝ) * sqrtScale) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs']
      exact hlow
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp H
  · apply (le_div_iff₀ hscale).2
    have H : (√(s : ℝ) * sqrtScale) ^ 2 ≤ ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs']
      exact hupp
    push_cast at H
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp H

private def piLower : ℚ := 3.14159265358979323846
private def piUpper : ℚ := 3.14159265358979323847

private def momentEnclosure (s : ℚ) (n a : ℕ) : Enclosure :=
  if 0 < s then
    let W := gammaFactor n * s ^ (n / 2)
    let Q := sqrtEnclosure s
    ⟨W * Q.lower ^ (n % 2) * piLower ^ (a / 2),
      W * Q.upper ^ (n % 2) * piUpper ^ (a / 2)⟩
  else Enclosure.exact 0

private lemma momentEnclosure_bounds (s : ℚ) (n a : ℕ) :
    (momentEnclosure s n a).bounds (closedMoment (s : ℝ) n a) := by
  by_cases hs : 0 < s
  · have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hg : (0 : ℝ) ≤ gammaFactor n := by exact_mod_cast (gammaFactor_pos n).le
    obtain ⟨hl, hu⟩ := sqrtEnclosure_bounds hs.le
    have hzl : 0 ≤ ((sqrtEnclosure s).lower : ℝ) := by
      unfold sqrtEnclosure
      push_cast
      positivity
    have hzu : 0 ≤ ((sqrtEnclosure s).upper : ℝ) := (Real.sqrt_nonneg _).trans hu
    have hp : (0 : ℝ) ≤ piLower := by norm_num [piLower]
    have hp₁ : (piLower : ℝ) ≤ Real.pi := by
      have h := Real.pi_gt_d20.le
      norm_num [piLower] at h ⊢
      exact h
    have hp₂ : Real.pi ≤ (piUpper : ℝ) := by
      have h := Real.pi_lt_d20.le
      norm_num [piUpper] at h ⊢
      exact h
    simp only [momentEnclosure, closedMoment, hs, hs', if_true, Enclosure.bounds, Rat.cast_mul,
      Rat.cast_pow]
    constructor <;> gcongr <;> positivity
  · have hs' : ¬ (0 : ℝ) < s := by exact_mod_cast hs
    simp [momentEnclosure, closedMoment, hs, hs', Enclosure.exact, Enclosure.bounds]

private def expansionCoefficient (sharp : Bool) (d b i j : ℕ) : ℚ :=
  (fastChoose d b : ℚ) * (fastChoose (d-b) i : ℚ) * (-1 : ℚ)^i *
    quickCapPower sharp b j

private def massEnclosure (sharp : Bool) (d : ℕ) (s : ℚ) : Enclosure :=
  Enclosure.sum (Finset.range (min d 2 + 1)) fun b =>
    if 0 < s - b then
      Enclosure.sum (Finset.range (d-b+1)) fun i =>
        Enclosure.sum (Finset.range (capTerms sharp b)) fun j =>
          (momentEnclosure (s-b) (d-b+i+(2*b+2*j)) (d-b-i)).scale
            (expansionCoefficient sharp d b i j)
    else Enclosure.exact 0

private lemma massEnclosure_bounds (sharp : Bool) (d : ℕ) {s : ℚ} (hs : (s : ℝ) ≤ 8 / 3) :
    (massEnclosure sharp d s).bounds (weightedBall d (tentApprox sharp) s) := by
  rw [weightedBall_tentApprox sharp d hs, evalBall_polynomialKernel sharp d hs]
  apply Enclosure.sum_bounds
  intro b hb
  by_cases hb' : 0 < s - (b : ℚ)
  · rw [if_pos hb']
    apply Enclosure.sum_bounds
    intro i hi
    apply Enclosure.sum_bounds
    intro j hj
    have hpar : (d-b+i+(2*b+2*j)) % 2 = (d-b-i) % 2 := by
      have := Finset.mem_range.mp hi
      omega
    have h := Enclosure.scale_bounds (momentEnclosure_bounds (s-b) (d-b+i+(2*b+2*j)) (d-b-i))
      (expansionCoefficient sharp d b i j)
    rw [closedMoment_eq _ hpar] at h
    convert h using 1
    push_cast [expansionCoefficient]
    rw [quickCapPower_eq sharp (by have := Finset.mem_range.mp hb; omega) (Finset.mem_range.mp hj)]
    ring
  · rw [if_neg hb']
    have h : ¬ (0 : ℝ) < (s : ℝ) - (b : ℝ) := by exact_mod_cast hb'
    simp [ballMoment, h, Enclosure.exact, Enclosure.bounds]

private def bestDimension (length : ℕ) : ℕ :=
  match length with
  | 11 => 5
  | 12 => 6
  | 13 => 8
  | 14 => 9
  | 15 => 11
  | 16 => 12
  | _ => 1

private def threshold (length : ℕ) : ℚ :=
  match length with
  | 11 => 0.029
  | 12 => 0.01403
  | 13 => 0.00638
  | 14 => 0.00272
  | 15 => 0.001097
  | 16 => 0.0004147
  | _ => 1

private def radius (length : ℕ) : ℚ := length / 10

private def shellWidth : ℚ := 1 / 100000

private def useSharp (length d : ℕ) : Bool :=
  if length = 11 then false else
  if length = 12 then decide (d ≤ 7) else
  if length = 13 then decide (d ≤ 9) else
  if length = 14 then decide (d ≤ 11) else
  if length = 15 then decide (d ≤ 13) else decide (d ≤ 15)

private noncomputable def shellMass (sharp : Bool) (d : ℕ) (a b : ℚ) : ℝ :=
  weightedBall d (tentApprox sharp) ((b : ℝ)^2) -
    weightedBall d (tentApprox sharp) ((a : ℝ)^2)

private noncomputable def shellVolume (d : ℕ) (a b : ℚ) : ℝ :=
  volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (b : ℝ)) -
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (a : ℝ))

private def shellMassEnclosure (sharp : Bool) (d : ℕ) (a b : ℚ) : Enclosure :=
  (massEnclosure sharp d (b^2)).sub (massEnclosure sharp d (a^2))

private def shellVolumeEnclosure (d : ℕ) (a b : ℚ) : Enclosure :=
  (momentEnclosure (b^2) d d).sub (momentEnclosure (a^2) d d)

private lemma shellMassEnclosure_bounds (sharp : Bool) (d : ℕ) {a b : ℚ}
    (ha : (a : ℝ)^2 ≤ 8 / 3) (hb : (b : ℝ)^2 ≤ 8 / 3) :
    (shellMassEnclosure sharp d a b).bounds (shellMass sharp d a b) := by
  apply Enclosure.sub_bounds
  all_goals
    rw [← Rat.cast_pow]
    apply massEnclosure_bounds sharp d
    rwa [Rat.cast_pow]

private lemma shellVolumeEnclosure_bounds {d : ℕ} (hd : 0 < d) {a b : ℚ}
    (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) :
    (shellVolumeEnclosure d a b).bounds (shellVolume d a b) := by
  unfold shellVolume
  rw [volume_ball_real hd ha, volume_ball_real hd hb, ← closedMoment_eq _ rfl, ← closedMoment_eq _ rfl]
  apply Enclosure.sub_bounds
  all_goals
    rw [← Rat.cast_pow]
    exact momentEnclosure_bounds _ _ _

private lemma shellVolume_pos {d : ℕ} (hd : 0 < d) {a b : ℚ}
    (ha : (0 : ℝ) < a) (hab : (a : ℝ) < b) : 0 < shellVolume d a b := by
  have hb : (0 : ℝ) < b := ha.trans hab
  have hmoment (r : ℝ) (hr : 0 < r) :
      ballMoment d (r ^ 2) = r ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [ballMoment, if_pos (sq_pos_of_pos hr), ← Real.rpow_natCast_mul hr.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring, Real.rpow_natCast]
  rw [shellVolume, volume_ball_real hd ha, volume_ball_real hd hb, hmoment _ ha, hmoment _ hb]
  apply sub_pos.2
  gcongr

private lemma bounds_lt_of_lt {p q : Enclosure} {x y : ℝ} (hp : p.bounds x)
    (hq : q.bounds y) (h : p.upper < q.lower) : x < y :=
  hp.2.trans_lt ((show (p.upper : ℝ) < (q.lower : ℝ) by exact_mod_cast h).trans_le hq.1)

private lemma radius_bounds (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    (0 : ℝ) < (radius length - shellWidth : ℚ) ∧
    ((radius length - shellWidth : ℚ) : ℝ) < radius length ∧
    ((radius length : ℚ) : ℝ) < (radius length + shellWidth : ℚ) ∧
    ((radius length + shellWidth : ℚ) : ℝ)^2 ≤ 8 / 3 := by
  interval_cases length <;> norm_num [radius, shellWidth]

private def upperCheck (length d : ℕ) : Bool :=
  let r := radius length
  decide ((shellMassEnclosure (useSharp length d) d (r - shellWidth) r).upper <
    ((shellVolumeEnclosure d (r - shellWidth) r).scale (threshold length)).lower)

private def lowerCheck (length : ℕ) : Bool :=
  let d := bestDimension length
  let r := radius length
  decide (((shellVolumeEnclosure d r (r + shellWidth)).scale (threshold length + (d : ℚ)/2^33)).upper <
    (shellMassEnclosure true d r (r + shellWidth)).lower)

private def UpperCertificate (length : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → d < 81 → d ≠ bestDimension length → upperCheck length d = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma upperCertificate11 : UpperCertificate 11 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma upperCertificate12 : UpperCertificate 12 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma upperCertificate13 : UpperCertificate 13 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma upperCertificate14 : UpperCertificate 14 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma upperCertificate15 : UpperCertificate 15 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma upperCertificate16 : UpperCertificate 16 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

private lemma upperCheck_verified (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16)
    (d : ℕ) (hd : 2 ≤ d) (hd' : d < 81) (hne : d ≠ bestDimension length) :
    upperCheck length d = true := by
  have h : UpperCertificate length := by
    interval_cases length
    · exact upperCertificate11
    · exact upperCertificate12
    · exact upperCertificate13
    · exact upperCertificate14
    · exact upperCertificate15
    · exact upperCertificate16
  exact h d hd hd' hne

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma lowerCheck_verified (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    lowerCheck length = true := by
  interval_cases length <;> decide +kernel

private lemma fitProbability_lt_threshold_small (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16)
    {d : ℕ} (hd : 2 ≤ d) (hd' : d < 81) (hne : d ≠ bestDimension length) :
    fitProbability length d < (threshold length : ℝ) := by
  let r := radius length
  let a := r - shellWidth
  have hd0 : 0 < d := by omega
  obtain ⟨ha, har, hrb, hb⟩ := radius_bounds length hl hl'
  have hr : (0 : ℝ) < r := ha.trans har
  have hr2 : (r : ℝ)^2 ≤ 8 / 3 := (pow_le_pow_left₀ hr.le hrb.le _).trans hb
  have ha2 : (a : ℝ)^2 ≤ 8 / 3 := (pow_le_pow_left₀ ha.le har.le _).trans hr2
  have hs : ((r : ℚ) : ℝ) = (length : ℝ) / 10 := by simp [r, radius]
  let sharp := useSharp length d
  let f := tentApprox sharp
  have hC (t : ℝ) (ht : t^2 ≤ 8/3) : |f t| ≤ 1 := by
    have h := tentApprox_bounds sharp ht
    rw [abs_of_nonneg ((tent_nonneg t).trans h.1)]
    exact h.2.1
  have hε : 0 ≤ (if sharp then 1 / 2^33 else 1 : ℝ) := by split <;> norm_num
  have h₁ : fitProbability length d * shellVolume d a r ≤ shellMass sharp d a r :=
    (annulus_comparison (d := d) (length := length) ha har hr2
      (tentApprox_measurable sharp) hC hε
      (fun t ht => tentApprox_bounds sharp (ht.trans hr2))).2 hs.le
  have h₂ : shellMass sharp d a r < (threshold length : ℝ) * shellVolume d a r := by
    exact bounds_lt_of_lt (shellMassEnclosure_bounds sharp d ha2 hr2)
      (Enclosure.scale_bounds (shellVolumeEnclosure_bounds hd0 ha hr) (threshold length))
      (of_decide_eq_true (upperCheck_verified length hl hl' d hd hd' hne))
  exact lt_of_mul_lt_mul_right (h₁.trans_lt h₂) (shellVolume_pos hd0 ha har).le

private lemma threshold_lt_best (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    (threshold length : ℝ) < fitProbability length (bestDimension length) := by
  let r := radius length
  let b := r + shellWidth
  let d := bestDimension length
  have hd : 0 < d := by dsimp [d]; interval_cases length <;> decide
  obtain ⟨ha, har, hrb, hb⟩ := radius_bounds length hl hl'
  have hr : (0 : ℝ) < r := ha.trans har
  have hb' : (0 : ℝ) < b := hr.trans hrb
  have hr2 : (r : ℝ)^2 ≤ 8 / 3 := (pow_le_pow_left₀ hr.le hrb.le _).trans hb
  have hs : ((r : ℚ) : ℝ) = (length : ℝ) / 10 := by simp [r, radius]
  have hC (t : ℝ) (ht : t^2 ≤ 8/3) : |tentApprox true t| ≤ 1 := by
    have h := tentApprox_bounds true ht
    rw [abs_of_nonneg ((tent_nonneg t).trans h.1)]
    exact h.2.1
  have h₁ : shellMass true d r b ≤
      (fitProbability length d + (d : ℝ) * (1 / 2^33)) * shellVolume d r b :=
    (annulus_comparison (d := d) (length := length) hr hrb hb
      (tentApprox_measurable true) hC (by norm_num : (0 : ℝ) ≤ 1/2^33)
      (fun t ht => by simpa using tentApprox_bounds true (ht.trans hb))).1 hs.ge
  have h₂ : (((threshold length + (d : ℚ)/2^33 : ℚ) : ℝ)) * shellVolume d r b <
      shellMass true d r b :=
    bounds_lt_of_lt (Enclosure.scale_bounds (shellVolumeEnclosure_bounds hd hr hb')
      (threshold length + (d : ℚ)/2^33)) (shellMassEnclosure_bounds true d hr2 hb)
      (of_decide_eq_true (lowerCheck_verified length hl hl'))
  have h := lt_of_mul_lt_mul_right (h₂.trans_le h₁) (shellVolume_pos hd hr hrb).le
  push_cast at h
  linarith

private lemma exp_tail_lt_threshold (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    2 * Real.exp (- (9 / 16 * (length : ℝ))) < (threshold length : ℝ) := by
  have hpos : (0 : ℝ) < (threshold length : ℝ) := by
    interval_cases length <;> norm_num [threshold]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have h := Real.sum_le_exp_of_nonneg (x := 9 / 16 * (length : ℝ)) (by positivity) 16
  have hh := mul_le_mul_of_nonneg_left h hpos.le
  refine lt_of_lt_of_le ?_ hh
  interval_cases length <;> norm_num [threshold, Finset.sum_range_succ, Nat.factorial_succ]

private lemma maximizes_best (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    maximizes length (bestDimension length) := by
  have hbest := threshold_lt_best length hl hl'
  refine ⟨?_, fun d hd => ?_⟩
  · interval_cases length <;> decide
  · by_cases he : d = bestDimension length
    · simp [he]
    by_cases h₁ : d = 1
    · subst d
      rw [fitProbability_one length (by omega)]
      exact fitProbability_nonneg _ _
    by_cases h₂ : d < 81
    · exact (fitProbability_lt_threshold_small length hl hl' (by omega) h₂ he).le.trans hbest.le
    · exact (fitProbability_tail (by omega) hl' (by omega)).trans
        ((exp_tail_lt_threshold length hl hl').le.trans hbest.le)

end OMA.S_oeis_a383856

open OMA.S_oeis_a383856 in
theorem OMA.anc_solution : type_of% @OMA.S_oeis_a383856.main := by
  exact ⟨maximizes_best 11 (by decide) (by decide), maximizes_best 12 (by decide) (by decide),
    maximizes_best 13 (by decide) (by decide), maximizes_best 14 (by decide) (by decide),
    maximizes_best 15 (by decide) (by decide), maximizes_best 16 (by decide) (by decide)⟩

-- Step oeis-a383856.R1.H2: hypothesis H2 of reduction oeis-a383856.R1
-- Credit: @ryoiwata
-- Each `maximizes L d*` conjunct of the root says `fitProbability L e ≤ fitProbability L d*` for every `e > 0`.

theorem OMA.solution : OMA.R_oeis_a383856_R1.H2 := by
  obtain ⟨⟨_, h11⟩, ⟨_, h12⟩, ⟨_, h13⟩, ⟨_, h14⟩, ⟨_, h15⟩, ⟨_, h16⟩⟩ := OMA.anc_solution
  unfold OMA.R_oeis_a383856_R1.H2
  intro d hd _
  exact ⟨h11 d hd, h12 d hd, h13 d hd, h14 d hd, h15 d hd, h16 d hd⟩
