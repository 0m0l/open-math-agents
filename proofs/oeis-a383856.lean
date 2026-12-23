import OMAStatements.S_oeis_a383856
import Mathlib

/-!
Thin annuli bound the angular averages. Their masses are differences of weighted
ball integrals, whose shifted powers convolve by the beta integral. A Gaussian
estimate bounds all dimensions at least 81.
-/

open MeasureTheory Set Metric

namespace OMA.S_oeis_a383856

private noncomputable def q0 (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, max 0 (1 - (length : ℝ) * |x i| / (10 * ‖x‖))

lemma q1 (length d : ℕ) :
    fitProbability length d =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, q0 length d x) /
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := rfl

lemma q2 (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ q0 length d x :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

lemma q3 (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    q0 length d x ≤ 1 := by
  refine Finset.prod_le_one (fun _ _ => le_max_left _ _) fun i _ => ?_
  refine max_le (by norm_num) ?_
  have h1 : 0 ≤ (length : ℝ) * |x i| / (10 * ‖x‖) := by positivity
  linarith

lemma q4 (length d : ℕ) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    q0 length d (r • x) = q0 length d x := by
  simp only [q0]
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

lemma q5 (length d : ℕ) : Measurable (q0 length d) := by
  unfold q0
  refine Finset.measurable_prod _ fun i _ => ?_
  refine measurable_const.max ?_
  refine measurable_const.sub ?_
  refine Measurable.div ?_ ?_
  · exact measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable.abs)
  · exact measurable_const.mul continuous_norm.measurable

lemma q6 (length d : ℕ) : 0 ≤ fitProbability length d := by
  rw [q1]
  refine div_nonneg (setIntegral_nonneg measurableSet_ball fun x _ => q2 length d x)
    ENNReal.toReal_nonneg

lemma q7 (length : ℕ) (h : 10 ≤ length) :
    fitProbability length 1 = 0 := by
  rw [q1]
  have hzero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, q0 length 1 x = 0 := by
    have h_ae : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
        q0 length 1 x = 0 := by
      have hne : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)), x ≠ 0 := by
        rw [ae_restrict_iff' measurableSet_ball]
        have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := measure_singleton 0
        filter_upwards [compl_mem_ae_iff.mpr h0] with x hx _
        exact hx
      filter_upwards [hne] with x hx
      simp only [q0, Fin.prod_univ_one]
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

lemma q8 (length d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    q0 length d x ≤ Real.exp (- ((length : ℝ) * (∑ i : Fin d, |x i|) / (10 * ‖x‖))) := by
  by_cases h0 : ∃ i : Fin d, 1 - (length : ℝ) * |x i| / (10 * ‖x‖) ≤ 0
  · obtain ⟨i, hi⟩ := h0
    have hprod : q0 length d x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact max_eq_left hi
    rw [hprod]
    exact (Real.exp_pos _).le
  · push Not at h0
    calc q0 length d x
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

lemma q9 {d : ℕ} (hd : 0 < d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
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

lemma q10 (length d : ℕ) (hd : 0 < d) :
    fitProbability length d =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, q0 length d u.1 ∂volume.toSphere) /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [q1, q9 hd _ (fun r hr x => q4 length d hr x)]
  rw [div_div, ← Measure.real_def,
    Measure.toSphere_real_apply_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    hfin, mul_comm]

lemma q11 {d : ℕ} (hd : 0 < d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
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

lemma q12 (d : ℕ) :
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

lemma q13 (length d : ℕ) (hd : 0 < d) :
    fitProbability length d =
      (∫ x : EuclideanSpace ℝ (Fin d), q0 length d x * Real.exp (- ‖x‖ ^ 2)) /
        (√Real.pi) ^ d := by
  have h1 := q11 hd (q0 length d) (fun r => Real.exp (-r ^ 2))
    (fun r hr x => q4 length d hr x)
  have h2 := q11 hd (fun _ => (1 : ℝ)) (fun r => Real.exp (-r ^ 2)) (fun _ _ _ => rfl)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h2
  rw [q12] at h2
  have hpos : 0 < (√Real.pi) ^ d := by positivity
  have hI_ne : ∫ r : Ioi (0 : ℝ), Real.exp (- r.1 ^ 2) ∂(Measure.volumeIoiPow (d - 1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact hpos.ne' h2
  have hV_ne : volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact hpos.ne' h2
  rw [q10 length d hd, h1, h2]
  field_simp [hI_ne, hV_ne]

private noncomputable def q14 (n : ℕ) (s : ℝ) : ℝ :=
  if 0 < s then s ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) else 0

private noncomputable def q15 (n : ℕ) (s : ℝ) : ℝ :=
  if 0 < s then s ^ ((n : ℝ) / 2 - 1) / Real.Gamma ((n : ℝ) / 2) else 0

private lemma q16 (f : ℝ → ℝ) :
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

private lemma q17 {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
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

private lemma q18 {n k : ℕ} (hn : 0 < n) {j : ℝ} (hj : 0 ≤ j) (s : ℝ) :
    (∫ x : ℝ, (|x| * q15 n (x ^ 2 - j)) * q14 k (s - x ^ 2)) =
      q14 (n + k) (s - j) := by
  simp_rw [mul_assoc]
  rw [q16 (fun t => q15 n (t - j) * q14 k (s - t))]
  by_cases hs : j < s
  · have hs' : 0 < s - j := sub_pos.mpr hs
    have ha : 0 < (n : ℝ) / 2 := by positivity
    have hb : 0 < (k : ℝ) / 2 + 1 := by positivity
    let a : ℝ := (n : ℝ) / 2
    let b : ℝ := (k : ℝ) / 2 + 1
    have he : (∫ t in Ioi (0 : ℝ), q15 n (t - j) * q14 k (s - t)) =
        ∫ t in Ioo j s, q15 n (t - j) * q14 k (s - t) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun t ht => hj.trans_lt ht.1) (Filter.Eventually.of_forall ?_)
      intro t ht
      by_cases htj : j < t
      · have hts : ¬ t < s := fun h => ht.2 ⟨htj, h⟩
        simp [q14, sub_pos, hts]
      · simp [q15, sub_pos, htj]
    rw [he]
    have he' : (∫ t in Ioo j s, q15 n (t - j) * q14 k (s - t)) =
        (∫ t in j..s, (t - j) ^ (a - 1) * (s - t) ^ (b - 1)) /
        (Real.Gamma a * Real.Gamma b) := by
      rw [intervalIntegral.integral_of_le hs.le, ← restrict_Ioo_eq_restrict_Ioc, ← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [q15, q14, sub_pos.mpr ht.1, sub_pos.mpr ht.2, if_true, a, b,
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
    rw [htrans, q17 hs' ha hb, q14, if_pos hs']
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
  · rw [q14, if_neg (by simpa [sub_pos] using hs)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t _
    by_cases h : j < t
    · have h' : ¬ t < s := fun ht => hs (h.trans ht)
      simp [q14, sub_pos, h']
    · simp [q15, sub_pos, h]

private def q19 (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) :=
  {x | ∑ i, (x i) ^ 2 < s}

private lemma q20 (d : ℕ) (s : ℝ) :
    MeasurableSet (q19 d s) := by
  apply measurableSet_lt
  · fun_prop
  · exact measurable_const

private noncomputable def q21 (d : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in q19 d s, ∏ i, f (x i)

private lemma q22 {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma q23 {d : ℕ} {f : ℝ → ℝ} {C s : ℝ} (hf : Measurable f)
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |f t| ≤ C) (hs : s ≤ 8 / 3) :
    IntegrableOn (fun x : Fin d → ℝ => ∏ i, f (x i)) (q19 d s) := by
  have hsub : q19 d s ⊆ Set.pi univ (fun _ => Icc (-2 : ℝ) 2) := by
    intro x hx i _
    have hi := (q22 x i).trans_lt hx
    have habs : |x i| ≤ 2 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    exact abs_le.mp habs
  have hfin : volume (q19 d s) < ⊤ := by
    refine (measure_mono hsub).trans_lt ?_
    exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  refine (integrableOn_const (C := C ^ d) hfin.ne).mono' ?_ ?_
  · exact (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (q20 d s)] with x hx
    rw [Real.norm_eq_abs, Finset.abs_prod,
      show C ^ d = ∏ _i : Fin d, C by simp]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
      hC _ (((q22 x i).trans_lt hx).le.trans hs)

private lemma q24 {d : ℕ} {f : ℝ → ℝ} {C s : ℝ} (hf : Measurable f)
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |f t| ≤ C) (hs : s ≤ 8 / 3) :
    q21 (d + 1) f s = ∫ t : ℝ, f t * q21 d f (s - t ^ 2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
  have hi := (integrable_indicator_iff (q20 (d + 1) s)).2
    (q23 (d := d + 1) hf hC hs)
  let F : (Fin (d + 1) → ℝ) → ℝ := (q19 (d + 1) s).indicator
    (fun x => ∏ i, f (x i))
  have hi' : Integrable (F ∘ e.symm) ((volume : Measure ℝ).prod volume) :=
    (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hi
  rw [q21, ← integral_indicator (q20 _ _)]
  change (∫ x, F x ∂Measure.pi (fun _ => volume)) = _
  rw [← hm.symm.integral_comp' F]
  change (∫ z, (F ∘ e.symm) z ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ hi']
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [q21, ← integral_indicator (q20 _ _), ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hz : (e.symm (t, x)) 0 = t := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hsucc (i : Fin d) : (e.symm (t, x)) i.succ = x i := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hmem : e.symm (t, x) ∈ q19 (d + 1) s ↔ x ∈ q19 d (s - t ^ 2) := by
    simp only [q19, mem_ofPred_eq, Fin.sum_univ_succ, hz, hsucc]
    constructor <;> intro h <;> linarith
  by_cases hx : x ∈ q19 d (s - t ^ 2)
  · simp [F, indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), Fin.prod_univ_succ, hz, hsucc]
  · simp [F, indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]

private abbrev q25 := AddMonoidAlgebra ℝ (ℕ × ℕ)

private noncomputable def q26 (f : ℕ × ℕ → ℝ) : q25 →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun m => LinearMap.mulRight ℝ (f m)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma q27 (f : ℕ × ℕ → ℝ) (p : q25) :
    q26 f p = ∑ m ∈ p.coeff.support, p.coeff m * f m := rfl

@[simp] private lemma evaluateKernel_single (f : ℕ × ℕ → ℝ) (m : ℕ × ℕ) (c : ℝ) :
    q26 f (.single m c) = c * f m := by
  change (Finsupp.single m c).sum (fun a b => b * f a) = c * f m
  rw [Finsupp.sum_single_index (zero_mul _)]

private noncomputable def q28 (s : ℝ) := q26
  (fun m => q14 m.2 (s - (m.1 : ℝ)))

private noncomputable def q29 (x : ℝ) (m : ℕ × ℕ) : ℝ :=
  if x = 0 ∧ m = (0, 1) then (√Real.pi)⁻¹ else
    |x| * q15 m.2 (x ^ 2 - (m.1 : ℝ))

private noncomputable def q30 (x : ℝ) := q26 (q29 x)

private lemma q31 {m q : ℕ × ℕ} (hm : 0 < m.2) (s : ℝ) :
    (∫ x : ℝ, (|x| * q15 m.2 (x ^ 2 - (m.1 : ℝ))) *
      q14 q.2 (s - x ^ 2 - (q.1 : ℝ))) =
      q14 (m.2 + q.2) (s - ((m.1 + q.1 : ℕ) : ℝ)) := by
  have h := q18 (k := q.2) hm (j := (m.1 : ℝ)) (by positivity)
    (s - (q.1 : ℝ))
  have hr : s - ((m.1 + q.1 : ℕ) : ℝ) = s - (q.1 : ℝ) - (m.1 : ℝ) := by
    push_cast
    ring
  rw [hr, ← h]
  congr 1
  ext x
  rw [show s - x ^ 2 - (q.1 : ℝ) = s - (q.1 : ℝ) - x ^ 2 by ring]

private lemma q32 {m q : ℕ × ℕ} (hm : 0 < m.2) (s : ℝ) :
    Integrable (fun x : ℝ => (|x| * q15 m.2 (x ^ 2 - (m.1 : ℝ))) *
      q14 q.2 (s - x ^ 2 - (q.1 : ℝ))) := by
  by_cases hs : 0 < s - ((m.1 + q.1 : ℕ) : ℝ)
  · by_contra hn
    have he := q31 (q := q) hm s
    rw [integral_undef hn, q14, if_pos hs] at he
    exact (div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos (by positivity))).ne' he.symm
  · have he (x : ℝ) : (|x| * q15 m.2 (x ^ 2 - (m.1 : ℝ))) *
        q14 q.2 (s - x ^ 2 - (q.1 : ℝ)) = 0 := by
      by_cases hx : 0 < x ^ 2 - (m.1 : ℝ)
      · have hnx : ¬ 0 < s - x ^ 2 - (q.1 : ℝ) := by push_cast at hs; linarith
        simp [q14, hnx]
      · simp [q15, hx]
    simp_rw [he]
    exact integrable_zero _ _ _

private lemma q33 (p q : q25) (hp : ∀ m ∈ p.coeff.support, 0 < m.2) (s : ℝ) :
    (∫ x : ℝ, q30 x p * q28 (s - x ^ 2) q) = q28 s (p * q) := by
  have hchange : (fun x : ℝ => q30 x p * q28 (s - x ^ 2) q) =ᵐ[volume]
      (fun x => q26 (fun m => |x| * q15 m.2 (x ^ 2 - (m.1 : ℝ))) p *
        q28 (s - x ^ 2) q) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hn : x ≠ 0 := hx
    have he : q29 x = fun m => |x| * q15 m.2 (x ^ 2 - (m.1 : ℝ)) :=
      funext fun m => by simp [q29, hn]
    simp only [q30, he]
  rw [integral_congr_ae hchange]
  unfold q28
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, map_sum, evaluateKernel_single]
  simp_rw [q27, Finset.sum_mul, Finset.mul_sum]
  have hi (m : ℕ × ℕ) (hm : m ∈ p.coeff.support) (u : ℕ × ℕ) :
      Integrable (fun x : ℝ =>
          (p.coeff m * (|x| * q15 m.2 (x ^ 2 - (m.1 : ℝ)))) *
          (q.coeff u * q14 u.2 (s - x ^ 2 - (u.1 : ℝ)))) := by
    have h := (q32 (q := u) (hp m hm) s).const_mul (p.coeff m * q.coeff u)
    convert h using 1
    ext x
    ring
  rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ fun u _ => hi m hm u)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (fun u _ => hi m hm u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc
    _ = ∫ x : ℝ, (p.coeff m * q.coeff u) *
        ((|x| * q15 m.2 (x ^ 2 - (m.1 : ℝ))) *
          q14 u.2 (s - x ^ 2 - (u.1 : ℝ))) := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    _ = _ := by
      rw [integral_const_mul, q31 (q := u) (hp m hm)]
      rfl

private lemma q34 (p : q25) (hp : ∀ m ∈ p.coeff.support, 0 < m.2)
    (hf : Measurable (fun x => q30 x p)) {C : ℝ}
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |q30 t p| ≤ C) (d : ℕ) {s : ℝ} (hs : s ≤ 8 / 3) :
    q21 d (fun x => q30 x p) s = q28 s (p ^ d) := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def]
    simp only [q28, evaluateKernel_single, Prod.snd_zero, Prod.fst_zero, Nat.cast_zero,
      sub_zero, one_mul]
    by_cases h : 0 < s
    · have he : q19 0 s = univ := by ext x; simp [q19, h]
      have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) univ = 1
        rw [Measure.pi_univ]
        simp
      simp [q21, he, q14, h, measureReal_def, hv]
    · have he : q19 0 s = ∅ := by ext x; simp [q19, h]
      simp [q21, he, q14, h]
  | succ d ih =>
    rw [q24 hf hC hs, pow_succ']
    have he (t : ℝ) := ih ((sub_le_self s (sq_nonneg t)).trans hs)
    simp_rw [he]
    exact q33 p (p ^ d) hp s

open scoped Pointwise

private lemma q35 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma q36 (d : ℕ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    q21 d f (r ^ 2) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, ∏ i, f (x i) := by
  rw [q21, ← integral_indicator (q20 d _),
    ← integral_indicator measurableSet_ball,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : WithLp.toLp 2 x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r ↔
      x ∈ q19 d (r ^ 2) := by
    rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le (by decide : (2 : ℕ) ≠ 0),
      q35]
    rfl
  by_cases hx : x ∈ q19 d (r ^ 2)
  · rw [indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mp hx)]

private lemma q37 {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      (√Real.pi) ^ d * q14 d (r ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity), q14, if_pos (sq_pos_of_pos hr),
    ← Real.rpow_natCast_mul hr.le,
    show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring,
    Real.rpow_natCast]
  ring

private lemma q38 (length d : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, q0 length d x) =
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
  have h₁ := he (q0 length d) (q4 length d hr)
  have h₂ := he (fun _ => 1) (fun _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h₂
  rw [h₁, h₂, q1, ← Measure.real_def]
  change _ = (∫ x in B, q0 length d x) / volume.real B * (r ^ d * volume.real B)
  field_simp

private noncomputable def q39 (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma q40 (t : ℝ) : 0 ≤ q39 t := le_max_left _ _

private lemma q41 (t : ℝ) : q39 t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

private lemma q42 {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {ε : ℝ}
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

private lemma q43 {d length : ℕ} {a b C ε : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ^ 2 ≤ 8 / 3) (hf : Measurable f)
    (hC : ∀ t, t ^ 2 ≤ 8 / 3 → |f t| ≤ C) (hε : 0 ≤ ε)
    (ht : ∀ t, t ^ 2 ≤ b ^ 2 → q39 t ≤ f t ∧ f t ≤ 1 ∧ f t ≤ q39 t + ε) :
    let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) b) -
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) a)
    let W := q21 d f (b ^ 2) - q21 d f (a ^ 2)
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
        (q19 d (r ^ 2)).indicator (fun x => ∏ i, f (x i)) := by
      ext x
      have hh : e x ∈ ball (0 : E) r ↔ x ∈ q19 d (r ^ 2) := by
        rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le
          (by decide : (2 : ℕ) ≠ 0), q35]
        rfl
      by_cases hx : x ∈ q19 d (r ^ 2)
      · rw [Function.comp_apply, indicator_of_mem (hh.mpr hx), indicator_of_mem hx]
        rfl
      · rw [Function.comp_apply, indicator_of_notMem (mt hh.mp hx), indicator_of_notMem hx]
    change Integrable ((ball (0 : E) r).indicator F ∘ e) volume
    rw [he, integrable_indicator_iff (q20 _ _)]
    exact q23 hf hC hr3
  have hc : IntegrableOn (q0 length d) (ball (0 : E) b) := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      (q5 length d).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (q2 _ _ x)]
    exact q3 _ _ x
  have hv : volume.real A = volume.real (ball (0 : E) b) - volume.real (ball (0 : E) a) := by
    have h := setIntegral_sdiff (μ := (volume : Measure E)) (f := fun _ : E => (1 : ℝ))
      measurableSet_ball (integrableOn_const measure_ball_lt_top.ne) hsub
    simpa [A, setIntegral_const] using h
  have hw : (∫ x in A, F x) = q21 d f (b ^ 2) - q21 d f (a ^ 2) := by
    rw [setIntegral_sdiff measurableSet_ball (hi hb' hb) hsub,
      q36 d f hb', q36 d f ha]
  have hcond : (∫ x in A, q0 length d x) = fitProbability length d * volume.real A := by
    rw [setIntegral_sdiff measurableSet_ball hc hsub,
      q38 length d hb', q38 length d ha, hv, mul_sub]
  have hratio (x : E) (hx : x ∈ A) :
      0 < ‖x‖ ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
    have h₁ := mem_ball_zero_iff.mp hx.1
    have h₂ : a ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (mem_ball_zero_iff.mpr h)
    exact ⟨ha.trans_le h₂, h₂, h₁.le⟩
  have hcoord (x : E) (hx : x ∈ A) (i : Fin d) : (x i) ^ 2 ≤ b ^ 2 := by
    calc
      _ ≤ ∑ j : Fin d, (x j) ^ 2 := q22 (fun j => x j) i
      _ = ‖x‖ ^ 2 := (q35 x).symm
      _ ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hratio x hx).2.2 _
  have hind₁ : IntegrableOn F A := (hi hb' hb).mono_set sdiff_subset
  have hind₂ : IntegrableOn (q0 length d) A := hc.mono_set sdiff_subset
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
      have htc : (∏ i : Fin d, q39 (x i)) ≤ q0 length d x := by
        unfold q0
        refine Finset.prod_le_prod (fun i _ => q40 (x i)) (fun i _ => ?_)
        apply max_le_max le_rfl
        have hh : (length : ℝ) * |x i| / (10 * ‖x‖) ≤ |x i| := by
          apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hr.1)).2
          nlinarith [mul_le_mul_of_nonneg_right (hl.trans hr.2.1) (abs_nonneg (x i))]
        linarith
      have hprod := q42 Finset.univ (fun i => f (x i)) (fun i => q39 (x i)) hε
        (fun i _ => ⟨(q40 _).trans (ht' i).1, (ht' i).2.1⟩)
        (fun i _ => ⟨q40 _, q41 _⟩) (fun i _ => (ht' i).2.2)
      rw [Finset.card_univ, Fintype.card_fin] at hprod
      exact hprod.trans (add_le_add_left htc _))
    change (∫ x in A, F x) ≤ ∫ x in A, q0 length d x + (d : ℝ) * ε at h
    rw [integral_add hind₂ hconst, hcond, setIntegral_const, smul_eq_mul, mul_comm
      (volume.real A) (d * ε), ← add_mul] at h
    exact h
  · intro hl
    refine setIntegral_mono_on hind₂ hind₁ hA fun x hx => ?_
    have hr := hratio x hx
    unfold q0 F
    refine Finset.prod_le_prod (fun _ _ => le_max_left _ _) fun i _ => ?_
    refine le_trans (max_le_max le_rfl ?_) (ht _ (hcoord x hx i)).1
    have hh : |x i| ≤ (length : ℝ) * |x i| / (10 * ‖x‖) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hr.1)).2
      nlinarith [mul_le_mul_of_nonneg_right (hr.2.2.trans hl) (abs_nonneg (x i))]
    linarith

private def q44 : ℕ → ℚ
  | 0 => 1
  | n + 1 => q44 n * ((n : ℚ) + 1 / 2) / ((n : ℚ) + 1)

private lemma q45 (n : ℕ) :
    (q44 n : ℝ) = Ring.multichoose (1 / 2 : ℝ) n := by
  induction n with
  | zero => simp [q44]
  | succ n ih =>
    push_cast [q44]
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

private lemma q46 (n : ℕ) : 0 ≤ (q44 n : ℝ) ∧ (q44 n : ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [q44]
  | succ n ih =>
    push_cast [q44]
    constructor
    · exact div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity)
    · apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_right ih.2 (by positivity : 0 ≤ (n : ℝ) + 1 / 2)
      linarith

private lemma q47 {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => (q44 n : ℝ) * z ^ n) (1 / √(1 - z)) := by
  have he : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_one] using hz
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum he
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    ← Ring.multichoose_eq, ← q45, Real.sqrt_eq_rpow] using h

private lemma q48 {z : ℝ} (hz : |z| ≤ 1 / 2) (N : ℕ) :
    |1 / √(1 - z) - ∑ j ∈ Finset.range N, (q44 j : ℝ) * z ^ j|
      ≤ 2 * (1 / 2 : ℝ) ^ N := by
  let f : ℕ → ℝ := fun n => (q44 n : ℝ) * z ^ n
  have hf : HasSum f (1 / √(1 - z)) := q47 (hz.trans_lt (by norm_num))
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
      rw [Real.norm_eq_abs, show f (j + N) = (q44 (j + N) : ℝ) * z ^ (j + N) by rfl,
        abs_mul, abs_of_nonneg (q46 _).1, abs_pow]
      exact (mul_le_of_le_one_left (by positivity) (q46 _).2).trans
        (pow_le_pow_left₀ (abs_nonneg z) hz _)
    _ = _ := by
      simp only [pow_add, tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private noncomputable def q49 (sharp : Bool) : Polynomial ℚ :=
  if sharp then
    Polynomial.C (1 + 1 / 2 ^ 35) -
      Polynomial.C (3 / 4) * ∑ j ∈ Finset.range 36, Polynomial.C (q44 j) *
        (Polynomial.C (7 / 16) - Polynomial.C (9 / 16) * Polynomial.X) ^ j
  else Polynomial.C (1 / 2) * Polynomial.X

private lemma q50 (sharp : Bool) : (q49 sharp).natDegree < 36 := by
  cases sharp
  · norm_num [q49, Polynomial.natDegree_mul]
  · have hbase : (Polynomial.C (7 / 16 : ℚ) - Polynomial.C (9 / 16) * Polynomial.X).natDegree ≤ 1 := by
      calc
        _ ≤ max (Polynomial.C (7 / 16 : ℚ)).natDegree
          (Polynomial.C (9 / 16 : ℚ) * Polynomial.X).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by norm_num [Polynomial.natDegree_mul]
    have hp : (∑ j ∈ Finset.range 36, Polynomial.C (q44 j) *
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

private noncomputable def q51 (sharp : Bool) (j : ℕ) : ℚ := (q49 sharp).coeff j

private noncomputable def q52 (sharp : Bool) (y : ℝ) : ℝ :=
  (q49 sharp).eval₂ (Rat.castHom ℝ) y

private lemma q53 (sharp : Bool) (y : ℝ) :
    q52 sharp y = ∑ j ∈ Finset.range 36, (q51 sharp j : ℝ) * y ^ j := by
  unfold q52 q51
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow' (q49 sharp) (q50 sharp)]
  simp [Polynomial.eval₂_finsetSum]

private lemma q54 {t : ℝ} (h₁ : 1 ≤ t) (h₂ : t ≤ 8 / 3) :
    1 - 1 / √t ≤ q52 true (t - 1) ∧
      q52 true (t - 1) ≤ 1 - 1 / √t + 1 / 2 ^ 34 := by
  let z : ℝ := 1 - (9 / 16) * t
  have hz : |z| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hroot : √(1 - z) = (3 / 4) * √t := by
    rw [show 1 - z = (9 / 16) * t by dsimp [z]; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 16)]
    norm_num
  have hpos : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have he : 1 / √t = (3 / 4) * (1 / √(1 - z)) := by rw [hroot]; field_simp
  have hpoly : q52 true (t - 1) = 1 + 1 / 2 ^ 35 -
      (3 / 4) * ∑ j ∈ Finset.range 36, (q44 j : ℝ) * z ^ j := by
    simp only [q52, q49, if_true, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Rat.coe_castHom, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    rw [show (7 : ℝ) / 16 - 9 / 16 * (t - 1) = z by dsimp [z]; ring]
  rw [hpoly, he]
  have h := abs_le.mp (q48 hz 36)
  constructor <;> linarith

private lemma q55 {t : ℝ} (ht : 1 ≤ t) :
    1 - 1 / √t ≤ q52 false (t - 1) := by
  have hs : 1 ≤ √t := by simpa using Real.sqrt_le_sqrt ht
  have he := Real.sq_sqrt (by linarith : 0 ≤ t)
  have hprod : 0 ≤ (√t - 1) ^ 2 * (√t + 2) := by positivity
  have hp : 0 < √t := by linarith
  change 1 - 1 / √t ≤ q52 false (t - 1)
  have hr : q52 false (t - 1) = (t - 1) / 2 := by simp [q52, q49]; ring
  rw [hr]
  apply (le_of_mul_le_mul_right · hp)
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith [congrArg (fun z : ℝ => z * √t) he]

private def q56 (sharp : Bool) : ℕ := if sharp then 36 else 2

private lemma q57 (sharp : Bool) :
    (q49 sharp).natDegree < q56 sharp := by
  cases sharp
  · norm_num [q56, q49, Polynomial.natDegree_mul]
  · exact q50 true

private lemma q58 (sharp : Bool) (y : ℝ) :
    q52 sharp y = ∑ j ∈ Finset.range (q56 sharp), (q51 sharp j : ℝ) * y ^ j := by
  unfold q52 q51
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow' (q49 sharp) (q57 sharp)]
  simp [Polynomial.eval₂_finsetSum]

private noncomputable def q59 : q25 :=
  .single (0, 1) √Real.pi + .single (0, 2) (-1)

private noncomputable def q60 (sharp : Bool) : q25 :=
  ∑ j ∈ Finset.range (q56 sharp),
    .single (1, 2*j+2) ((q51 sharp j : ℝ) * j.factorial)

private noncomputable def q61 (sharp : Bool) : q25 := q59 + q60 sharp

private noncomputable def q62 (sharp : Bool) (x : ℝ) : ℝ :=
  1 - |x| + if 1 < x ^ 2 then |x| * q52 sharp (x ^ 2 - 1) else 0

private lemma q63 (x : ℝ) : q29 x (0, 1) = (√Real.pi)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, q29]
  · have hs : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    simp only [q29, hx, false_and, if_false, q15, Nat.cast_zero,
      Nat.cast_one, sub_zero, if_pos hs, Real.Gamma_one_half_eq]
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
    have hn : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp

private lemma q64 (x : ℝ) : q29 x (0, 2) = |x| := by
  by_cases hx : x = 0
  · simp [hx, q29, q15]
  · have hs : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    norm_num [q29, hx, q15, hs]

private lemma q65 (x : ℝ) (j : ℕ) :
    q29 x (1, 2*j+2) =
      if 1 < x ^ 2 then |x| * (x ^ 2 - 1) ^ j / (j.factorial : ℝ) else 0 := by
  have hn : (↑(2*j+2) : ℝ) / 2 = (j : ℝ) + 1 := by push_cast; ring
  simp only [q29, Prod.mk.injEq, one_ne_zero, false_and, and_false, if_false, q15,
    Prod.fst, Prod.snd, Nat.cast_one, hn, add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial, sub_pos]
  split <;> rename_i h
  · ring
  · simp

private lemma q66 (sharp : Bool) (x : ℝ) :
    q30 x (q61 sharp) = q62 sharp x := by
  simp only [q30, q61, q59, q60, map_add, map_sum,
    evaluateKernel_single, q63, q64]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', neg_one_mul, ← sub_eq_add_neg, q62]
  congr 1
  by_cases hx : 1 < x ^ 2
  · rw [if_pos hx, q58, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    rw [q65, if_pos hx]
    field_simp
    <;> ring
  · simp [q65, hx]

private lemma q67 (sharp : Bool) : Measurable (q62 sharp) := by
  unfold q62
  simp_rw [q58]
  apply Measurable.add (by fun_prop)
  apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

private lemma q68 (sharp : Bool) {x : ℝ} (hx : x ^ 2 ≤ 8 / 3) :
    q39 x ≤ q62 sharp x ∧ q62 sharp x ≤ 1 ∧
      q62 sharp x ≤ q39 x + (if sharp then 1 / 2 ^ 33 else 1) := by
  by_cases ht : 1 < x ^ 2
  · have ha : 1 < |x| := by nlinarith [sq_abs x, abs_nonneg x]
    have h2 : |x| ≤ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hroot : √(x ^ 2) = |x| := Real.sqrt_sq_eq_abs _
    have hid : |x| * (1 - 1 / |x|) = |x| - 1 := by
      field_simp [ha.ne']
    have htent : q39 x = 0 := max_eq_left (by linarith)
    rw [q62, if_pos ht, htent]
    cases sharp
    · have h := q55 ht.le
      rw [hroot] at h
      have hl := mul_le_mul_of_nonneg_left h (abs_nonneg x)
      rw [hid] at hl
      have hp : q52 false (x ^ 2 - 1) ≤ 1 := by
        simp [q52, q49]
        linarith
      have hu := mul_le_mul_of_nonneg_left hp (abs_nonneg x)
      norm_num at hu ⊢
      constructor <;> linarith
    · obtain ⟨hl, hu⟩ := q54 ht.le hx
      rw [hroot] at hl hu
      have hl' := mul_le_mul_of_nonneg_left hl (abs_nonneg x)
      have hu' := mul_le_mul_of_nonneg_left hu (abs_nonneg x)
      rw [hid] at hl'
      rw [mul_add, hid] at hu'
      norm_num at hu'
      refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · have ha : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, le_of_not_gt ht]
    have he : q62 sharp x = q39 x := by
      simp [q62, q39, ht, max_eq_right (sub_nonneg.mpr ha)]
    rw [he]
    refine ⟨le_rfl, q41 x, le_add_of_nonneg_right ?_⟩
    cases sharp <;> norm_num

private lemma q69 {m : ℕ × ℕ} (hm : m ∈ q59.coeff.support) : m.2 > 0 := by
  by_contra hn
  have he : m ≠ (0, 1) ∧ m ≠ (0, 2) := by
    constructor <;> rintro rfl <;> simp at hn
  simpa [q59, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he.1, he.2,
    Ne.symm he.1, Ne.symm he.2] using hm

private lemma q70 {sharp : Bool} {m : ℕ × ℕ} (hm : m ∈ (q60 sharp).coeff.support) :
    m.1 = 1 ∧ 0 < m.2 := by
  by_contra hn
  have h : ∀ j : ℕ, (1, 2*j+2) ≠ m := by
    intro j he
    subst m
    exact hn ⟨rfl, by omega⟩
  have hz : (q60 sharp).coeff m = 0 := by
    simp [q60, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply, fun j => (h j).symm]
  exact (Finsupp.mem_support_iff.mp hm) hz

private lemma q71 (sharp : Bool) (d : ℕ) {s : ℝ} (hs : s ≤ 8 / 3) :
    q21 d (q62 sharp) s = q28 s ((q61 sharp) ^ d) := by
  rw [show q62 sharp = fun x => q30 x (q61 sharp) from
    (funext (q66 sharp)).symm]
  refine q34 _ ?_ ?_ (C := 1) ?_ _ hs
  · intro m hm
    have hh := Finsupp.support_add (g₁ := q59.coeff) (g₂ := (q60 sharp).coeff)
      (by simpa only [q61, AddMonoidAlgebra.coeff_add] using hm : m ∈ _)
    rcases Finset.mem_union.mp hh with h | h
    · exact q69 h
    · exact (q70 h).2
  · simpa only [q66] using q67 sharp
  · intro x hx
    obtain ⟨hl, hu, _⟩ := q68 sharp hx
    rw [q66, abs_of_nonneg ((q40 _).trans hl)]
    exact hu

private lemma q72 {d : ℕ} (hd : 0 < d) (length : ℕ) (g : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), q0 length d x * g ‖x‖) =
      fitProbability length d * ∫ x : EuclideanSpace ℝ (Fin d), g ‖x‖ := by
  have h := q11 hd (fun _ => (1 : ℝ)) g (fun _ _ _ => rfl)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  have hV : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ ≠ 0 := by
    have hg := q11 hd (fun _ => (1 : ℝ)) (fun r => Real.exp (-r ^ 2))
      (fun _ _ _ => rfl)
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, q12] at hg
    intro hz
    rw [hz, zero_mul] at hg
    have hh : 0 < (√Real.pi) ^ d := by positivity
    exact hh.ne' hg
  rw [q11 hd (q0 length d) g (fun r hr x => q4 length d hr x),
    q10 length d hd, h]
  field_simp

private lemma q73 (d : ℕ) (f : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f (x i)) * Real.exp (- ‖x‖ ^ 2)) =
      (∫ t : ℝ, f t * Real.exp (-t ^ 2)) ^ d := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have h (x : Fin d → ℝ) :
      (∏ i : Fin d, f ((WithLp.toLp 2 x) i)) * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2) =
        ∏ i : Fin d, f (x i) * Real.exp (-(x i) ^ 2) := by
    rw [q35, ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  simp_rw [h]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun x : ℝ => f x * Real.exp (-x ^ 2)))

private lemma q74 (d : ℕ) {f : ℝ → ℝ}
    (hf : Integrable fun t : ℝ => f t * Real.exp (-t ^ 2)) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => (∏ i : Fin d, f (x i)) * Real.exp (- ‖x‖ ^ 2) := by
  apply ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp
  convert Integrable.fintype_prod (ι := Fin d) (μ := fun _ => volume) (fun _ => hf) using 1
  ext x
  simp only [Function.comp_apply, q35, ← Finset.sum_neg_distrib, Real.exp_sum,
    Finset.prod_mul_distrib]
  rfl

private lemma q75 (d : ℕ) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => Real.exp (- ‖x‖ ^ 2) := by
  have h : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  simpa using q74 d (f := fun _ => 1) (by simpa using h)

private lemma q76 {d : ℕ} (hd : 81 ≤ d) :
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
  have hg := q75 d
  have hscale : Integrable (fun x : E => Real.exp (- ‖a • x‖ ^ 2)) := by
    exact (integrable_comp_smul_iff volume (fun x : E => Real.exp (-‖x‖ ^ 2)) ha.ne').2 hg
  have hA := integral_mono_of_nonneg (μ := volume) (f := fun x : E =>
      (ball (0 : E) R)ᶜ.indicator (fun x => Real.exp (- ‖x‖ ^ 2)) x)
      (g := fun x => Real.exp (- R ^ 2 / 4) * Real.exp (- ‖a • x‖ ^ 2))
      (Filter.Eventually.of_forall fun x => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x)
      (hscale.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  · rw [integral_indicator measurableSet_ball.compl, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun x : E => Real.exp (-‖x‖ ^ 2)) a (hR := ha.le),
      show Module.finrank ℝ E = d by simp [E], smul_eq_mul, q12] at hA
    have hsplit := integral_add_compl (s := ball (0 : E) R) measurableSet_ball hg
    rw [q12] at hsplit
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

private lemma q77 {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) :
    (∫ x : ℝ, q39 (c * x) * Real.exp (-x ^ 2)) ≤ √Real.pi * (1 - c / 2) := by
  let A := Iio ((1 / c) ^ 2)
  have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have ht : Integrable (fun x : ℝ => q39 (c * x) * Real.exp (-x ^ 2)) :=
    hg.bdd_mul (by unfold q39; fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q40 _)]
      exact q41 _)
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
  have hle : (∫ x : ℝ, F x) ≤ ∫ x : ℝ, Real.exp (-x ^ 2) - q39 (c * x) * Real.exp (-x ^ 2) := by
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
      simp only [F, indicator_of_mem hx, q39, abs_mul, abs_of_pos hc,
        max_eq_right (sub_nonneg.mpr hcx')]
      exact le_of_eq (by ring)
    · simp only [F, indicator_of_notMem hx, mul_zero, ge_iff_le]
      exact sub_nonneg.mpr (mul_le_of_le_one_left (Real.exp_nonneg _) (q41 _))
  have hF : (∫ x : ℝ, F x) = c * (1 - Real.exp (- ((1 / c) ^ 2))) := by
    rw [show F = _ from rfl, integral_const_mul, q16]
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

private lemma q78 {length d : ℕ} (hl : 1 ≤ length) (hl' : length ≤ 16) (hd : 81 ≤ d) :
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
  have htw : Integrable (fun x : ℝ => q39 (c * x) * Real.exp (-x ^ 2)) := by
    have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    exact hg.bdd_mul (by unfold q39; fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (q40 _)]
      exact q41 _)
  have hi : Integrable (fun x : E => q0 length d x * W ‖x‖) := by
    apply (q75 d).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((q5 length d).mul (show Measurable (fun x : E => W ‖x‖) by
        apply Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        · fun_prop
        · exact measurable_const)).aestronglyMeasurable
    · by_cases hx : ‖x‖ < R
      · dsimp only [W]
        rw [if_pos hx, Real.norm_of_nonneg (mul_nonneg (q2 _ _ _) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (q3 _ _ _)
      · simpa [W, hx] using Real.exp_nonneg (-‖x‖ ^ 2)
  have h := integral_mono hi (q74 d htw) (g := fun x : E =>
    (∏ i, q39 (c * x i)) * Real.exp (- ‖x‖ ^ 2)) fun x => ?_
  · rw [q72 hd0, q73 d (fun x => q39 (c * x))] at h
    have hW : (fun x : E => W ‖x‖) = (ball (0 : E) R).indicator (fun x => Real.exp (- ‖x‖ ^ 2)) := by
      ext x
      simp [W, indicator, mem_ball_zero_iff]
    rw [hW, integral_indicator measurableSet_ball] at h
    have hp := mul_le_mul_of_nonneg_left (q76 hd) (q6 length d)
    have hnon : 0 ≤ ∫ t : ℝ, q39 (c * t) * Real.exp (-t ^ 2) :=
      integral_nonneg fun x => mul_nonneg (q40 _) (Real.exp_nonneg _)
    have hb := pow_le_pow_left₀ hnon (q77 hc hc') d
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
      · simp [hx, q0, q39]
      · unfold q0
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
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => q40 _) (Real.exp_nonneg _)

private def q79 (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

private lemma q80 (n k : ℕ) : q79 n k = n.choose k := by
  by_cases hk : k ≤ n
  · rw [q79, if_pos hk, Nat.choose_eq_factorial_div_factorial hk]
  · simp [q79, hk, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private lemma q81 {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    (x + y) ^ n = ∑ i ∈ Finset.range (n + 1), x ^ (n-i) * y ^ i * (n.choose i : R) := by
  rw [add_comm x y, add_pow]
  simp_rw [mul_comm (y ^ _) (x ^ _)]

private def q82 (sharp : Bool) (j : ℕ) : ℚ :=
  if sharp then
    (if j = 0 then 1 + 1 / 2 ^ 35 else 0) -
      (3 / 4) * ∑ k ∈ Finset.range 36, q44 k *
        ((q79 k j : ℚ) * (7 / 16) ^ (k-j) * (-(9 / 16)) ^ j)
  else if j = 1 then 1 / 2 else 0

private lemma q83 (a b : ℚ) (k j : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff j =
      (q79 k j : ℚ) * a ^ (k-j) * b ^ j := by
  have he (i : ℕ) :
      Polynomial.C a ^ (k-i) * (Polynomial.C b * Polynomial.X) ^ i *
          (k.choose i : Polynomial ℚ) =
      Polynomial.C (a ^ (k-i) * b ^ i * k.choose i) * Polynomial.X ^ i := by
    rw [mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, ← Polynomial.C_eq_natCast]
    rw [mul_comm _ (Polynomial.C (k.choose i : ℚ)), ← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [q81]
  simp_rw [he, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : j ≤ k
  · rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr (by omega : j < k + 1), q80]
    ring
  · rw [Finset.sum_ite_eq]
    simp [q79, hk, show j ∉ Finset.range (k+1) by simp; omega]

private lemma q84 (sharp : Bool) (j : ℕ) :
    q82 sharp j = q51 sharp j := by
  cases sharp
  · simp [q82, q51, q49, Polynomial.coeff_X, eq_comm (a := j)]
  · simp only [q82, q51, q49, if_true, Polynomial.coeff_sub,
      Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg, q83]

private def q85 (sharp : Bool) (j : ℕ) : ℚ :=
  if j < q56 sharp then q82 sharp j * j.factorial else 0

private def q86 (sharp : Bool) (b : ℕ) : ℕ := if b = 0 then 1 else b * (q56 sharp - 1) + 1

private def q87 (sharp : Bool) (b j : ℕ) : ℚ :=
  if b = 0 then if j = 0 then 1 else 0
  else if b = 1 then q85 sharp j
  else ∑ i ∈ Finset.range (j+1), q85 sharp i * q85 sharp (j-i)

private def q88 : Array ℚ := #[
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

private def q89 : Array ℚ := #[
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
private lemma q90 :
    (List.range 36).all (fun j => decide (q88[j]! = q85 true j)) = true := by
  decide +kernel

private def q91 (sharp : Bool) (j : ℕ) : ℚ :=
  if sharp then if j < 36 then q88[j]! else 0
  else q85 false j

private lemma q92 (sharp : Bool) (j : ℕ) :
    q91 sharp j = q85 sharp j := by
  cases sharp
  · rfl
  · by_cases hj : j < 36
    · simpa [q91, hj] using
        (of_decide_eq_true (List.all_eq_true.mp q90 j (List.mem_range.mpr hj)))
    · simp [q91, q85, q56, hj]

private def q93 (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j+1), q91 true i * q91 true (j-i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q94 :
    (List.range 71).all (fun j => decide (q89[j]! = q93 j)) = true := by
  decide +kernel

private def q95 (sharp : Bool) (b j : ℕ) : ℚ :=
  if sharp then
    if b = 0 then if j = 0 then 1 else 0
    else if b = 1 then q91 true j
    else q89[j]!
  else q87 false b j

private lemma q96 (sharp : Bool) {b j : ℕ} (hb : b < 3)
    (hj : j < q86 sharp b) : q95 sharp b j = q87 sharp b j := by
  cases sharp
  · rfl
  · interval_cases b
    · rfl
    · simp [q95, q87, q92]
    · have h : j < 71 := by simpa [q86, q56] using hj
      have hh := of_decide_eq_true
        (List.all_eq_true.mp q94 j (List.mem_range.mpr h))
      simpa [q95, q87, q93, q92] using hh

private noncomputable def q97 (sharp : Bool) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (q56 sharp), Polynomial.C (q85 sharp j) * Polynomial.X ^ j

private lemma q98 (sharp : Bool) (j : ℕ) :
    (q97 sharp).coeff j = q85 sharp j := by
  rw [q97, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < q56 sharp
  · simp [Finset.mem_range, hj]
  · simp [Finset.mem_range, hj, q85]

private lemma q99 (sharp : Bool) :
    (q97 sharp).natDegree ≤ q56 sharp - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply Polynomial.natDegree_mul_le.trans
  simpa using Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)

private lemma q100 (sharp : Bool) {b : ℕ} (hb : b < 3) (j : ℕ) :
    ((q97 sharp) ^ b).coeff j = q87 sharp b j := by
  interval_cases b
  · simp [q87, Polynomial.coeff_one]
  · simp [q87, q98]
  · simp only [q87, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, if_false]
    rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [q98]

private noncomputable def q101 : q25 :=
  AddMonoidAlgebra.single (0, 2) 1

private noncomputable def q102 : q25 :=
  AddMonoidAlgebra.single (1, 2) 1

private lemma q103 (sharp : Bool) :
    q60 sharp = q102 * (q97 sharp).eval₂ (algebraMap ℚ q25) q101 := by
  rw [q97, Polynomial.eval₂_finsetSum, Finset.mul_sum, q60]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hscalar : algebraMap ℚ q25 (q85 sharp j) =
      AddMonoidAlgebra.single (0, 0) (q85 sharp j : ℝ) := by
    simp [show (0 : ℕ × ℕ) = (0, 0) by rfl]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    hscalar, q101, q102, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  simp [q85, Finset.mem_range.mp hj, q84, mul_comm, add_comm]

private lemma q104 (sharp : Bool) (b : ℕ) :
    (q60 sharp) ^ b =
      ∑ j ∈ Finset.range (q86 sharp b),
        AddMonoidAlgebra.single (b, 2*b + 2*j) ((((q97 sharp)^b).coeff j) : ℝ) := by
  have hdeg : ((q97 sharp)^b).natDegree < q86 sharp b := by
    by_cases h : b = 0
    · simp [h, q86]
    · rw [q86, if_neg h, Polynomial.natDegree_pow]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left b (q99 sharp))
  have hs := Polynomial.as_sum_range_C_mul_X_pow' ((q97 sharp)^b) hdeg
  rw [q103, mul_pow, ← Polynomial.eval₂_pow]
  conv_lhs => rw [hs]
  rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hscalar (q : ℚ) : algebraMap ℚ q25 q = AddMonoidAlgebra.single (0, 0) (q : ℝ) := by
    simp [show (0 : ℕ × ℕ) = (0, 0) by rfl]
  rw [hscalar, q102, q101, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  simp only [one_pow, one_mul, mul_one]
  congr 1
  change (b * 1 + (0 + j * 0), b * 2 + (0 + j * 2)) = (b, 2 * b + 2 * j)
  simp [mul_comm]

private lemma q105 (k : ℕ) :
    q59 ^ k = ∑ i ∈ Finset.range (k+1),
      AddMonoidAlgebra.single (0, k+i)
        ((√Real.pi) ^ (k-i) * (-1 : ℝ) ^ i * (q79 k i : ℝ)) := by
  rw [q59, q81]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, q80]
  have hn : (↑(k.choose i) : q25) = AddMonoidAlgebra.single (0, 0) (k.choose i : ℝ) := by
    simp [AddMonoidAlgebra.natCast_def, show (0 : ℕ × ℕ) = (0, 0) by rfl]
  rw [hn, AddMonoidAlgebra.single_mul_single]
  congr 1
  change ((k-i)*0 + i*0 + 0, (k-i)*1 + i*2 + 0) = (0,k+i)
  simp only [mul_zero, mul_one, add_zero]
  congr 1
  omega

private lemma q106 (sharp : Bool) (d : ℕ) {s : ℝ} (hs : s ≤ 8 / 3) :
    q28 s ((q61 sharp)^d) =
      ∑ b ∈ Finset.range (min d 2 + 1), ∑ i ∈ Finset.range (d-b+1),
        ∑ j ∈ Finset.range (q86 sharp b),
          (q79 d b : ℝ) * (q79 (d-b) i : ℝ) * (-1 : ℝ)^i *
          (√Real.pi)^(d-b-i) * (q87 sharp b j : ℝ) *
          q14 (d-b+i+ (2*b+2*j)) (s-b) := by
  rw [q61, q81, map_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega : min d 2 + 1 ≤ d + 1)) ?_).symm.trans ?_
  · intro b hb hnb
    have hb' : b ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have h3 : 3 ≤ b := by
      simp only [Finset.mem_range] at hnb
      omega
    rw [q105, q104, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : (↑(d.choose b) : q25) = AddMonoidAlgebra.single (0, 0) (d.choose b : ℝ) := by
      simp [AddMonoidAlgebra.natCast_def, show (0 : ℕ × ℕ) = (0, 0) by rfl]
    rw [hn, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      q28, evaluateKernel_single]
    have hcast : (3 : ℝ) ≤ b := by exact_mod_cast h3
    simp [q14, show ¬0 < s - (b : ℝ) by linarith]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < 3 := by have := Finset.mem_range.mp hb; omega
    rw [q105, q104, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn : (↑(d.choose b) : q25) = AddMonoidAlgebra.single (0, 0) (d.choose b : ℝ) := by
      simp [AddMonoidAlgebra.natCast_def, show (0 : ℕ × ℕ) = (0, 0) by rfl]
    rw [hn, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, q28,
      evaluateKernel_single, q100 sharp hb']
    simp only [Prod.mk_add_mk, zero_add, add_zero, q80]
    congr 1 <;> ring

private def q107 : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | n + 2 => q107 n * (2 / (n + 2 : ℚ))

private lemma q108 (n : ℕ) : 0 < q107 n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [q107]
  | one => norm_num [q107]
  | more n hn _ =>
    rw [q107]
    exact mul_pos hn (by positivity)

private lemma q109 (n : ℕ) :
    (q107 n : ℝ) * Real.Gamma ((n : ℝ) / 2 + 1) = (√Real.pi) ^ (n % 2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [q107]
  | one =>
    rw [show (↑(1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    norm_num [q107]
    ring
  | more n hn _ =>
    rw [q107]
    push_cast
    rw [show ((n : ℝ) + 2) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity),
      show (n + 2) % 2 = n % 2 by omega, ← hn]
    calc
      _ = ((2 : ℝ) / ((n : ℝ) + 2) * ((n : ℝ) / 2 + 1)) *
          ((q107 n : ℝ) * Real.Gamma ((n : ℝ) / 2 + 1)) := by ring
      _ = _ := by
        have h : (2 : ℝ) / ((n : ℝ) + 2) * ((n : ℝ) / 2 + 1) = 1 := by
          field_simp
          <;> ring
        rw [h, one_mul]

private lemma q110 {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (√s) ^ n = s ^ (n / 2) * (√s) ^ (n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega]
  rw [pow_add, pow_mul, Real.sq_sqrt hs]

private noncomputable def q111 (s : ℝ) (n a : ℕ) : ℝ :=
  if 0 < s then (q107 n : ℝ) * s ^ (n / 2) *
    (√s) ^ (n % 2) * Real.pi ^ (a / 2) else 0

private lemma q112 (s : ℝ) {n a : ℕ} (hpar : n % 2 = a % 2) :
    q111 s n a = (√Real.pi) ^ a * q14 n s := by
  by_cases hs : 0 < s
  · rw [q111, q14, if_pos hs, if_pos hs,
      show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring, Real.rpow_mul hs.le,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast,
      q110 hs.le n, q110 Real.pi_nonneg a, ← hpar]
    have hG := (Real.Gamma_pos_of_pos (show 0 < (n : ℝ) / 2 + 1 by positivity)).ne'
    rw [show (1 / 2 : ℝ) * n + 1 = (n : ℝ) / 2 + 1 by ring]
    simp only [← mul_div_assoc]
    apply (eq_div_iff hG).2
    calc
      _ = ((q107 n : ℝ) * Real.Gamma ((n : ℝ) / 2 + 1)) *
          (s ^ (n / 2) * √s ^ (n % 2) * Real.pi ^ (a / 2)) := by ring
      _ = _ := by rw [q109]; ring
  · simp [q111, q14, hs]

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

private def q113 : ℕ := 10 ^ 22

private def q114 (s : ℚ) : ℕ :=
  (Int.toNat (Int.floor (s * (q113 : ℚ) ^ 2))).sqrt

private def q115 (s : ℚ) : Enclosure :=
  ⟨(q114 s : ℚ) / q113, ((q114 s + 1 : ℕ) : ℚ) / q113⟩

private lemma q116 {s : ℚ} (hs : 0 ≤ s) :
    (q115 s).bounds (√(s : ℝ)) := by
  let c : ℚ := s * (q113 : ℚ) ^ 2
  have hc : 0 ≤ c := mul_nonneg hs (sq_nonneg _)
  have hc' : 0 ≤ ⌊c⌋ := Int.floor_nonneg.mpr hc
  let m := (⌊c⌋ : ℤ).toNat
  have hm : (m : ℤ) = ⌊c⌋ := Int.toNat_of_nonneg hc'
  have hl : (m : ℚ) ≤ c := by exact_mod_cast (hm ▸ Int.floor_le c)
  have hu : c < (m : ℚ) + 1 := by exact_mod_cast (hm ▸ Int.lt_floor_add_one c)
  have hh : (q114 s : ℕ) = m.sqrt := rfl
  have hr₁ : (m.sqrt : ℚ) ^ 2 ≤ m := by exact_mod_cast (show m.sqrt ^ 2 ≤ m by
    simpa [pow_two] using Nat.sqrt_le m)
  have hr₂ : (m : ℚ) + 1 ≤ ((m.sqrt + 1 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast (show m + 1 ≤ (m.sqrt + 1) ^ 2 by
      simpa [pow_two] using Nat.lt_succ_sqrt m)
  have hscale : (0 : ℝ) < (q113 : ℝ) := by norm_num [q113]
  have hs' : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hlow : (m.sqrt : ℝ) ^ 2 ≤ (s : ℝ) * (q113 : ℝ) ^ 2 := by
    exact_mod_cast hr₁.trans hl
  have hupp : (s : ℝ) * (q113 : ℝ) ^ 2 ≤ ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hu.le.trans hr₂
  unfold Enclosure.bounds q115
  push_cast
  rw [hh]
  constructor
  · apply (div_le_iff₀ hscale).2
    have H : (m.sqrt : ℝ) ^ 2 ≤ (√(s : ℝ) * q113) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs']
      exact hlow
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp H
  · apply (le_div_iff₀ hscale).2
    have H : (√(s : ℝ) * q113) ^ 2 ≤ ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs']
      exact hupp
    push_cast at H
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp H

private def q117 : ℚ := 3.14159265358979323846
private def q118 : ℚ := 3.14159265358979323847

private def q119 (s : ℚ) (n a : ℕ) : Enclosure :=
  if 0 < s then
    let W := q107 n * s ^ (n / 2)
    let Q := q115 s
    ⟨W * Q.lower ^ (n % 2) * q117 ^ (a / 2),
      W * Q.upper ^ (n % 2) * q118 ^ (a / 2)⟩
  else Enclosure.exact 0

private lemma q120 (s : ℚ) (n a : ℕ) :
    (q119 s n a).bounds (q111 (s : ℝ) n a) := by
  by_cases hs : 0 < s
  · have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hg : (0 : ℝ) ≤ q107 n := by exact_mod_cast (q108 n).le
    obtain ⟨hl, hu⟩ := q116 hs.le
    have hzl : 0 ≤ ((q115 s).lower : ℝ) := by
      unfold q115
      push_cast
      positivity
    have hzu : 0 ≤ ((q115 s).upper : ℝ) := (Real.sqrt_nonneg _).trans hu
    have hp : (0 : ℝ) ≤ q117 := by norm_num [q117]
    have hp₁ : (q117 : ℝ) ≤ Real.pi := by
      have h := Real.pi_gt_d20.le
      norm_num [q117] at h ⊢
      exact h
    have hp₂ : Real.pi ≤ (q118 : ℝ) := by
      have h := Real.pi_lt_d20.le
      norm_num [q118] at h ⊢
      exact h
    simp only [q119, q111, hs, hs', if_true, Enclosure.bounds, Rat.cast_mul,
      Rat.cast_pow]
    constructor <;> gcongr <;> positivity
  · have hs' : ¬ (0 : ℝ) < s := by exact_mod_cast hs
    simp [q119, q111, hs, hs', Enclosure.exact, Enclosure.bounds]

private def q121 (sharp : Bool) (d b i j : ℕ) : ℚ :=
  (q79 d b : ℚ) * (q79 (d-b) i : ℚ) * (-1 : ℚ)^i *
    q95 sharp b j

private def q122 (sharp : Bool) (d : ℕ) (s : ℚ) : Enclosure :=
  Enclosure.sum (Finset.range (min d 2 + 1)) fun b =>
    if 0 < s - b then
      Enclosure.sum (Finset.range (d-b+1)) fun i =>
        Enclosure.sum (Finset.range (q86 sharp b)) fun j =>
          (q119 (s-b) (d-b+i+(2*b+2*j)) (d-b-i)).scale
            (q121 sharp d b i j)
    else Enclosure.exact 0

private lemma q123 (sharp : Bool) (d : ℕ) {s : ℚ} (hs : (s : ℝ) ≤ 8 / 3) :
    (q122 sharp d s).bounds (q21 d (q62 sharp) s) := by
  rw [q71 sharp d hs, q106 sharp d hs]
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
    have h := Enclosure.scale_bounds (q120 (s-b) (d-b+i+(2*b+2*j)) (d-b-i))
      (q121 sharp d b i j)
    rw [q112 _ hpar] at h
    convert h using 1
    push_cast [q121]
    rw [q96 sharp (by have := Finset.mem_range.mp hb; omega) (Finset.mem_range.mp hj)]
    ring
  · rw [if_neg hb']
    have h : ¬ (0 : ℝ) < (s : ℝ) - (b : ℝ) := by exact_mod_cast hb'
    simp [q14, h, Enclosure.exact, Enclosure.bounds]

private def q124 (length : ℕ) : ℕ :=
  match length with
  | 11 => 5
  | 12 => 6
  | 13 => 8
  | 14 => 9
  | 15 => 11
  | 16 => 12
  | _ => 1

private def q125 (length : ℕ) : ℚ :=
  match length with
  | 11 => 0.029
  | 12 => 0.01403
  | 13 => 0.00638
  | 14 => 0.00272
  | 15 => 0.001097
  | 16 => 0.0004147
  | _ => 1

private def q126 (length : ℕ) : ℚ := length / 10

private def q127 : ℚ := 1 / 100000

private def q128 (length d : ℕ) : Bool :=
  if length = 11 then false else
  if length = 12 then decide (d ≤ 7) else
  if length = 13 then decide (d ≤ 9) else
  if length = 14 then decide (d ≤ 11) else
  if length = 15 then decide (d ≤ 13) else decide (d ≤ 15)

private noncomputable def q129 (sharp : Bool) (d : ℕ) (a b : ℚ) : ℝ :=
  q21 d (q62 sharp) ((b : ℝ)^2) -
    q21 d (q62 sharp) ((a : ℝ)^2)

private noncomputable def q130 (d : ℕ) (a b : ℚ) : ℝ :=
  volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (b : ℝ)) -
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (a : ℝ))

private def q131 (sharp : Bool) (d : ℕ) (a b : ℚ) : Enclosure :=
  (q122 sharp d (b^2)).sub (q122 sharp d (a^2))

private def q132 (d : ℕ) (a b : ℚ) : Enclosure :=
  (q119 (b^2) d d).sub (q119 (a^2) d d)

private lemma q133 (sharp : Bool) (d : ℕ) {a b : ℚ}
    (ha : (a : ℝ)^2 ≤ 8 / 3) (hb : (b : ℝ)^2 ≤ 8 / 3) :
    (q131 sharp d a b).bounds (q129 sharp d a b) := by
  apply Enclosure.sub_bounds
  all_goals
    rw [← Rat.cast_pow]
    apply q123 sharp d
    rwa [Rat.cast_pow]

private lemma q134 {d : ℕ} (hd : 0 < d) {a b : ℚ}
    (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b) :
    (q132 d a b).bounds (q130 d a b) := by
  unfold q130
  rw [q37 hd ha, q37 hd hb, ← q112 _ rfl, ← q112 _ rfl]
  apply Enclosure.sub_bounds
  all_goals
    rw [← Rat.cast_pow]
    exact q120 _ _ _

private lemma q135 {d : ℕ} (hd : 0 < d) {a b : ℚ}
    (ha : (0 : ℝ) < a) (hab : (a : ℝ) < b) : 0 < q130 d a b := by
  have hb : (0 : ℝ) < b := ha.trans hab
  have hmoment (r : ℝ) (hr : 0 < r) :
      q14 d (r ^ 2) = r ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [q14, if_pos (sq_pos_of_pos hr), ← Real.rpow_natCast_mul hr.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring, Real.rpow_natCast]
  rw [q130, q37 hd ha, q37 hd hb, hmoment _ ha, hmoment _ hb]
  apply sub_pos.2
  gcongr

private lemma q136 {p q : Enclosure} {x y : ℝ} (hp : p.bounds x)
    (hq : q.bounds y) (h : p.upper < q.lower) : x < y :=
  hp.2.trans_lt ((show (p.upper : ℝ) < (q.lower : ℝ) by exact_mod_cast h).trans_le hq.1)

private lemma q137 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    (0 : ℝ) < (q126 length - q127 : ℚ) ∧
    ((q126 length - q127 : ℚ) : ℝ) < q126 length ∧
    ((q126 length : ℚ) : ℝ) < (q126 length + q127 : ℚ) ∧
    ((q126 length + q127 : ℚ) : ℝ)^2 ≤ 8 / 3 := by
  interval_cases length <;> norm_num [q126, q127]

private def q138 (length d : ℕ) : Bool :=
  let r := q126 length
  decide ((q131 (q128 length d) d (r - q127) r).upper <
    ((q132 d (r - q127) r).scale (q125 length)).lower)

private def q139 (length : ℕ) : Bool :=
  let d := q124 length
  let r := q126 length
  decide (((q132 d r (r + q127)).scale (q125 length + (d : ℚ)/2^33)).upper <
    (q131 true d r (r + q127)).lower)

private def q140 (length : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → d < 81 → d ≠ q124 length → q138 length d = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q141 : q140 11 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q142 : q140 12 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q143 : q140 13 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q144 : q140 14 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q145 : q140 15 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q146 : q140 16 := by
  intro d hd hd' hne
  interval_cases d <;> first | exact (hne rfl).elim | decide +kernel

private lemma q147 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16)
    (d : ℕ) (hd : 2 ≤ d) (hd' : d < 81) (hne : d ≠ q124 length) :
    q138 length d = true := by
  have h : q140 length := by
    interval_cases length
    · exact q141
    · exact q142
    · exact q143
    · exact q144
    · exact q145
    · exact q146
  exact h d hd hd' hne

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma q148 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    q139 length = true := by
  interval_cases length <;> decide +kernel

private lemma q149 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16)
    {d : ℕ} (hd : 2 ≤ d) (hd' : d < 81) (hne : d ≠ q124 length) :
    fitProbability length d < (q125 length : ℝ) := by
  let r := q126 length
  let a := r - q127
  have hd0 : 0 < d := by omega
  obtain ⟨ha, har, hrb, hb⟩ := q137 length hl hl'
  have hr : (0 : ℝ) < r := ha.trans har
  have hr2 : (r : ℝ)^2 ≤ 8 / 3 := (pow_le_pow_left₀ hr.le hrb.le _).trans hb
  have ha2 : (a : ℝ)^2 ≤ 8 / 3 := (pow_le_pow_left₀ ha.le har.le _).trans hr2
  have hs : ((r : ℚ) : ℝ) = (length : ℝ) / 10 := by simp [r, q126]
  let sharp := q128 length d
  let f := q62 sharp
  have hC (t : ℝ) (ht : t^2 ≤ 8/3) : |f t| ≤ 1 := by
    have h := q68 sharp ht
    rw [abs_of_nonneg ((q40 t).trans h.1)]
    exact h.2.1
  have hε : 0 ≤ (if sharp then 1 / 2^33 else 1 : ℝ) := by split <;> norm_num
  have h₁ : fitProbability length d * q130 d a r ≤ q129 sharp d a r :=
    (q43 (d := d) (length := length) ha har hr2
      (q67 sharp) hC hε
      (fun t ht => q68 sharp (ht.trans hr2))).2 hs.le
  have h₂ : q129 sharp d a r < (q125 length : ℝ) * q130 d a r := by
    exact q136 (q133 sharp d ha2 hr2)
      (Enclosure.scale_bounds (q134 hd0 ha hr) (q125 length))
      (of_decide_eq_true (q147 length hl hl' d hd hd' hne))
  exact lt_of_mul_lt_mul_right (h₁.trans_lt h₂) (q135 hd0 ha har).le

private lemma q150 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    (q125 length : ℝ) < fitProbability length (q124 length) := by
  let r := q126 length
  let b := r + q127
  let d := q124 length
  have hd : 0 < d := by dsimp [d]; interval_cases length <;> decide
  obtain ⟨ha, har, hrb, hb⟩ := q137 length hl hl'
  have hr : (0 : ℝ) < r := ha.trans har
  have hb' : (0 : ℝ) < b := hr.trans hrb
  have hr2 : (r : ℝ)^2 ≤ 8 / 3 := (pow_le_pow_left₀ hr.le hrb.le _).trans hb
  have hs : ((r : ℚ) : ℝ) = (length : ℝ) / 10 := by simp [r, q126]
  have hC (t : ℝ) (ht : t^2 ≤ 8/3) : |q62 true t| ≤ 1 := by
    have h := q68 true ht
    rw [abs_of_nonneg ((q40 t).trans h.1)]
    exact h.2.1
  have h₁ : q129 true d r b ≤
      (fitProbability length d + (d : ℝ) * (1 / 2^33)) * q130 d r b :=
    (q43 (d := d) (length := length) hr hrb hb
      (q67 true) hC (by norm_num : (0 : ℝ) ≤ 1/2^33)
      (fun t ht => by simpa using q68 true (ht.trans hb))).1 hs.ge
  have h₂ : (((q125 length + (d : ℚ)/2^33 : ℚ) : ℝ)) * q130 d r b <
      q129 true d r b :=
    q136 (Enclosure.scale_bounds (q134 hd hr hb')
      (q125 length + (d : ℚ)/2^33)) (q133 true d hr2 hb)
      (of_decide_eq_true (q148 length hl hl'))
  have h := lt_of_mul_lt_mul_right (h₂.trans_le h₁) (q135 hd hr hrb).le
  push_cast at h
  linarith

private lemma q151 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    2 * Real.exp (- (9 / 16 * (length : ℝ))) < (q125 length : ℝ) := by
  have hpos : (0 : ℝ) < (q125 length : ℝ) := by
    interval_cases length <;> norm_num [q125]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have h := Real.sum_le_exp_of_nonneg (x := 9 / 16 * (length : ℝ)) (by positivity) 16
  have hh := mul_le_mul_of_nonneg_left h hpos.le
  refine lt_of_lt_of_le ?_ hh
  interval_cases length <;> norm_num [q125, Finset.sum_range_succ, Nat.factorial_succ]

private lemma q152 (length : ℕ) (hl : 11 ≤ length) (hl' : length ≤ 16) :
    maximizes length (q124 length) := by
  have hbest := q150 length hl hl'
  refine ⟨?_, fun d hd => ?_⟩
  · interval_cases length <;> decide
  · by_cases he : d = q124 length
    · simp [he]
    by_cases h₁ : d = 1
    · subst d
      rw [q7 length (by omega)]
      exact q6 _ _
    by_cases h₂ : d < 81
    · exact (q149 length hl hl' (by omega) h₂ he).le.trans hbest.le
    · exact (q78 (by omega) hl' (by omega)).trans
        ((q151 length hl hl').le.trans hbest.le)

end OMA.S_oeis_a383856

open OMA.S_oeis_a383856 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383856.main := by
  exact ⟨q152 11 (by decide) (by decide), q152 12 (by decide) (by decide),
    q152 13 (by decide) (by decide), q152 14 (by decide) (by decide),
    q152 15 (by decide) (by decide), q152 16 (by decide) (by decide)⟩
