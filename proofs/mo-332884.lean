import OMAStatements.S_mo_332884

open OMA.S_mo_332884
open MeasureTheory

namespace OMA.P_mo_332884

noncomputable def scalarDeriv (j : Fin 4) (g : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single j 1)

noncomputable def e0 : Coeff := EuclideanSpace.single 0 1

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

lemma norm_lieBracket_le (a b : Coeff) : ‖lieBracket a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖lieBracket a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow]
    simp [lieBracket, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cross_apply]
    nlinarith [sq_nonneg (a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2)]
  nlinarith [norm_nonneg (lieBracket a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma lp_norm_sq_eq_integral (u : Hilbert) (f : Space → Coeff)
    (h : (u : Space → Coeff) =ᵐ[volume] f) :
    ‖u‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

lemma integrable_sq_of_ae_lp (u : Hilbert) (f : Space → Coeff)
    (h : (u : Space → Coeff) =ᵐ[volume] f) :
    Integrable (fun x => ‖f x‖ ^ 2) volume := by
  have hu : Integrable (fun x => ‖(u : Space → Coeff) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  refine hu.congr ?_
  filter_upwards [h] with x hx
  simp [hx]

lemma coordinateDerivative_smul_e0 (j : Fin 4) {g : Space → ℝ}
    (hg : Differentiable ℝ g) :
    coordinateDerivative j (fun x => g x • e0) = fun x => scalarDeriv j g x • e0 := by
  ext x : 1
  unfold coordinateDerivative scalarDeriv
  have h1 : HasFDerivAt (fun y => g y • e0) ((fderiv ℝ g x).smulRight e0) x :=
    (hg x).hasFDerivAt.smul_const e0
  rw [h1.fderiv]
  rfl

lemma gribov_sub_smul_bound (A : Fin 4 → Space → Coeff) (r : ℝ) {g : Space → ℝ}
    (hg1 : Differentiable ℝ g) (hg2 : ∀ j, Differentiable ℝ (scalarDeriv j g)) (x : Space) :
    ‖gribov A (fun y => g y • e0) x - r • (g x • e0)‖ ≤
      |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j g) x) - r * g x| +
        ∑ j : Fin 4, ‖A j x‖ * |scalarDeriv j g x| := by
  have hcd1 : ∀ j, coordinateDerivative j (fun y => g y • e0) = fun y => scalarDeriv j g y • e0 :=
    fun j => coordinateDerivative_smul_e0 j hg1
  have hcd2 : ∀ j, coordinateDerivative j (coordinateDerivative j (fun y => g y • e0)) =
      fun y => scalarDeriv j (scalarDeriv j g) y • e0 := fun j => by
    rw [hcd1 j]
    exact coordinateDerivative_smul_e0 j (hg2 j)
  have hrewrite :
      gribov A (fun y => g y • e0) x - r • (g x • e0) =
        ((∑ j : Fin 4, -scalarDeriv j (scalarDeriv j g) x) - r * g x) • e0 +
          ∑ j : Fin 4, lieBracket (A j x) (scalarDeriv j g x • e0) := by
    unfold gribov
    simp_rw [hcd2, hcd1, Finset.sum_add_distrib, ← neg_smul, ← Finset.sum_smul, smul_smul, sub_smul]
    abel
  rw [hrewrite]
  calc
    ‖((∑ j : Fin 4, -scalarDeriv j (scalarDeriv j g) x) - r * g x) • e0 +
        ∑ j : Fin 4, lieBracket (A j x) (scalarDeriv j g x • e0)‖
      ≤ ‖((∑ j : Fin 4, -scalarDeriv j (scalarDeriv j g) x) - r * g x) • e0‖ +
          ‖∑ j : Fin 4, lieBracket (A j x) (scalarDeriv j g x • e0)‖ := norm_add_le _ _
    _ ≤ |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j g) x) - r * g x| +
          ∑ j : Fin 4, ‖lieBracket (A j x) (scalarDeriv j g x • e0)‖ := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]
        · exact norm_sum_le _ _
    _ ≤ |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j g) x) - r * g x| +
          ∑ j : Fin 4, ‖A j x‖ * |scalarDeriv j g x| := by
        gcongr with j
        calc
          ‖lieBracket (A j x) (scalarDeriv j g x • e0)‖
            ≤ ‖A j x‖ * ‖scalarDeriv j g x • e0‖ := norm_lieBracket_le _ _
          _ = ‖A j x‖ * |scalarDeriv j g x| := by
              rw [norm_smul, Real.norm_eq_abs, norm_e0, mul_one]

noncomputable def coord0CLM (k : ℝ) : Space →L[ℝ] ℝ :=
  k • EuclideanSpace.proj (0 : Fin 4)

lemma coord0CLM_apply (k : ℝ) (x : Space) : coord0CLM k x = k * x 0 := by
  simp [coord0CLM]

lemma coord0CLM_single (k : ℝ) (j : Fin 4) :
    coord0CLM k (EuclideanSpace.single j 1) = if j = 0 then k else 0 := by
  rw [coord0CLM_apply]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, EuclideanSpace.single_apply, Ne.symm hj]

lemma hasFDerivAt_cos_coord0 (k : ℝ) (x : Space) :
    HasFDerivAt (fun y : Space => Real.cos (k * y 0))
      ((-Real.sin (k * x 0)) • coord0CLM k) x := by
  have h1 : HasDerivAt Real.cos (-Real.sin (k * x 0)) (coord0CLM k x) := by
    rw [coord0CLM_apply]
    exact Real.hasDerivAt_cos (k * x 0)
  have h2 : HasFDerivAt (coord0CLM k) (coord0CLM k) x := (coord0CLM k).hasFDerivAt
  have h3 := h1.comp_hasFDerivAt x h2
  have heq : (fun y : Space => Real.cos (k * y 0)) = Real.cos ∘ coord0CLM k := by
    ext y; simp [coord0CLM_apply]
  rw [heq]
  exact h3

lemma hasFDerivAt_sin_coord0 (k : ℝ) (x : Space) :
    HasFDerivAt (fun y : Space => Real.sin (k * y 0))
      ((Real.cos (k * x 0)) • coord0CLM k) x := by
  have h1 : HasDerivAt Real.sin (Real.cos (k * x 0)) (coord0CLM k x) := by
    rw [coord0CLM_apply]
    exact Real.hasDerivAt_sin (k * x 0)
  have h2 : HasFDerivAt (coord0CLM k) (coord0CLM k) x := (coord0CLM k).hasFDerivAt
  have h3 := h1.comp_hasFDerivAt x h2
  have heq : (fun y : Space => Real.sin (k * y 0)) = Real.sin ∘ coord0CLM k := by
    ext y; simp [coord0CLM_apply]
  rw [heq]
  exact h3

lemma scalarDeriv_mul_cos (j : Fin 4) (k : ℝ) {ψ : Space → ℝ} (hψ : Differentiable ℝ ψ) :
    scalarDeriv j (fun x => ψ x * Real.cos (k * x 0)) =
      fun x => scalarDeriv j ψ x * Real.cos (k * x 0) -
        (if j = 0 then k else 0) * ψ x * Real.sin (k * x 0) := by
  ext x
  unfold scalarDeriv
  have h := (hψ x).hasFDerivAt.mul (hasFDerivAt_cos_coord0 k x)
  change (fderiv ℝ (ψ * fun y : Space => Real.cos (k * y 0)) x) (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    coord0CLM_single]
  ring

lemma scalarDeriv_mul_sin (j : Fin 4) (k : ℝ) {ψ : Space → ℝ} (hψ : Differentiable ℝ ψ) :
    scalarDeriv j (fun x => ψ x * Real.sin (k * x 0)) =
      fun x => scalarDeriv j ψ x * Real.sin (k * x 0) +
        (if j = 0 then k else 0) * ψ x * Real.cos (k * x 0) := by
  ext x
  unfold scalarDeriv
  have h := (hψ x).hasFDerivAt.mul (hasFDerivAt_sin_coord0 k x)
  change (fderiv ℝ (ψ * fun y : Space => Real.sin (k * y 0)) x) (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    coord0CLM_single]
  ring

lemma scalarDeriv_sub {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (j : Fin 4) (x : Space) :
    scalarDeriv j (fun y => f y - g y) x = scalarDeriv j f x - scalarDeriv j g x := by
  unfold scalarDeriv
  change (fderiv ℝ (f - g) x) (EuclideanSpace.single j 1) = _
  rw [((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl

lemma scalarDeriv_add {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (j : Fin 4) (x : Space) :
    scalarDeriv j (fun y => f y + g y) x = scalarDeriv j f x + scalarDeriv j g x := by
  unfold scalarDeriv
  change (fderiv ℝ (f + g) x) (EuclideanSpace.single j 1) = _
  rw [((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv]
  rfl

lemma scalarDeriv_const_mul (c : ℝ) {f : Space → ℝ} (hf : Differentiable ℝ f)
    (j : Fin 4) (x : Space) :
    scalarDeriv j (fun y => c * f y) x = c * scalarDeriv j f x := by
  unfold scalarDeriv
  rw [((hf x).hasFDerivAt.const_mul c).fderiv]
  simp

lemma second_scalarDeriv_mul_cos (j : Fin 4) (k : ℝ) {ψ : Space → ℝ}
    (hψ1 : Differentiable ℝ ψ) (hψ2 : Differentiable ℝ (scalarDeriv j ψ)) (x : Space) :
    scalarDeriv j (scalarDeriv j (fun y => ψ y * Real.cos (k * y 0))) x =
      scalarDeriv j (scalarDeriv j ψ) x * Real.cos (k * x 0) -
        2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.sin (k * x 0) -
        (if j = 0 then k else 0) ^ 2 * ψ x * Real.cos (k * x 0) := by
  rw [scalarDeriv_mul_cos j k hψ1]
  have hcos : Differentiable ℝ (fun y : Space => Real.cos (k * y 0)) :=
    fun y => (hasFDerivAt_cos_coord0 k y).differentiableAt
  have hsin : Differentiable ℝ (fun y : Space => Real.sin (k * y 0)) :=
    fun y => (hasFDerivAt_sin_coord0 k y).differentiableAt
  have h1 : Differentiable ℝ (fun y => scalarDeriv j ψ y * Real.cos (k * y 0)) :=
    hψ2.mul hcos
  have hmul_sin : Differentiable ℝ (fun y => ψ y * Real.sin (k * y 0)) := hψ1.mul hsin
  have h2 : Differentiable ℝ (fun y => (if j = 0 then k else 0) * (ψ y * Real.sin (k * y 0))) :=
    hmul_sin.const_mul _
  have heq : (fun y => scalarDeriv j ψ y * Real.cos (k * y 0) -
      (if j = 0 then k else 0) * ψ y * Real.sin (k * y 0)) =
      (fun y => scalarDeriv j ψ y * Real.cos (k * y 0) -
        (if j = 0 then k else 0) * (ψ y * Real.sin (k * y 0))) := by
    ext y; ring
  rw [heq, scalarDeriv_sub h1 h2 j x, scalarDeriv_const_mul _ hmul_sin j x,
    scalarDeriv_mul_cos j k hψ2, scalarDeriv_mul_sin j k hψ1]
  ring

lemma second_scalarDeriv_mul_sin (j : Fin 4) (k : ℝ) {ψ : Space → ℝ}
    (hψ1 : Differentiable ℝ ψ) (hψ2 : Differentiable ℝ (scalarDeriv j ψ)) (x : Space) :
    scalarDeriv j (scalarDeriv j (fun y => ψ y * Real.sin (k * y 0))) x =
      scalarDeriv j (scalarDeriv j ψ) x * Real.sin (k * x 0) +
        2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.cos (k * x 0) -
        (if j = 0 then k else 0) ^ 2 * ψ x * Real.sin (k * x 0) := by
  rw [scalarDeriv_mul_sin j k hψ1]
  have hcos : Differentiable ℝ (fun y : Space => Real.cos (k * y 0)) :=
    fun y => (hasFDerivAt_cos_coord0 k y).differentiableAt
  have hsin : Differentiable ℝ (fun y : Space => Real.sin (k * y 0)) :=
    fun y => (hasFDerivAt_sin_coord0 k y).differentiableAt
  have h1 : Differentiable ℝ (fun y => scalarDeriv j ψ y * Real.sin (k * y 0)) :=
    hψ2.mul hsin
  have hmul_cos : Differentiable ℝ (fun y => ψ y * Real.cos (k * y 0)) := hψ1.mul hcos
  have h2 : Differentiable ℝ (fun y => (if j = 0 then k else 0) * (ψ y * Real.cos (k * y 0))) :=
    hmul_cos.const_mul _
  have heq : (fun y => scalarDeriv j ψ y * Real.sin (k * y 0) +
      (if j = 0 then k else 0) * ψ y * Real.cos (k * y 0)) =
      (fun y => scalarDeriv j ψ y * Real.sin (k * y 0) +
        (if j = 0 then k else 0) * (ψ y * Real.cos (k * y 0))) := by
    ext y; ring
  rw [heq, scalarDeriv_add h1 h2 j x, scalarDeriv_const_mul _ hmul_cos j x,
    scalarDeriv_mul_sin j k hψ2, scalarDeriv_mul_cos j k hψ1]
  ring

lemma sum_delta_sq (k : ℝ) : (∑ j : Fin 4, (if j = 0 then k else 0) ^ 2) = k ^ 2 := by
  simp [Fin.sum_univ_four]

lemma scalarDeriv_affine (φ : Space → ℝ) (hφ : Differentiable ℝ φ)
    (R : ℝ) (x0 : Space) (j : Fin 4) :
    scalarDeriv j (fun x => φ (R⁻¹ • (x - x0))) =
      fun x => R⁻¹ * scalarDeriv j φ (R⁻¹ • (x - x0)) := by
  ext x
  unfold scalarDeriv
  have hT : HasFDerivAt (fun y : Space => R⁻¹ • (y - x0))
      (R⁻¹ • ContinuousLinearMap.id ℝ Space) x := by
    have hsub : HasFDerivAt (fun y : Space => y - x0) (ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).sub_const x0
    exact hsub.const_smul R⁻¹
  have hcomp := (hφ (R⁻¹ • (x - x0))).hasFDerivAt.comp x hT
  change (fderiv ℝ (φ ∘ fun y : Space => R⁻¹ • (y - x0)) x) (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]

lemma second_scalarDeriv_affine (φ : Space → ℝ) (j : Fin 4) (hφ1 : Differentiable ℝ φ)
    (hφ2 : Differentiable ℝ (scalarDeriv j φ)) (R : ℝ) (x0 : Space) :
    scalarDeriv j (scalarDeriv j (fun x => φ (R⁻¹ • (x - x0)))) =
      fun x => R⁻¹ * R⁻¹ * scalarDeriv j (scalarDeriv j φ) (R⁻¹ • (x - x0)) := by
  rw [scalarDeriv_affine φ hφ1 R x0 j]
  ext x
  have haff : Differentiable ℝ (fun y : Space => R⁻¹ • (y - x0)) :=
    (differentiable_id.sub_const x0).const_smul R⁻¹
  have hdiff : Differentiable ℝ (fun y : Space => scalarDeriv j φ (R⁻¹ • (y - x0))) :=
    hφ2.comp haff
  rw [scalarDeriv_const_mul R⁻¹ hdiff j x, scalarDeriv_affine (scalarDeriv j φ) hφ2 R x0 j]
  ring

lemma integral_affine_scale (h : Space → ℝ) {R : ℝ} (hR : 0 ≤ R) (x0 : Space) :
    ∫ x, h (R⁻¹ • (x - x0)) ∂volume = R ^ Module.finrank ℝ Space * ∫ y, h y ∂volume := by
  have h1 : (∫ x, h (R⁻¹ • (x - x0)) ∂volume) = ∫ x, h (R⁻¹ • x) ∂volume :=
    integral_sub_right_eq_self (fun y => h (R⁻¹ • y)) x0
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg volume h hR, smul_eq_mul]

lemma contDiff_scalarDeriv (j : Fin 4) {g : Space → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scalarDeriv j g) := by
  unfold scalarDeriv
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact hf.clm_apply contDiff_const

lemma hasCompactSupport_sq {f : Space → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x) ^ 2) :=
  hf.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

lemma hasCompactSupport_mul_smul_e0 {ψ c : Space → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun x => (ψ x * c x) • e0) :=
  (hψ.mul_right (f' := c)).comp_left (g := fun t : ℝ => t • e0) (zero_smul ℝ e0)

noncomputable def bump : ContDiffBump (0 : Space) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 800000 in
lemma disproof_main : ¬ (type_of% @OMA.S_mo_332884.main) := by
  rintro ⟨A, hA, _, T, _, _, _, ε, hε_pos, hε_spec⟩
  set r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_abs : |r| < ε := by
    rw [abs_of_pos hr_pos]
    change ε / 2 < ε
    linarith
  have hnot_spec : ¬ inRealSpectrum T r := fun h => hr_ne (hε_spec r hr_abs h)
  unfold inRealSpectrum at hnot_spec
  push_neg at hnot_spec
  rcases hnot_spec with ⟨inv, hinv, _⟩
  set K : ℝ := ‖inv‖
  have hK_nonneg : 0 ≤ K := norm_nonneg inv
  -- Bound on A j from RapidDecay at n = 1
  have hA_bd : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ j x, (1 + ‖x‖) * ‖A j x‖ ≤ CA := by
    have h1 : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) * ‖A j x‖ ≤ C := fun j => by
      rcases (hA j).2 1 with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x => by simpa using hC x⟩
    choose C hC0 hC using h1
    refine ⟨∑ j : Fin 4, C j, Finset.sum_nonneg (fun j _ => hC0 j), fun j x => ?_⟩
    exact (hC j x).trans (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ j))
  rcases hA_bd with ⟨CA, hCA_nonneg, hCA⟩
  -- Smooth bump function on Space
  let φ : Space → ℝ := bump
  have hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := bump.contDiff
  have hφ_supp : HasCompactSupport φ := bump.hasCompactSupport
  have hφ_diff1 : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
  have hφ_diff2 : ∀ j, Differentiable ℝ (scalarDeriv j φ) := fun j =>
    (contDiff_scalarDeriv j hφ_smooth).differentiable (by simp)
  set k : ℝ := Real.sqrt r
  have hk_nonneg : 0 ≤ k := Real.sqrt_nonneg r
  have hk_sq : k ^ 2 = r := Real.sq_sqrt hr_pos.le
  -- Fixed envelope function H independent of R
  let H : Space → ℝ := fun y =>
    ∑ j : Fin 4, (|scalarDeriv j (scalarDeriv j φ) y| +
      (2 * k + CA) * |scalarDeriv j φ y| +
      CA * k * |φ y|)
  have hH_cont : Continuous H := by
    refine continuous_finset_sum _ (fun j _ => ?_)
    have hc0 : Continuous φ := hφ_smooth.continuous
    have hc1 : Continuous (scalarDeriv j φ) :=
      (contDiff_scalarDeriv j hφ_smooth).continuous
    have hc2 : Continuous (scalarDeriv j (scalarDeriv j φ)) :=
      (contDiff_scalarDeriv j (contDiff_scalarDeriv j hφ_smooth)).continuous
    exact (hc2.abs.add (continuous_const.mul hc1.abs)).add (continuous_const.mul hc0.abs)
  have hH_supp : HasCompactSupport H := by
    have hsum : HasCompactSupport (∑ j : Fin 4, fun y : Space =>
        |scalarDeriv j (scalarDeriv j φ) y| +
          (2 * k + CA) * |scalarDeriv j φ y| +
          CA * k * |φ y|) := by
      refine HasCompactSupport.finset_sum (fun j _ => ?_)
      have hs0 : HasCompactSupport φ := hφ_supp
      have hs1 : HasCompactSupport (scalarDeriv j φ) :=
        hs0.fderiv_apply ℝ (EuclideanSpace.single j 1)
      have hs2 : HasCompactSupport (scalarDeriv j (scalarDeriv j φ)) :=
        hs1.fderiv_apply ℝ (EuclideanSpace.single j 1)
      exact ((hs2.comp_left abs_zero).add ((hs1.comp_left abs_zero).mul_left)).add
        ((hs0.comp_left abs_zero).mul_left)
    have hHeq : H = ∑ j : Fin 4, fun y : Space =>
        |scalarDeriv j (scalarDeriv j φ) y| +
          (2 * k + CA) * |scalarDeriv j φ y| +
          CA * k * |φ y| := by
      ext y
      simp [H]
    rwa [hHeq]
  have hH_sq_int : Integrable (fun y => (H y) ^ 2) volume :=
    (show Continuous (fun y => (H y) ^ 2) from hH_cont.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hH_supp)
  -- Positivity of ∫ (φ y)^2
  set Iφ : ℝ := ∫ y, (φ y) ^ 2 ∂volume
  set IH : ℝ := ∫ y, (H y) ^ 2 ∂volume
  have hIφ_pos : 0 < Iφ := by
    have hcont : Continuous (fun y : Space => (φ y) ^ 2) := hφ_smooth.continuous.pow 2
    have hsupp : HasCompactSupport (fun y : Space => (φ y) ^ 2) :=
      hasCompactSupport_sq hφ_supp
    have hnonneg : ∀ y, 0 ≤ (φ y) ^ 2 := fun y => sq_nonneg _
    have hne : (φ 0) ^ 2 ≠ 0 := by
      have h0 : φ 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
      rw [h0]
      norm_num
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp hnonneg hne
  have hIH_nonneg : 0 ≤ IH := integral_nonneg (fun y => sq_nonneg _)
  -- Main inequality for any R ≥ 1
  have hmain_R : ∀ R : ℝ, 1 ≤ R → Iφ ≤ 2 * K ^ 2 * R⁻¹ ^ 2 * IH := by
    intro R hR1
    have hR_pos : 0 < R := by linarith
    have hR_inv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
    have hR_inv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    set x0 : Space := EuclideanSpace.single 0 (2 * R)
    set ψ : Space → ℝ := fun x => φ (R⁻¹ • (x - x0))
    have haff_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Space => R⁻¹ • (x - x0)) :=
      (contDiff_id.sub contDiff_const).const_smul R⁻¹
    have hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hφ_smooth.comp haff_smooth
    have hψ_diff1 : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
    have hψ_diff2 : ∀ j, Differentiable ℝ (scalarDeriv j ψ) := fun j =>
      (contDiff_scalarDeriv j hψ_smooth).differentiable (by simp)
    have hψ_supp : HasCompactSupport ψ := by
      let e1 : Space ≃ₜ Space := Homeomorph.subRight x0
      let e2 : Space ≃ₜ Space := Homeomorph.smul (Units.mk0 R⁻¹ hR_inv_pos.ne')
      exact hφ_supp.comp_homeomorph (e1.trans e2)
    -- Vanishing of ψ and its derivatives on {x | ‖x‖ < R}
    have hψ_zero_ball : ∀ x : Space, ‖x‖ < R → ψ x = 0 ∧ ∀ j, scalarDeriv j ψ x = 0 := by
      intro x hx
      have hopen : IsOpen {y : Space | ‖y‖ < R} := isOpen_lt continuous_norm continuous_const
      have hzero_on : ∀ y : Space, ‖y‖ < R → ψ y = 0 := by
        intro y hy
        have hx0_norm : ‖x0‖ = 2 * R := by
          simp [x0, abs_of_pos hR_pos]
        have hsub_norm : R < ‖y - x0‖ := by
          have htri := norm_sub_norm_le x0 y
          rw [norm_sub_rev] at htri
          linarith
        have hscaled : 1 < ‖R⁻¹ • (y - x0)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_inv_pos]
          have := mul_lt_mul_of_pos_left hsub_norm hR_inv_pos
          rwa [inv_mul_cancel₀ hR_pos.ne'] at this
        by_contra hne
        have hmem : R⁻¹ • (y - x0) ∈ Function.support (bump : Space → ℝ) := hne
        rw [bump.support_eq] at hmem
        simp only [Metric.mem_ball, dist_zero_right, bump] at hmem
        linarith
      refine ⟨hzero_on x hx, fun j => ?_⟩
      unfold scalarDeriv
      have hev : ψ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hzero_on y hy
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    -- Bound on ‖A j x‖ * (|∂_j ψ x| + k * |ψ x|)
    have hA_term : ∀ j x, ‖A j x‖ * (|scalarDeriv j ψ x| + k * |ψ x|) ≤
        R⁻¹ * (CA * |scalarDeriv j φ (R⁻¹ • (x - x0))| +
          CA * k * |φ (R⁻¹ • (x - x0))|) := by
      intro j x
      by_cases hx : ‖x‖ < R
      · rcases hψ_zero_ball x hx with ⟨h0, h1⟩
        rw [h0, h1 j]
        simp only [abs_zero, mul_zero, add_zero]
        positivity
      · push_neg at hx
        have hAx : ‖A j x‖ ≤ CA * R⁻¹ := by
          have h1 : R * ‖A j x‖ ≤ CA := by
            have := hCA j x
            have hle : R ≤ 1 + ‖x‖ := by linarith
            exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans this
          rw [le_mul_inv_iff₀ hR_pos]
          linarith
        have hd1 : |scalarDeriv j ψ x| = R⁻¹ * |scalarDeriv j φ (R⁻¹ • (x - x0))| := by
          rw [scalarDeriv_affine φ hφ_diff1 R x0 j, abs_mul, abs_of_pos hR_inv_pos]
        rw [hd1]
        have hstep : ‖A j x‖ * (R⁻¹ * |scalarDeriv j φ (R⁻¹ • (x - x0))| + k * |ψ x|) ≤
            (CA * R⁻¹) * (1 * |scalarDeriv j φ (R⁻¹ • (x - x0))| + k * |ψ x|) := by
          gcongr
        calc
          ‖A j x‖ * (R⁻¹ * |scalarDeriv j φ (R⁻¹ • (x - x0))| + k * |ψ x|)
            ≤ (CA * R⁻¹) * (1 * |scalarDeriv j φ (R⁻¹ • (x - x0))| + k * |ψ x|) := hstep
          _ = R⁻¹ * (CA * |scalarDeriv j φ (R⁻¹ • (x - x0))| +
                CA * k * |φ (R⁻¹ • (x - x0))|) := by
              simp only [ψ]
              ring
    -- Define the two test functions f_c and f_s
    let gc : Space → ℝ := fun x => ψ x * Real.cos (k * x 0)
    let gs : Space → ℝ := fun x => ψ x * Real.sin (k * x 0)
    let fc : Space → Coeff := fun x => gc x • e0
    let fs : Space → Coeff := fun x => gs x • e0
    have hcos_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Space => Real.cos (k * x 0)) :=
      Real.contDiff_cos.comp (coord0CLM k).contDiff
    have hsin_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Space => Real.sin (k * x 0)) :=
      Real.contDiff_sin.comp (coord0CLM k).contDiff
    have hgc_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gc := hψ_smooth.mul hcos_smooth
    have hgs_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gs := hψ_smooth.mul hsin_smooth
    have hfc_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fc := hgc_smooth.smul contDiff_const
    have hfs_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fs := hgs_smooth.smul contDiff_const
    have hfc_supp : HasCompactSupport fc := hasCompactSupport_mul_smul_e0 hψ_supp
    have hfs_supp : HasCompactSupport fs := hasCompactSupport_mul_smul_e0 hψ_supp
    -- Pointwise residual bounds for fc and fs
    have hfc_res : ∀ x, ‖gribov A fc x - r • fc x‖ ≤ R⁻¹ * H (R⁻¹ • (x - x0)) := by
      intro x
      have hgb := gribov_sub_smul_bound A r (hgc_smooth.differentiable (by simp))
        (fun j => (contDiff_scalarDeriv j hgc_smooth).differentiable (by simp)) x
      have hlap : (∑ j : Fin 4, -scalarDeriv j (scalarDeriv j gc) x) - r * gc x =
          ∑ j : Fin 4, (-scalarDeriv j (scalarDeriv j ψ) x * Real.cos (k * x 0) +
            2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.sin (k * x 0)) := by
        have hterm : ∀ j : Fin 4, -scalarDeriv j (scalarDeriv j gc) x =
            (-scalarDeriv j (scalarDeriv j ψ) x * Real.cos (k * x 0) +
              2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.sin (k * x 0)) +
              (if j = 0 then k else 0) ^ 2 * (ψ x * Real.cos (k * x 0)) := fun j => by
          rw [second_scalarDeriv_mul_cos j k hψ_diff1 (hψ_diff2 j) x]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_delta_sq, hk_sq]
        simp only [gc]
        ring
      have hlap_bd : |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j gc) x) - r * gc x| ≤
          ∑ j : Fin 4, (|scalarDeriv j (scalarDeriv j ψ) x| + 2 * k * |scalarDeriv j ψ x|) := by
        rw [hlap]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h1 : |-scalarDeriv j (scalarDeriv j ψ) x * Real.cos (k * x 0) +
            2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.sin (k * x 0)| ≤
            |-scalarDeriv j (scalarDeriv j ψ) x * Real.cos (k * x 0)| +
              |2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.sin (k * x 0)| :=
          abs_add_le _ _
        refine h1.trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          calc
            |scalarDeriv j (scalarDeriv j ψ) x| * |Real.cos (k * x 0)|
              ≤ |scalarDeriv j (scalarDeriv j ψ) x| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |scalarDeriv j (scalarDeriv j ψ) x| := mul_one _
        · have hδ : |(if j = 0 then k else 0)| ≤ k := by
            split_ifs <;> simp [abs_of_nonneg hk_nonneg, hk_nonneg]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          calc
            2 * |(if j = 0 then k else 0)| * |scalarDeriv j ψ x| * |Real.sin (k * x 0)|
              ≤ 2 * k * |scalarDeriv j ψ x| * 1 := by
                gcongr
                exact Real.abs_sin_le_one _
            _ = 2 * k * |scalarDeriv j ψ x| := mul_one _
      have hgrad_bd : ∀ j, |scalarDeriv j gc x| ≤ |scalarDeriv j ψ x| + k * |ψ x| := fun j => by
        rw [scalarDeriv_mul_cos j k hψ_diff1]
        have h1 := abs_sub (scalarDeriv j ψ x * Real.cos (k * x 0))
          ((if j = 0 then k else 0) * ψ x * Real.sin (k * x 0))
        refine h1.trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          calc
            |scalarDeriv j ψ x| * |Real.cos (k * x 0)| ≤ |scalarDeriv j ψ x| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |scalarDeriv j ψ x| := mul_one _
        · have hδ : |(if j = 0 then k else 0)| ≤ k := by
            split_ifs <;> simp [abs_of_nonneg hk_nonneg, hk_nonneg]
          rw [abs_mul, abs_mul]
          calc
            |(if j = 0 then k else 0)| * |ψ x| * |Real.sin (k * x 0)|
              ≤ k * |ψ x| * 1 := by
                gcongr
                exact Real.abs_sin_le_one _
            _ = k * |ψ x| := mul_one _
      calc
        ‖gribov A fc x - r • fc x‖
          ≤ |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j gc) x) - r * gc x| +
              ∑ j : Fin 4, ‖A j x‖ * |scalarDeriv j gc x| := hgb
        _ ≤ (∑ j : Fin 4, (|scalarDeriv j (scalarDeriv j ψ) x| + 2 * k * |scalarDeriv j ψ x|)) +
              ∑ j : Fin 4, ‖A j x‖ * (|scalarDeriv j ψ x| + k * |ψ x|) := by
            gcongr with j
            exact hgrad_bd j
        _ ≤ (∑ j : Fin 4, (R⁻¹ * |scalarDeriv j (scalarDeriv j φ) (R⁻¹ • (x - x0))| +
              R⁻¹ * (2 * k * |scalarDeriv j φ (R⁻¹ • (x - x0))|))) +
              ∑ j : Fin 4, R⁻¹ * (CA * |scalarDeriv j φ (R⁻¹ • (x - x0))| +
                CA * k * |φ (R⁻¹ • (x - x0))|) := by
            refine add_le_add (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_)
              (Finset.sum_le_sum fun j _ => hA_term j x)
            · rw [second_scalarDeriv_affine φ j hφ_diff1 (hφ_diff2 j) R x0,
                abs_mul, abs_mul, abs_of_pos hR_inv_pos]
              have : R⁻¹ * R⁻¹ ≤ R⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hR_inv_le1 hR_inv_pos.le
              nlinarith [abs_nonneg (scalarDeriv j (scalarDeriv j φ) (R⁻¹ • (x - x0)))]
            · rw [scalarDeriv_affine φ hφ_diff1 R x0 j, abs_mul,
                abs_of_pos hR_inv_pos]
              linarith
        _ = R⁻¹ * H (R⁻¹ • (x - x0)) := by
            simp only [H, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
    have hfs_res : ∀ x, ‖gribov A fs x - r • fs x‖ ≤ R⁻¹ * H (R⁻¹ • (x - x0)) := by
      intro x
      have hgb := gribov_sub_smul_bound A r (hgs_smooth.differentiable (by simp))
        (fun j => (contDiff_scalarDeriv j hgs_smooth).differentiable (by simp)) x
      have hlap : (∑ j : Fin 4, -scalarDeriv j (scalarDeriv j gs) x) - r * gs x =
          ∑ j : Fin 4, (-scalarDeriv j (scalarDeriv j ψ) x * Real.sin (k * x 0) -
            2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.cos (k * x 0)) := by
        have hterm : ∀ j : Fin 4, -scalarDeriv j (scalarDeriv j gs) x =
            (-scalarDeriv j (scalarDeriv j ψ) x * Real.sin (k * x 0) -
              2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.cos (k * x 0)) +
              (if j = 0 then k else 0) ^ 2 * (ψ x * Real.sin (k * x 0)) := fun j => by
          rw [second_scalarDeriv_mul_sin j k hψ_diff1 (hψ_diff2 j) x]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_delta_sq, hk_sq]
        simp only [gs]
        ring
      have hlap_bd : |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j gs) x) - r * gs x| ≤
          ∑ j : Fin 4, (|scalarDeriv j (scalarDeriv j ψ) x| + 2 * k * |scalarDeriv j ψ x|) := by
        rw [hlap]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h1 := abs_sub (-scalarDeriv j (scalarDeriv j ψ) x * Real.sin (k * x 0))
          (2 * (if j = 0 then k else 0) * scalarDeriv j ψ x * Real.cos (k * x 0))
        refine h1.trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          calc
            |scalarDeriv j (scalarDeriv j ψ) x| * |Real.sin (k * x 0)|
              ≤ |scalarDeriv j (scalarDeriv j ψ) x| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
            _ = |scalarDeriv j (scalarDeriv j ψ) x| := mul_one _
        · have hδ : |(if j = 0 then k else 0)| ≤ k := by
            split_ifs <;> simp [abs_of_nonneg hk_nonneg, hk_nonneg]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          calc
            2 * |(if j = 0 then k else 0)| * |scalarDeriv j ψ x| * |Real.cos (k * x 0)|
              ≤ 2 * k * |scalarDeriv j ψ x| * 1 := by
                gcongr
                exact Real.abs_cos_le_one _
            _ = 2 * k * |scalarDeriv j ψ x| := mul_one _
      have hgrad_bd : ∀ j, |scalarDeriv j gs x| ≤ |scalarDeriv j ψ x| + k * |ψ x| := fun j => by
        rw [scalarDeriv_mul_sin j k hψ_diff1]
        have h1 := abs_add_le (scalarDeriv j ψ x * Real.sin (k * x 0))
          ((if j = 0 then k else 0) * ψ x * Real.cos (k * x 0))
        refine h1.trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          calc
            |scalarDeriv j ψ x| * |Real.sin (k * x 0)| ≤ |scalarDeriv j ψ x| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
            _ = |scalarDeriv j ψ x| := mul_one _
        · have hδ : |(if j = 0 then k else 0)| ≤ k := by
            split_ifs <;> simp [abs_of_nonneg hk_nonneg, hk_nonneg]
          rw [abs_mul, abs_mul]
          calc
            |(if j = 0 then k else 0)| * |ψ x| * |Real.cos (k * x 0)|
              ≤ k * |ψ x| * 1 := by
                gcongr
                exact Real.abs_cos_le_one _
            _ = k * |ψ x| := mul_one _
      calc
        ‖gribov A fs x - r • fs x‖
          ≤ |(∑ j : Fin 4, -scalarDeriv j (scalarDeriv j gs) x) - r * gs x| +
              ∑ j : Fin 4, ‖A j x‖ * |scalarDeriv j gs x| := hgb
        _ ≤ (∑ j : Fin 4, (|scalarDeriv j (scalarDeriv j ψ) x| + 2 * k * |scalarDeriv j ψ x|)) +
              ∑ j : Fin 4, ‖A j x‖ * (|scalarDeriv j ψ x| + k * |ψ x|) := by
            gcongr with j
            exact hgrad_bd j
        _ ≤ (∑ j : Fin 4, (R⁻¹ * |scalarDeriv j (scalarDeriv j φ) (R⁻¹ • (x - x0))| +
              R⁻¹ * (2 * k * |scalarDeriv j φ (R⁻¹ • (x - x0))|))) +
              ∑ j : Fin 4, R⁻¹ * (CA * |scalarDeriv j φ (R⁻¹ • (x - x0))| +
                CA * k * |φ (R⁻¹ • (x - x0))|) := by
            refine add_le_add (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_)
              (Finset.sum_le_sum fun j _ => hA_term j x)
            · rw [second_scalarDeriv_affine φ j hφ_diff1 (hφ_diff2 j) R x0,
                abs_mul, abs_mul, abs_of_pos hR_inv_pos]
              have : R⁻¹ * R⁻¹ ≤ R⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hR_inv_le1 hR_inv_pos.le
              nlinarith [abs_nonneg (scalarDeriv j (scalarDeriv j φ) (R⁻¹ • (x - x0)))]
            · rw [scalarDeriv_affine φ hφ_diff1 R x0 j, abs_mul,
                abs_of_pos hR_inv_pos]
              linarith
        _ = R⁻¹ * H (R⁻¹ • (x - x0)) := by
            simp only [H, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
    -- Helper to apply inv bound to a test function f
    have htest_bound : ∀ f : Space → Coeff,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
        (∀ x, ‖gribov A f x - r • f x‖ ≤ R⁻¹ * H (R⁻¹ • (x - x0))) →
        ∫ x, ‖f x‖ ^ 2 ∂volume ≤ K ^ 2 * (R⁻¹ ^ 2 * (R ^ Module.finrank ℝ Space * IH)) := by
      intro f hf_sm hf_sp hf_bd
      rcases T.extendsTests f hf_sm hf_sp with ⟨u, hu, hTu⟩
      have hsh_ae : (shifted T r u : Space → Coeff) =ᵐ[volume] fun x => gribov A f x - r • f x := by
        have hsub : ((T.operator u - r • u.val : Hilbert) : Space → Coeff) =ᵐ[volume]
            (T.operator u : Space → Coeff) - (r • u.val : Hilbert) := Lp.coeFn_sub _ _
        have hsmul : ((r • u.val : Hilbert) : Space → Coeff) =ᵐ[volume]
            r • (u.val : Space → Coeff) := Lp.coeFn_smul _ _
        filter_upwards [hsub, hsmul, hu, hTu] with x hxsub hxsmul hxu hxTu
        change (T.operator u - r • u.val : Hilbert) x = gribov A f x - r • f x
        rw [hxsub, Pi.sub_apply, hxsmul, Pi.smul_apply, hxu, hxTu]
      have hnorm_le : ‖u.val‖ ≤ K * ‖shifted T r u‖ := by
        rw [← hinv u]
        exact inv.le_opNorm (shifted T r u)
      have hsq_le : ‖u.val‖ ^ 2 ≤ K ^ 2 * ‖shifted T r u‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [lp_norm_sq_eq_integral u.val f hu, lp_norm_sq_eq_integral (shifted T r u) _ hsh_ae] at hsq_le
      have hint_lhs : Integrable (fun x => ‖gribov A f x - r • f x‖ ^ 2) volume :=
        integrable_sq_of_ae_lp (shifted T r u) _ hsh_ae
      have hint_rhs : Integrable (fun x => R⁻¹ ^ 2 * (H (R⁻¹ • (x - x0))) ^ 2) volume := by
        have hcont : Continuous (fun x : Space => R⁻¹ ^ 2 * (H (R⁻¹ • (x - x0))) ^ 2) :=
          continuous_const.mul ((hH_cont.comp haff_smooth.continuous).pow 2)
        have hsupp : HasCompactSupport (fun x : Space => R⁻¹ ^ 2 * (H (R⁻¹ • (x - x0))) ^ 2) := by
          let e1 : Space ≃ₜ Space := Homeomorph.subRight x0
          let e2 : Space ≃ₜ Space := Homeomorph.smul (Units.mk0 R⁻¹ hR_inv_pos.ne')
          exact (hasCompactSupport_sq (hH_supp.comp_homeomorph (e1.trans e2))).mul_left
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hint_le : ∫ x, ‖gribov A f x - r • f x‖ ^ 2 ∂volume ≤
          ∫ x, R⁻¹ ^ 2 * (H (R⁻¹ • (x - x0))) ^ 2 ∂volume := by
        refine integral_mono hint_lhs hint_rhs (fun x => ?_)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf_bd x) 2
      have hint_eval : ∫ x, R⁻¹ ^ 2 * (H (R⁻¹ • (x - x0))) ^ 2 ∂volume =
          R⁻¹ ^ 2 * (R ^ Module.finrank ℝ Space * IH) := by
        rw [integral_const_mul, integral_affine_scale (fun y => (H y) ^ 2) hR_pos.le x0]
      calc
        ∫ x, ‖f x‖ ^ 2 ∂volume
          ≤ K ^ 2 * ∫ x, ‖gribov A f x - r • f x‖ ^ 2 ∂volume := hsq_le
        _ ≤ K ^ 2 * ∫ x, R⁻¹ ^ 2 * (H (R⁻¹ • (x - x0))) ^ 2 ∂volume :=
            mul_le_mul_of_nonneg_left hint_le (sq_nonneg K)
        _ = K ^ 2 * (R⁻¹ ^ 2 * (R ^ Module.finrank ℝ Space * IH)) := by rw [hint_eval]
    have hbc := htest_bound fc hfc_smooth hfc_supp hfc_res
    have hbs := htest_bound fs hfs_smooth hfs_supp hfs_res
    -- Sum ‖fc x‖^2 + ‖fs x‖^2 = (ψ x)^2
    have hfc_int : Integrable (fun x => ‖fc x‖ ^ 2) volume :=
      (show Continuous (fun x => ‖fc x‖ ^ 2) from hfc_smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq hfc_supp.norm)
    have hfs_int : Integrable (fun x => ‖fs x‖ ^ 2) volume :=
      (show Continuous (fun x => ‖fs x‖ ^ 2) from hfs_smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq hfs_supp.norm)
    have hsum_int : ∫ x, (ψ x) ^ 2 ∂volume =
        (∫ x, ‖fc x‖ ^ 2 ∂volume) + ∫ x, ‖fs x‖ ^ 2 ∂volume := by
      rw [← integral_add hfc_int hfs_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [fc, fs, gc, gs, norm_smul, Real.norm_eq_abs, norm_e0, mul_one, sq_abs]
      have htrig := Real.cos_sq_add_sin_sq (k * x 0)
      nlinarith
    have hψ_eval : ∫ x, (ψ x) ^ 2 ∂volume = R ^ Module.finrank ℝ Space * Iφ :=
      integral_affine_scale (fun y => (φ y) ^ 2) hR_pos.le x0
    have hcomb : R ^ Module.finrank ℝ Space * Iφ ≤
        R ^ Module.finrank ℝ Space * (2 * K ^ 2 * R⁻¹ ^ 2 * IH) := by
      linarith
    have hRpow_pos : 0 < R ^ Module.finrank ℝ Space := pow_pos hR_pos _
    exact le_of_mul_le_mul_left hcomb hRpow_pos
  -- Choose R large enough to get a contradiction
  set R : ℝ := 1 + 2 * K ^ 2 * IH / Iφ
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 2 * K ^ 2 * IH / Iφ := by positivity
    linarith
  have hR_pos : 0 < R := by linarith
  have hle := hmain_R R hR1
  have hR_sq_ge : R ≤ R ^ 2 := by nlinarith
  have hmul : R ^ 2 * Iφ ≤ 2 * K ^ 2 * IH := by
    have h1 := mul_le_mul_of_nonneg_left hle (sq_nonneg R)
    have hcancel : R ^ 2 * (2 * K ^ 2 * R⁻¹ ^ 2 * IH) = 2 * K ^ 2 * IH := by
      field_simp [hR_pos.ne']
    linarith
  have hgt : 2 * K ^ 2 * IH < R * Iφ := by
    have : R * Iφ = Iφ + 2 * K ^ 2 * IH := by
      simp only [R]
      field_simp [hIφ_pos.ne']
    linarith
  nlinarith

end OMA.P_mo_332884

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332884.main) := by
  exact OMA.P_mo_332884.disproof_main
