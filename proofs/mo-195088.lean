import OMAStatements.S_mo_195088

open OMA.S_mo_195088
open Set Filter Metric MeasureTheory Function InnerProductSpace
open scoped Topology Gradient InnerProductSpace ENNReal Laplacian

namespace OMA.P_mo_195088

def ann : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}
def disk : Set ℂ := ball 0 3
def shell : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

lemma ann_open : IsOpen ann :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma ann_subset_shell : ann ⊆ shell :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

lemma shell_closed : IsClosed shell :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma shell_bounded : Bornology.IsBounded shell :=
  Metric.isBounded_closedBall.subset (show shell ⊆ closedBall 0 2 from
    fun z hz => by simpa [mem_closedBall, dist_zero_right] using hz.2)

lemma shell_compact : IsCompact shell := isCompact_iff_isClosed_bounded.mpr ⟨shell_closed, shell_bounded⟩

lemma shell_subset_disk : shell ⊆ disk := by
  intro z hz
  rw [disk, mem_ball, dist_zero_right]
  exact hz.2.trans_lt (by norm_num)

lemma ann_nonempty : ann.Nonempty := by
  refine ⟨((3 / 2 : ℝ) : ℂ), ?_⟩
  norm_num [ann, Complex.norm_real, Real.norm_eq_abs]

lemma ann_connected : IsConnected ann := by
  let s : Set (ℂ × ℝ) := sphere 0 1 ×ˢ Ioo 1 2
  have hs : IsConnected s :=
    (isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
      0 (by norm_num)).prod (isConnected_Ioo (by norm_num))
  let F : ℂ × ℝ → ℂ := fun a => a.2 • a.1
  have heq : F '' s = ann := by
    ext z
    constructor
    · rintro ⟨⟨q, r⟩, hr, rfl⟩
      have hq : ‖q‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hr.1
      have hr₁ : 1 < r := hr.2.1
      have hr₂ : r < 2 := hr.2.2
      simpa [F, ann, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r), hq] using
        And.intro hr₁ hr₂
    · intro hz
      have hp : 0 < ‖z‖ := by have := hz.1; linarith
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz⟩, ?_⟩
      · simp [hp.ne']
      · simp [F, hp.ne']
  rw [← heq]
  exact hs.image F (by fun_prop)

noncomputable def sqNorm (z : ℂ) : ℝ := ‖z‖ ^ 2

lemma sqNorm_diff : ContDiff ℝ (⊤ : ℕ∞) sqNorm := contDiff_norm_sq ℝ

lemma sqNorm_deriv_self (z : ℂ) : fderiv ℝ sqNorm z z = 2 * ‖z‖ ^ 2 := by
  change fderiv ℝ (fun x : ℂ => ‖x‖ ^ 2) z z = _
  rw [fderiv_norm_sq_apply]
  simp [innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]

lemma radial_defining {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) (hr : 0 < r) :
    (∃ f : ℂ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) f z ∧ f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (‖y‖ < r ↔ f y < 0)) ∧
    (∃ f : ℂ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) f z ∧ f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (r < ‖y‖ ↔ f y < 0)) := by
  have hne : fderiv ℝ sqNorm z z ≠ 0 := by
    rw [sqNorm_deriv_self, hz]
    positivity
  constructor
  · refine ⟨fun y => sqNorm y - r ^ 2, (sqNorm_diff.sub contDiff_const).contDiffAt,
      by simp [sqNorm, hz], ?_, ?_⟩
    · rw [fderiv_sub_const]
      intro h
      exact hne (by simp [h])
    · exact Eventually.of_forall fun y => by
        simpa only [sqNorm, sub_neg] using (sq_lt_sq₀ (norm_nonneg y) hr.le).symm
  · refine ⟨fun y => r ^ 2 - sqNorm y, (contDiff_const.sub sqNorm_diff).contDiffAt,
      by simp [sqNorm, hz], ?_, ?_⟩
    · rw [fderiv_const_sub]
      intro h
      exact hne (by simpa using congrArg (fun a : ℂ →L[ℝ] ℝ => a z) h)
    · exact Eventually.of_forall fun y => by
        simpa only [sqNorm, sub_neg] using (sq_lt_sq₀ hr.le (norm_nonneg y)).symm

lemma ann_domain : SmoothDomain ann := by
  refine ⟨ann_open, ann_connected, shell_bounded.subset ann_subset_shell, ?_⟩
  intro z hz
  rw [frontier, ann_open.interior_eq] at hz
  have hs := closure_minimal ann_subset_shell shell_closed hz.1
  have he : ‖z‖ = 1 ∨ ‖z‖ = 2 := by
    by_contra hn
    push Not at hn
    exact hz.2 ⟨lt_of_le_of_ne hs.1 (Ne.symm hn.1), lt_of_le_of_ne hs.2 hn.2⟩
  rcases he with he | he
  · obtain ⟨f, hf, hfz, hdf, hnear⟩ := (radial_defining he (by norm_num)).2
    refine ⟨f, hf, hfz, hdf, ?_⟩
    filter_upwards [hnear, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖z‖ < (2 : ℝ) by rw [he]; norm_num)] with y h₁ h₂
    simpa [ann, h₂] using h₁
  · obtain ⟨f, hf, hfz, hdf, hnear⟩ := (radial_defining he (by norm_num)).1
    refine ⟨f, hf, hfz, hdf, ?_⟩
    filter_upwards [hnear, (isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (1 : ℝ) < ‖z‖ by rw [he]; norm_num)] with y h₁ h₂
    simpa [ann, h₂] using h₁

lemma disk_domain : SmoothDomain disk := by
  refine ⟨isOpen_ball, isConnected_ball (by norm_num), Metric.isBounded_ball, ?_⟩
  intro z hz
  have hz' : ‖z‖ = 3 := by
    rw [disk, frontier_ball (0 : ℂ) (by norm_num : (3 : ℝ) ≠ 0), mem_sphere, dist_zero_right] at hz
    exact hz
  obtain ⟨f, hf, hfz, hdf, hnear⟩ := (radial_defining hz' (by norm_num)).1
  exact ⟨f, hf, hfz, hdf, by simpa [disk, mem_ball, dist_zero_right] using hnear⟩

lemma test_deriv_support {U : Set ℂ} {φ : ℂ → ℝ} (ht : Test U φ) (v : ℂ) :
    tsupport (fun z => fderiv ℝ φ z v) ⊆ U :=
  (tsupport_fderiv_apply_subset ℝ v).trans ht.2.2

lemma integrable_product {U : Set ℂ} {a b : ℂ → ℝ}
    (ha : ∀ z ∈ U, ContinuousAt a z) (hb : Continuous b)
    (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ U) :
    Integrable (fun z => a z * b z) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hbc.of_isClosed_subset
    (isClosed_tsupport (fun z => a z * b z)) tsupport_mul_subset_right)
  apply continuous_of_tsupport
  intro z hz
  exact (ha z (hbs (tsupport_mul_subset_right hz))).mul hb.continuousAt

lemma parts {U : Set ℂ} {a φ : ℂ → ℝ} (ha : ∀ z ∈ U, ContDiffAt ℝ 1 a z)
    (ht : Test U φ) (v : ℂ) :
    (∫ z in U, a z * fderiv ℝ φ z v) =
      -(∫ z in U, fderiv ℝ a z v * φ z) := by
  have ha₀ : ∀ z ∈ U, ContinuousAt a z := fun z hz => (ha z hz).continuousAt
  have ha₁ : ∀ z ∈ U, ContinuousAt (fun y => fderiv ℝ a y v) z := by
    intro z hz
    exact ((ha z hz).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const
  have hc : Continuous (fun z => fderiv ℝ φ z v) :=
    (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ := ht.1.continuous
  have hs := test_deriv_support ht v
  have hleft : ∀ z, z ∉ U → a z * fderiv ℝ φ z v = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), mul_zero]
  have hright : ∀ z, z ∉ U → fderiv ℝ a z v * φ z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (ht.2.2 h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact integrable_product ha₁ hφ ht.2.1 ht.2.2
  · exact integrable_product ha₀ hc (ht.2.1.fderiv_apply ℝ v) hs
  · exact integrable_product ha₀ hφ ht.2.1 ht.2.2
  · exact fun z hz => (ha z (ht.2.2 hz)).differentiableAt (by simp)
  · exact fun z _ => ht.1.differentiable (by simp) z

noncomputable def logRadius (z : ℂ) : ℝ := Real.log ‖z‖
noncomputable def w : ℂ → ℂ := gradient logRadius

lemma log_harmonic {z : ℂ} (hz : z ≠ 0) : HarmonicAt logRadius z := by
  exact (show AnalyticAt ℂ (fun z : ℂ => z) z by fun_prop).harmonicAt_log_norm hz

lemma log_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) logRadius z := by
  exact (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)

lemma log_deriv_self {z : ℂ} (hz : z ≠ 0) : fderiv ℝ logRadius z z = 1 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : logRadius = fun z => (Real.log (sqNorm z)) / 2 := by
    funext z
    simp [logRadius, sqNorm, Real.log_pow]
  have hd := (((Real.hasDerivAt_log (pow_ne_zero 2 hp.ne')).div_const 2).comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt).fderiv
  rw [he]
  change fderiv ℝ ((fun t : ℝ => Real.log t / 2) ∘ fun x : ℂ => ‖x‖ ^ 2) z z = 1
  rw [hd]
  simp [innerSL_apply_apply, real_inner_self_eq_norm_sq, hp.ne'] <;> field_simp

lemma w_nonzero {z : ℂ} (hz : z ≠ 0) : w z ≠ 0 := by
  intro he
  have hh := inner_gradient_left (𝕜 := ℝ) (f := logRadius) (x := z) (y := z)
  change ⟪w z, z⟫_ℝ = _ at hh
  simp [he, log_deriv_self hz] at hh

lemma shell_ne_zero {z : ℂ} (hz : z ∈ shell) : z ≠ 0 := by
  intro he
  have hh := hz.1
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa [he] using hh)

lemma memLp_shell {F : Type} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f shell) : MemLp f 2 (volume.restrict ann) := by
  let : IsFiniteMeasure (volume.restrict ann) :=
    ⟨by simpa [Measure.restrict_apply_univ] using
      ((measure_mono ann_subset_shell).trans_lt (shell_compact.measure_lt_top (μ := volume)))⟩
  obtain ⟨C, hC⟩ := shell_compact.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono ann_subset_shell).aestronglyMeasurable ann_open.measurableSet)
    C (ae_restrict_of_forall_mem ann_open.measurableSet fun z hz => hC z (ann_subset_shell hz))

lemma log_mem : MemLp logRadius 2 (volume.restrict ann) :=
  memLp_shell fun _ hz => (log_smooth (shell_ne_zero hz)).continuousAt.continuousWithinAt

lemma w_mem : MemLp w 2 (volume.restrict ann) := by
  apply memLp_shell
  intro z hz
  exact (((InnerProductSpace.toDual ℝ ℂ).symm.continuous.continuousAt).comp
    ((log_smooth (shell_ne_zero hz)).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt

lemma log_sobolev : Sobolev 2 ann logRadius w := by
  refine ⟨by simpa using log_mem, by simpa using w_mem, ?_⟩
  intro φ hφ v
  simpa [w, inner_gradient_left] using
    parts (fun z hz => (log_smooth (shell_ne_zero (ann_subset_shell hz))).of_le (by simp)) hφ v


lemma inner_two (a b : ℂ) :
    ⟪a, b⟫_ℝ = ⟪a, (1 : ℂ)⟫_ℝ * ⟪b, (1 : ℂ)⟫_ℝ +
      ⟪a, Complex.I⟫_ℝ * ⟪b, Complex.I⟫_ℝ := by
  simpa [Fin.sum_univ_two, real_inner_comm (y := b)] using
    (Complex.orthonormalBasisOneI.sum_inner_mul_inner a b).symm

lemma log_derivative_smooth {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fderiv ℝ logRadius) z :=
  (log_harmonic hz).1.fderiv_right_succ

lemma log_second {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ logRadius y 1) z 1 +
      fderiv ℝ (fun y => fderiv ℝ logRadius y Complex.I) z Complex.I = 0 := by
  have h : (Δ logRadius) z = 0 := (log_harmonic hz).2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at h
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hdir (v : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ logRadius y v) z v =
        fderiv ℝ (fderiv ℝ logRadius) z v v := by
    rw [fderiv_clm_apply (log_derivative_smooth hz).differentiableAt_one
      (differentiableAt_const v)]
    simp
  rw [hdir, hdir]
  exact h

/- The logarithm is harmonic on the annulus, so its gradient annihilates smooth
compactly supported corrections by integration by parts. -/
lemma correction_orthogonal {φ : ℂ → ℝ} (ht : Test ann φ) :
    (∫ z in ann, ⟪w z, gradient φ z⟫_ℝ) = 0 := by
  let a (v : ℂ) (z : ℂ) := fderiv ℝ logRadius z v
  have ha (v : ℂ) : ∀ z ∈ ann, ContDiffAt ℝ 1 (a v) z := fun z hz =>
    (log_derivative_smooth (shell_ne_zero (ann_subset_shell hz))).clm_apply contDiffAt_const
  have hpieces (v : ℂ) : IntegrableOn (fun z => a v z * fderiv ℝ φ z v) ann := by
    apply Integrable.integrableOn
    apply integrable_product (fun z hz => (ha v z hz).continuousAt)
    · exact (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
    · exact ht.2.1.fderiv_apply ℝ v
    · exact test_deriv_support ht v
  have hparts (v : ℂ) : IntegrableOn (fun z => fderiv ℝ (a v) z v * φ z) ann := by
    apply Integrable.integrableOn
    exact integrable_product (fun z hz =>
      ((ha v z hz).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)
      ht.1.continuous ht.2.1 ht.2.2
  calc
    (∫ z in ann, ⟪w z, gradient φ z⟫_ℝ) =
        ∫ z in ann, (a 1 z * fderiv ℝ φ z 1 +
          a Complex.I z * fderiv ℝ φ z Complex.I) := by
      congr 1
      funext z
      rw [inner_two (w z) (gradient φ z)]
      simp only [w, a, inner_gradient_left]
    _ = -(∫ z in ann, (fderiv ℝ (a 1) z 1 + fderiv ℝ (a Complex.I) z Complex.I) * φ z) := by
      rw [integral_add (hpieces 1) (hpieces Complex.I), parts (ha 1) ht, parts (ha Complex.I) ht]
      simp only [add_mul]
      rw [integral_add (hparts 1) (hparts Complex.I)]
      ring
    _ = 0 := by
      rw [show (∫ z in ann, (fderiv ℝ (a 1) z 1 + fderiv ℝ (a Complex.I) z Complex.I) * φ z)
          = 0 from by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro z hz
        rw [show fderiv ℝ (a 1) z 1 + fderiv ℝ (a Complex.I) z Complex.I = 0 from
          log_second (shell_ne_zero (ann_subset_shell hz)), zero_mul]]
      simp

/- These radial tests are constant in the hole and zero outside the annulus.
Their gradients approach the gradient of the logarithm on the annulus. -/
noncomputable def profile (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((n : ℝ) * t) *
    Real.smoothTransition ((n : ℝ) * (Real.log 2 - t))

lemma profile_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (profile n) := by
  unfold profile
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma profile_nonneg (n : ℕ) (t : ℝ) : 0 ≤ profile n t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma profile_le_one (n : ℕ) (t : ℝ) : profile n t ≤ 1 := by
  unfold profile
  nlinarith [mul_le_mul (Real.smoothTransition.le_one ((n : ℝ) * t))
    (Real.smoothTransition.le_one ((n : ℝ) * (Real.log 2 - t)))
    (Real.smoothTransition.nonneg ((n : ℝ) * (Real.log 2 - t))) zero_le_one]

lemma profile_zero_left (n : ℕ) {t : ℝ} (ht : t ≤ 0) : profile n t = 0 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg n) ht)]

lemma profile_zero_right (n : ℕ) {t : ℝ} (ht : Real.log 2 ≤ t) : profile n t = 0 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg n) (sub_nonpos.mpr ht))]

lemma profile_eventually_one {t : ℝ} (ht : 0 < t) (ht' : t < Real.log 2) :
    ∀ᶠ n : ℕ in atTop, profile n t = 1 := by
  let s := Real.log 2 - t
  have hs : 0 < s := sub_pos.mpr ht'
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1 / t) (1 / s))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := (div_le_iff₀ ht).mp ((le_max_left _ _).trans (hN.trans hNn))
  have h₂ := (div_le_iff₀ hs).mp ((le_max_right _ _).trans (hN.trans hNn))
  rw [profile, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, one_mul]

noncomputable def primitive (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in Real.log 2..t, profile n u

lemma primitive_deriv (n : ℕ) (t : ℝ) : HasDerivAt (primitive n) (profile n t) t := by
  have h := (profile_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma primitive_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (primitive n) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (primitive_deriv n t).differentiableAt, ?_⟩
  simpa only [(show deriv (primitive n) = profile n from funext fun t =>
        (primitive_deriv n t).deriv)] using profile_smooth n

lemma primitive_constant_left (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    primitive n t = primitive n 0 := by
  have h := (profile_smooth n).continuous
  have hzero : (∫ u in (0 : ℝ)..t, profile n u) = 0 := by
    calc
      (∫ u in (0 : ℝ)..t, profile n u) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun y hy => profile_zero_left n ?_
        rw [Set.uIcc_of_ge ht] at hy
        exact hy.2
      _ = 0 := intervalIntegral.integral_zero
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h.intervalIntegrable (Real.log 2) 0) (h.intervalIntegrable 0 t)
  rw [hzero, add_zero] at hadd
  exact hadd.symm

lemma primitive_zero_right (n : ℕ) {t : ℝ} (ht : Real.log 2 ≤ t) :
    primitive n t = 0 := by
  calc
    primitive n t = ∫ _ in Real.log 2..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => profile_zero_right n ?_
      rw [Set.uIcc_of_le ht] at hy
      exact hy.1
    _ = 0 := intervalIntegral.integral_zero

noncomputable def radialTest (n : ℕ) (z : ℂ) : ℝ := primitive n (logRadius z)

lemma radial_locally_const (n : ℕ) :
    radialTest n =ᶠ[𝓝 (0 : ℂ)] fun _ => primitive n 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : ℂ)‖ < (1 : ℝ) by simp)] with z hz
  exact primitive_constant_left n (Real.log_nonpos (norm_nonneg z) hz.le)

lemma radial_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialTest n) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq (radial_locally_const n)
  · exact (primitive_smooth n).contDiffAt.comp z (log_smooth hz)

lemma radial_test (n : ℕ) : Test disk (radialTest n) := by
  have hs : tsupport (radialTest n) ⊆ closedBall 0 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra hout
    have hh : (2 : ℝ) < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hout
    exact hz (primitive_zero_right n (Real.log_le_log (by norm_num) hh.le))
  exact ⟨radial_smooth n, (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans (closedBall_subset_ball (by norm_num))⟩

lemma radial_gradient (n : ℕ) (z : ℂ) :
    gradient (radialTest n) z = profile n (logRadius z) • w z := by
  by_cases hz : z = 0
  · subst hz
    rw [(radial_locally_const n).gradient_eq, gradient_fun_const]
    simp [logRadius, profile_zero_left]
  · have h := (primitive_deriv n (logRadius z)).comp_hasFDerivAt z
        ((log_smooth hz).differentiableAt (by simp)).hasFDerivAt
    unfold gradient w
    rw [show fderiv ℝ (radialTest n) z = _ from h.fderiv]
    simp only [map_smul, gradient]

lemma radial_gradient_vanishes (n : ℕ) {z : ℂ} (hz : z ∉ ann) :
    gradient (radialTest n) z = 0 := by
  rw [radial_gradient, logRadius]
  change ¬ (1 < ‖z‖ ∧ ‖z‖ < 2) at hz
  have hh : ‖z‖ ≤ 1 ∨ 2 ≤ ‖z‖ := by
    by_cases h : ‖z‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun h₂ => hz ⟨lt_of_not_ge h, h₂⟩)
  rcases hh with hh | hh
  · rw [profile_zero_left n (Real.log_nonpos (norm_nonneg z) hh), zero_smul]
  · rw [profile_zero_right n (Real.log_le_log (by norm_num) hh), zero_smul]

lemma ann_subset_disk : ann ⊆ disk := ann_subset_shell.trans shell_subset_disk

lemma harmonic_orthogonal {g : ℂ → ℂ}
    (hg : MemLp g 2 (volume.restrict ann)) (hh : WeakPHarmonic 2 disk g) :
    (∫ z in ann, ⟪g z, w z⟫_ℝ) = 0 := by
  let F (n : ℕ) (z : ℂ) := profile n (logRadius z) * ⟪g z, w z⟫_ℝ
  let μ := (volume : Measure ℂ).restrict ann
  have hpair : AEStronglyMeasurable (fun z => ⟪g z, w z⟫_ℝ) μ :=
    hg.1.inner w_mem.1
  have hFn (n : ℕ) : (∫ z, F n z ∂μ) = 0 := by
    have q := hh _ (radial_test n)
    simp only [sub_self, Real.rpow_zero, one_smul] at q
    have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := (volume : Measure ℂ)) (f := fun z => ⟪g z, gradient (radialTest n) z⟫_ℝ)
      (isOpen_ball.measurableSet : MeasurableSet disk) ann_subset_disk
      (fun z hz => by rw [radial_gradient_vanishes n hz.2, inner_zero_right])
    change (∫ z in disk, ⟪g z, gradient (radialTest n) z⟫_ℝ) = _ at he
    rw [he] at q
    simpa only [μ, F, radial_gradient, real_inner_smul_right] using q
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := fun z => ⟪g z, w z⟫_ℝ) (l := atTop)
    (fun z => ‖g z‖ * ‖w z‖)
  have hlim : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, ⟪g z, w z⟫_ℝ ∂μ)) := by
    apply ht
    · exact Eventually.of_forall fun n =>
        ((profile_smooth n).continuous.measurable.comp
          (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul hpair
    · exact Eventually.of_forall fun n => ae_of_all μ fun z => by
        change ‖profile n (logRadius z) * ⟪g z, w z⟫_ℝ‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (profile_nonneg n _)]
        calc
          _ ≤ 1 * ‖⟪g z, w z⟫_ℝ‖ :=
            mul_le_mul_of_nonneg_right (profile_le_one _ _) (norm_nonneg _)
          _ ≤ _ := by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (g z) (w z)
    · exact hg.norm.integrable_mul w_mem.norm (p := 2) (q := 2)
    · apply ae_restrict_of_forall_mem ann_open.measurableSet
      intro z hz
      have hp : 0 < ‖z‖ := lt_trans zero_lt_one hz.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [profile_eventually_one (Real.log_pos hz.1)
        (Real.log_lt_log hp hz.2)] with n hn
      simp [F, logRadius, hn]
  have hzero : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa [hFn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hlim hzero

noncomputable def wLp : Lp ℂ 2 (volume.restrict ann) := w_mem.toLp w

lemma wLp_pos : 0 < ‖wLp‖ := by
  by_contra! h
  have hz : wLp = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have he := (MemLp.coeFn_toLp w_mem).symm.trans (hz ▸ Lp.coeFn_zero ℂ 2 (volume.restrict ann))
  have hempty : ∀ᵐ z ∂volume.restrict ann, False := by
    filter_upwards [he, ae_restrict_mem ann_open.measurableSet] with z hz₁ hz₂
    exact w_nonzero (shell_ne_zero (ann_subset_shell hz₂)) hz₁
  have hvol := ann_open.measure_pos (volume : Measure ℂ) ann_nonempty
  exact hvol.ne' (by simpa [ae_iff] using hempty)

lemma inner_wLp {g : ℂ → ℂ} (hg : MemLp g 2 (volume.restrict ann)) :
    ⟪hg.toLp g, wLp⟫_ℝ = ∫ z in ann, ⟪g z, w z⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hg, MemLp.coeFn_toLp w_mem] with z h₁ h₂
  change ⟪hg.toLp g z, w_mem.toLp w z⟫_ℝ = _
  rw [h₁, h₂]

end OMA.P_mo_195088

open OMA.P_mo_195088

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195088.main) := by
  intro H
  let ε : ℝ≥0∞ := ENNReal.ofReal (‖wLp‖ / 2)
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (half_pos wLp_pos)
  obtain ⟨u, g, φ, hu, hph, hφ, _, hdist⟩ :=
    H ℂ (by simp [Complex.finrank_real_complex]) ann disk ann_domain disk_domain
      (closure_minimal ann_subset_shell shell_closed |>.trans shell_subset_disk)
      2 (by norm_num) logRadius w log_sobolev ε hε
  have hg : MemLp g 2 (volume.restrict ann) := by
    have h := hu.2.1.mono_measure (Measure.restrict_mono ann_subset_disk le_rfl)
    simpa using h
  have hφm : MemLp (gradient φ) 2 (volume.restrict ann) := by
    apply memLp_shell
    exact ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      (hφ.1.continuous_fderiv (by simp))).continuousOn
  have hf := (w_mem.sub hg).sub hφm
  let r := wLp - hg.toLp g - hφm.toLp (gradient φ)
  have hr : ‖r‖ < ‖wLp‖ / 2 := by
    have hdist' : eLpNorm (fun z => w z - g z - gradient φ z) 2 (volume.restrict ann) < ε := by
      simpa using hdist
    have he : ‖r‖ₑ < ε := by
      rw [show r = hf.toLp (fun z => w z - g z - gradient φ z) by
        rfl, Lp.enorm_toLp]
      exact hdist'
    have hh := (ENNReal.toReal_lt_toReal (ne_of_lt (he.trans_le le_top))
      ENNReal.ofReal_ne_top).mpr he
    have hnon : 0 ≤ ‖wLp‖ / 2 := by positivity
    simpa only [ε, ENNReal.toReal_ofReal hnon, toReal_enorm] using hh
  have hgorth : ⟪hg.toLp g, wLp⟫_ℝ = 0 :=
    (inner_wLp hg).trans (harmonic_orthogonal hg hph)
  have hφorth : ⟪hφm.toLp (gradient φ), wLp⟫_ℝ = 0 := by
    rw [inner_wLp hφm, ← correction_orthogonal hφ]
    congr 1
    funext z
    exact real_inner_comm _ _
  have hpair : ⟪r, wLp⟫_ℝ = ‖wLp‖ ^ 2 := by
    rw [show r = wLp - hg.toLp g - hφm.toLp (gradient φ) from rfl,
      inner_sub_left, inner_sub_left, hgorth, hφorth, sub_zero, sub_zero,
      real_inner_self_eq_norm_sq]
  have hcs := real_inner_le_norm r wLp
  rw [hpair] at hcs
  nlinarith [mul_lt_mul_of_pos_right hr wLp_pos]
