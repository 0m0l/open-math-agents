import OMAStatements.S_arxiv_2205_12582

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OMA.S_arxiv_2205_12582.Disp

noncomputable def E : Ambient 2 := basis (Fin.last 2)

lemma inner_E (x : Ambient 2) : ⟪E, x⟫ = height x := by
  simp [E, basis, height, EuclideanSpace.inner_single_left]

lemma norm_E : ‖E‖ = 1 := by simp [E, basis]

lemma height_E : height E = 1 := by simp [E, basis, height]

lemma height_eq : (height : Ambient 2 → ℝ) = fun x => ⟪E, x⟫ := by
  funext x; rw [inner_E]

lemma grad_affine (c d : ℝ) (x : Ambient 2) :
    gradient (fun y => c * ⟪E, y⟫ + d) x = c • E := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((innerSL ℝ E).hasFDerivAt (x := x)).const_mul c).add_const d
  have e : InnerProductSpace.toDual ℝ (Ambient 2) (c • E) = c • innerSL ℝ E := by
    ext v; simp
  rw [e]; exact h

lemma fderiv_affine (c d : ℝ) (x v : Ambient 2) :
    fderiv ℝ (fun y => c * ⟪E, y⟫ + d) x v = c * ⟪E, v⟫ := by
  have h := (((innerSL ℝ E).hasFDerivAt (x := x)).const_mul c).add_const d
  rw [show (fun y => c * ⟪E, y⟫ + d) = fun y => c * (innerSL ℝ E) y + d from rfl, h.fderiv]
  simp

lemma grad_cut (x : Ambient 2) :
    gradient (fun y : Ambient 2 => 2 - ‖y‖ ^ 2) x = (-2 : ℝ) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub (2 : ℝ)
  have e : InnerProductSpace.toDual ℝ (Ambient 2) ((-2 : ℝ) • x) = -(2 • innerSL ℝ x) := by
    ext v; simp
  rw [e]; exact h

lemma normsq3 (x : Ambient 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]

lemma normsq2 (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]

noncomputable def g (y : EuclideanSpace ℝ (Fin 2)) : Ambient 2 := !₂[y 0, y 1, 1]

lemma g_isometry : Isometry g := by
  rw [isometry_iff_dist_eq]
  intro y z
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [g, Fin.sum_univ_three, Fin.sum_univ_two]

def K : Set (Ambient 2) :=
  {x | 0 < height x ∧ 1 * ⟪E, x⟫ + -1 = 0 ∧ 0 ≤ 2 - ‖x‖ ^ 2}

lemma K_eq : K = g '' Metric.closedBall 0 1 := by
  ext x
  simp only [K, mem_ofPred_eq, inner_E, mem_image, Metric.mem_closedBall, dist_zero_right]
  have hl : height x = x 2 := rfl
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨!₂[x 0, x 1], ?_, ?_⟩
    · have := normsq3 x
      have h3 := normsq2 (!₂[x 0, x 1])
      simp at h3
      have hx2 : x 2 = 1 := by rw [← hl]; linarith
      have : ‖(!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
        rw [h3]; nlinarith
      nlinarith [norm_nonneg (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))]
    · have hx2 : x 2 = 1 := by rw [← hl]; linarith
      ext i; fin_cases i <;> simp [g, hx2]
  · rintro ⟨y, hy, rfl⟩
    have h3 := normsq3 (g y)
    have h2 := normsq2 y
    simp [g] at h3
    have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    refine ⟨?_, ?_, ?_⟩ <;> (simp [g, height]; try nlinarith)


lemma K_compact : IsCompact K := by
  rw [K_eq]; exact (isCompact_closedBall 0 1).image g_isometry.continuous

lemma K_meas : MeasurableSet K := K_compact.measurableSet

lemma K_height {x : Ambient 2} (hx : x ∈ K) : height x = 1 := by
  have := hx.2.1; rw [inner_E] at this; linarith

lemma K_norm {x : Ambient 2} (hx : x ∈ K) : ‖x‖ ^ 2 ≤ 2 := by
  have := hx.2.2; linarith

noncomputable def Msurf : Surface 2 where
  neighborhood := {x | 0 < height x}
  open_neighborhood := by
    rw [height_eq]; exact isOpen_lt continuous_const (continuous_const.inner continuous_id)
  positive_height := fun x hx => hx
  level := fun y => 1 * ⟪E, y⟫ + -1
  cut := fun y => 2 - ‖y‖ ^ 2
  smooth_level := ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).add
    contDiff_const).contDiffOn
  smooth_cut := (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  regular_level := by
    intro x _ _
    rw [grad_affine, one_smul]
    intro h0; have := norm_E; rw [h0, norm_zero] at this; norm_num at this
  regular_boundary := by
    intro x _ h1 h2 a b hab
    rw [grad_affine, grad_cut] at hab
    have i1 := congrArg (fun v => ⟪E, v⟫) hab
    have i2 := congrArg (fun v => ⟪x, v⟫) hab
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_E,
      inner_zero_right] at i1 i2
    rw [real_inner_comm] at i2
    rw [inner_E] at i1 i2 h1
    have hh : height x = 1 := by linarith
    have hn : ‖x‖ ^ 2 = 2 := by linarith
    rw [hh, hn] at i2; rw [hh] at i1
    constructor <;> nlinarith
  compact_surface := K_compact

lemma carrier_M : carrier Msurf = K := rfl

lemma normal_M (x : Ambient 2) : normal Msurf x = E := by
  show ‖gradient (fun y => 1 * ⟪E, y⟫ + -1) x‖⁻¹ • gradient (fun y => 1 * ⟪E, y⟫ + -1) x = E
  rw [grad_affine, one_smul, norm_E, inv_one, one_smul]

lemma mean_M (x : Ambient 2) : mean Msurf x = -1 := by
  have : normal Msurf = fun _ => E := funext normal_M
  simp [mean, this, height_E]

noncomputable def F (t : ℝ) : Ambient 2 → ℝ := fun y => t * ⟪E, y⟫ + (1 - t)

lemma F_K (t : ℝ) {x : Ambient 2} (hx : x ∈ K) : F t x = 1 := by
  simp [F, inner_E, K_height hx]

lemma tgs_M (t x) : tangentGradSize Msurf (F t) x = 0 := by
  unfold tangentGradSize
  rw [normal_M, show F t = fun y => t * ⟪E, y⟫ + (1 - t) from rfl, grad_affine]
  simp [inner_smul_left, real_inner_self_eq_norm_sq, norm_E]

lemma nd_M (t : ℝ) {x : Ambient 2} (hx : x ∈ K) :
    normalDerivative Msurf (F t) x = radial x * t + (1 - radial x) := by
  have h1 := K_height hx
  have hf := F_K t hx
  simp only [normalDerivative, normal_M, hf, h1, height_E]
  rw [show F t = fun y => t * ⟪E, y⟫ + (1 - t) from rfl, fderiv_affine, real_inner_self_eq_norm_sq,
    norm_E, real_inner_comm, inner_E, h1]
  ring

lemma area_eq : area Msurf = μHE[2].restrict K := by
  unfold area
  rw [carrier_M, restrict_withDensity K_meas]
  calc (μHE[2].restrict K).withDensity (density 2)
      = (μHE[2].restrict K).withDensity 1 := by
        apply withDensity_congr_ae
        filter_upwards [ae_restrict_mem K_meas] with x hx
        simp [density, K_height hx]
    _ = _ := withDensity_one

lemma muK : μHE[2] K = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [K_eq, g_isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

lemma muK_fin : μHE[2] K ≠ ∞ := by
  rw [muK]; exact measure_closedBall_lt_top.ne

lemma muK_pos : 0 < μHE[2] K := by
  rw [muK]; exact Metric.measure_closedBall_pos volume 0 one_pos

end OMA.S_arxiv_2205_12582.Disp

open OMA.S_arxiv_2205_12582 OMA.S_arxiv_2205_12582.Disp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) := by
  intro h
  obtain ⟨C, hC, hM⟩ := h 2 le_rfl
  haveI : IsFiniteMeasure (μHE[2].restrict K) := isFiniteMeasure_restrict.mpr muK_fin
  set A : ℝ := (μHE[2].restrict K).real univ with hA
  have hApos : 0 < A := by
    rw [hA, measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos muK_pos.ne' muK_fin
  set b : ℝ := ∫ x, (1 : ℝ) ∂boundaryArea Msurf with hb
  set t : ℝ := 2 + 2 * (|b| + 1) / A with ht
  have ht2 : 2 ≤ t := by
    have : 0 ≤ 2 * (|b| + 1) / A := by positivity
    linarith
  have hFs : ContDiffOn ℝ ⊤ (F t) Msurf.neighborhood :=
    ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).add contDiff_const).contDiffOn
  have hFp : ∀ x ∈ carrier Msurf, 0 < F t x := fun x hx => by rw [F_K t hx]; norm_num
  have key := hM Msurf (F t) hFs hFp
  -- right side nonnegative
  have hR : 0 ≤ C * (∫ x, (F t x) ^ ((2 : ℕ) / ((2 : ℕ) - 1 : ℝ)) ∂area Msurf) ^
      (((2 : ℕ) - 1 : ℝ) / (2 : ℕ)) := by
    apply mul_nonneg hC.le
    apply Real.rpow_nonneg
    apply integral_nonneg_of_ae
    rw [area_eq]
    filter_upwards [ae_restrict_mem K_meas] with x hx
    rw [F_K t hx]; simp
  -- left side negative
  have hL : lhs Msurf (F t) < 0 := by
    unfold lhs
    rw [area_eq]
    have i1 : ∫ x, radial x * Real.sqrt ((F t x)^2 * (mean Msurf x)^2 +
        (tangentGradSize Msurf (F t) x)^2) - normalDerivative Msurf (F t) x ∂(μHE[2].restrict K)
        = ∫ x, ((‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1) ∂(μHE[2].restrict K) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem K_meas] with x hx
      rw [mean_M, tgs_M, nd_M t hx, F_K t hx]
      have : radial x = (‖x‖ ^ 2 + 1) / 2 := by
        simp [radial, K_height hx]
      rw [this]; simp; ring
    have hint : Integrable (fun x : Ambient 2 => (‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1)
        (μHE[2].restrict K) := by
      refine Measure.integrableOn_of_bounded (M := 3 / 2 * t + 1) muK_fin
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem K_meas] with x hx
      have := K_norm hx
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg ‖x‖]
    have i2 : ∫ x, ((‖x‖ ^ 2 + 1) / 2 * (2 - t) - 1) ∂(μHE[2].restrict K)
        ≤ ∫ x, (-(t / 2)) ∂(μHE[2].restrict K) := by
      apply integral_mono hint (integrable_const _)
      intro x
      simp only
      nlinarith [sq_nonneg ‖x‖]
    rw [integral_const, smul_eq_mul, ← hA] at i2
    have i3 : ∫ x, F t x ∂boundaryArea Msurf = b := by
      apply integral_congr_ae
      have hsub : boundary Msurf ⊆ K := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.ge⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_restrict_mem K_meas)]
        with x hx
      rw [F_K t hx]
    rw [i1, i3]
    have : A * (t / 2) = A + (|b| + 1) := by
      rw [ht]; field_simp
    have hbb := le_abs_self b
    nlinarith
  linarith
