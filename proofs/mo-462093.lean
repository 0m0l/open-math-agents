import OMAStatements.S_mo_462093
import Mathlib

-- Credit: @mjkang-estrella

namespace OMA.S_mo_462093

open Filter Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

private noncomputable def axis (n : ℕ) : ℝ →L[ℝ] E :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 n

@[local simp] private lemma axis_apply (n : ℕ) (a : ℝ) :
    axis n a = lp.single 2 n a := rfl

private lemma norm_axis (n : ℕ) (a : ℝ) : ‖axis n a‖ = ‖a‖ := by
  rw [axis_apply, lp.norm_single (by norm_num)]

private lemma dense_submodule (S : Submodule ℝ E)
    (hS : ∀ n a, axis n a ∈ S) : Dense (S : Set E) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x) ?_
  exact Eventually.of_forall fun s => S.sum_mem fun n _ => by simpa using hS n (x n)

private lemma separable_E : SeparableSpace E := by
  let S := Submodule.span ℝ (range fun n => axis n 1)
  have hS : IsSeparable (S : Set E) := (countable_range _).isSeparable.span
  have hd : Dense (S : Set E) := dense_submodule S fun n a => by
    have hn : axis n 1 ∈ S := Submodule.subset_span (mem_range_self n)
    have ha := S.smul_mem a hn
    simpa only [← map_smul, smul_eq_mul, mul_one] using ha
  exact isSeparable_univ_iff.1 (hd.closure_eq ▸ hS.closure)

private noncomputable def δ (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

private lemma δ_pos (n : ℕ) : 0 < δ n := by
  unfold δ
  positivity

private lemma δ_le_half (n : ℕ) : δ n ≤ 1 / 2 := by
  unfold δ
  calc
    (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := pow_one _

private lemma δ_separated {n m : ℕ} (h : n < m) : 2 * δ m ≤ δ n := by
  have hδ : δ m ≤ δ (n + 1) := by
    unfold δ
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have he : 2 * δ (n + 1) = δ n := by
    simp only [δ, pow_succ' (n := n + 1)]
    ring
  linarith

private lemma summable_δ : Summable δ := by
  change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
  simpa only [pow_succ'] using
    (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2)

private noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ (4 * n)

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private lemma weight_le_one (n : ℕ) : weight n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

@[local simp] private lemma weight_zero : weight 0 = 1 := by simp [weight]

private lemma weight_succ (n : ℕ) : weight (n + 1) = δ n ^ 4 := by
  rw [weight, δ, ← pow_mul, Nat.mul_comm]

private lemma weighted_norm_le (x : E) (n : ℕ) : ‖weight n * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, Real.norm_eq_abs (weight n), abs_of_pos (weight_pos n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n)

private noncomputable def inclusion : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => weight n * x n, (lp.memℓp x).mono' (weighted_norm_le x)⟩
      map_add' := by
        intro x y
        ext n
        change weight n * (x n + y n) = weight n * x n + weight n * y n
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        ext n
        change weight n * (c * x n) = c * (weight n * x n)
        ring }
    1 (fun x => by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) (weighted_norm_le x))

@[local simp] private lemma inclusion_apply (x : E) (n : ℕ) :
    inclusion x n = weight n * x n := rfl

private lemma inclusion_injective : Injective inclusion := by
  intro x y h
  ext n
  have hn := congrArg (fun z : E => z n) h
  simp only [inclusion_apply] at hn
  exact mul_left_cancel₀ (weight_pos n).ne' hn

private lemma inclusion_axis (n : ℕ) (a : ℝ) :
    inclusion (axis n a) = axis n (weight n * a) := by
  ext k
  by_cases h : k = n
  · subst k
    simp
  · simp [h]

private lemma inclusion_dense : DenseRange inclusion := by
  apply dense_submodule inclusion.toLinearMap.range
  intro n a
  refine ⟨axis n (a / weight n), ?_⟩
  change inclusion (axis n (a / weight n)) = axis n a
  rw [inclusion_axis]
  congr 1
  field_simp [(weight_pos n).ne']

private lemma inner_inclusion (h v : E) :
    inner ℝ (inclusion h) v = inner ℝ h (inclusion v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  simp only [inclusion_apply, Real.inner_apply]
  ring

private noncomputable def riesz : E →L[ℝ] StrongDual ℝ E :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap

private lemma riesz_apply (h v : E) : riesz h v = inner ℝ h v := rfl

private noncomputable def dualInclusion : E →L[ℝ] StrongDual ℝ E :=
  riesz.comp inclusion

private lemma dualInclusion_injective : Injective dualInclusion :=
  (InnerProductSpace.toDual ℝ E).injective.comp inclusion_injective

private lemma dualInclusion_dense : DenseRange dualInclusion :=
  (InnerProductSpace.toDual ℝ E).surjective.denseRange.comp inclusion_dense riesz.continuous

private lemma dualInclusion_apply (h v : E) :
    dualInclusion h v = inner ℝ h (inclusion v) :=
  (riesz_apply (inclusion h) v).trans (inner_inclusion h v)

private noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def scaledTime (n : ℕ) (t : ℝ) : ℝ := 2 * t / δ n - 3

private noncomputable def localBump (n : ℕ) (t : ℝ) : ℝ := bump (scaledTime n t)

private lemma localBump_contDiff (n : ℕ) : ContDiff ℝ 1 (localBump n) :=
  bump.contDiff.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)

private lemma localBump_mem_interval {n : ℕ} {t : ℝ} (ht : localBump n t ≠ 0) :
    t ∈ Ioo (δ n) (2 * δ n) := by
  have h : scaledTime n t ∈ Function.support bump := ht
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at h
  change -(1 : ℝ) < 2 * t / δ n - 3 ∧ 2 * t / δ n - 3 < 1 at h
  have hl : (2 : ℝ) < 2 * t / δ n := by linarith [h.1]
  have hr : 2 * t / δ n < 4 := by linarith [h.2]
  exact ⟨by linarith [(lt_div_iff₀ (δ_pos n)).mp hl],
    by linarith [(div_lt_iff₀ (δ_pos n)).mp hr]⟩

private lemma localBump_other_zero {t : ℝ} {n m : ℕ}
    (hn : localBump n t ≠ 0) (hmn : m ≠ n) : localBump m t = 0 := by
  by_contra hm
  have hn' := localBump_mem_interval hn
  have hm' := localBump_mem_interval hm
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (not_lt_of_ge (δ_separated hlt)) (hm'.1.trans hn'.2)
  · exact (not_lt_of_ge (δ_separated hgt)) (hn'.1.trans hm'.2)

private noncomputable def plateau (n : ℕ) : Set ℝ :=
  Icc (5 * δ n / 4) (7 * δ n / 4)

private lemma plateau_subset (n : ℕ) : plateau n ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  exact ⟨by linarith [ht.1, δ_pos n], by linarith [ht.2, δ_le_half n]⟩

private lemma localBump_eq_one {n : ℕ} {t : ℝ} (ht : t ∈ plateau n) :
    localBump n t = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
  change -(1 / 2 : ℝ) ≤ 2 * t / δ n - 3 ∧ 2 * t / δ n - 3 ≤ 1 / 2
  have hl : (5 / 2 : ℝ) ≤ 2 * t / δ n :=
    (le_div_iff₀ (δ_pos n)).2 (by linarith [ht.1])
  have hr : 2 * t / δ n ≤ 7 / 2 :=
    (div_le_iff₀ (δ_pos n)).2 (by linarith [ht.2])
  exact ⟨by linarith, by linarith⟩

private lemma localBump_norm_le (n : ℕ) (t : ℝ) : ‖localBump n t‖ ≤ 1 := by
  unfold localBump
  rw [Real.norm_eq_abs, abs_of_nonneg (bump.nonneg' _)]
  exact bump.le_one

private lemma localBump_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (localBump n) (deriv bump (scaledTime n t) * (2 / δ n)) t := by
  have hz : HasDerivAt (scaledTime n) (2 / δ n) t := by
    change HasDerivAt (fun x : ℝ => 2 * x / δ n - 3) (2 / δ n) t
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul 2).div_const (δ n)).sub_const 3
  have hb : Differentiable ℝ (bump : ℝ → ℝ) :=
    (bump.contDiff (n := 1)).differentiable (by norm_num)
  exact (hb.differentiableAt.hasDerivAt).comp t hz

private noncomputable def mode (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : E :=
  axis (n + 1) (a n * localBump n t)

private lemma mode_contDiff (a : ℕ → ℝ) (n : ℕ) : ContDiff ℝ 1 (mode a n) :=
  (axis (n + 1)).contDiff.comp (contDiff_const.mul (localBump_contDiff n))

private noncomputable def oscillation (a : ℕ → ℝ) (t : ℝ) : E :=
  ∑' n, mode a n t

private lemma oscillation_eq_mode (a : ℕ → ℝ) {t : ℝ} {n : ℕ}
    (hn : localBump n t ≠ 0) : oscillation a t = mode a n t := by
  exact tsum_eq_single n fun m hm => by simp [mode, localBump_other_zero hn hm]

private lemma oscillation_eq_zero (a : ℕ → ℝ) {t : ℝ}
    (ht : ∀ n, localBump n t = 0) : oscillation a t = 0 := by
  simp [oscillation, mode, ht]

private lemma oscillation_summable (a : ℕ → ℝ) (t : ℝ) :
    Summable (fun n => mode a n t) := by
  by_cases ht : ∃ n, localBump n t ≠ 0
  · obtain ⟨n, hn⟩ := ht
    apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    have hmn : m ≠ n := by simpa using hm
    simp [mode, localBump_other_zero hn hmn]
  · push Not at ht
    simp [mode, ht]

private lemma oscillation_stronglyMeasurable (a : ℕ → ℝ) :
    StronglyMeasurable (oscillation a) := by
  apply stronglyMeasurable_of_tendsto atTop
    (f := fun k t => ∑ n ∈ Finset.range k, mode a n t)
  · intro k
    exact (continuous_finsetSum _ fun n _ => (mode_contDiff a n).continuous).stronglyMeasurable
  · rw [tendsto_pi_nhds]
    exact fun t => (oscillation_summable a t).hasSum.tendsto_sum_nat

private lemma oscillation_apply_zero (a : ℕ → ℝ) (t : ℝ) : oscillation a t 0 = 0 := by
  by_cases ht : ∃ n, localBump n t ≠ 0
  · obtain ⟨n, hn⟩ := ht
    rw [oscillation_eq_mode a hn]
    simp [mode]
  · push Not at ht
    rw [oscillation_eq_zero a ht]
    rfl

private noncomputable def pivotAmplitude (n : ℕ) : ℝ := δ n ^ 2

private noncomputable def sourceAmplitude (n : ℕ) : ℝ := (δ n ^ 2)⁻¹

private noncomputable def pivotOscillation : ℝ → E := oscillation pivotAmplitude

private lemma pivotOscillation_contDiff : ContDiff ℝ 1 pivotOscillation := by
  have hb : Continuous (deriv (bump : ℝ → ℝ)) := bump.contDiff.continuous_deriv_one
  obtain ⟨C, hC⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous hb
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  change ContDiff ℝ 1 (fun t => ∑' n, mode pivotAmplitude n t)
  refine contDiff_tsum (v := fun _ n => (1 + 2 * C) * δ n)
    (mode_contDiff pivotAmplitude) (fun _ _ => summable_δ.mul_left _) ?_
  intro k n t hk
  have hk' : k ≤ 1 := by exact_mod_cast hk
  have hn₀ := δ_pos n
  have hn₁ := δ_le_half n
  have hsq : δ n ^ 2 ≤ δ n := by nlinarith
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, mode, norm_axis, pivotAmplitude, norm_mul,
      Real.norm_of_nonneg (sq_nonneg _)]
    calc
      δ n ^ 2 * ‖localBump n t‖ ≤ δ n ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (localBump_norm_le n t) (sq_nonneg _)
      _ ≤ (1 + 2 * C) * δ n := by nlinarith
  · have hd := (localBump_hasDerivAt n t).const_mul (pivotAmplitude n)
    have hm : HasDerivAt (mode pivotAmplitude n)
        (axis (n + 1) (pivotAmplitude n * (deriv bump (scaledTime n t) * (2 / δ n)))) t :=
      (axis (n + 1)).hasFDerivAt.comp_hasDerivAt t hd
    rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, hm.deriv, norm_axis,
      pivotAmplitude, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / δ n)]
    calc
      δ n ^ 2 * (‖deriv bump (scaledTime n t)‖ * (2 / δ n))
          ≤ δ n ^ 2 * (C * (2 / δ n)) := by
        gcongr
        exact hC _
      _ = (2 * C) * δ n := by field_simp [(δ_pos n).ne']
      _ ≤ (1 + 2 * C) * δ n := by nlinarith

private lemma pivotOscillation_norm_le (t : ℝ) : ‖pivotOscillation t‖ ≤ 1 / 4 := by
  by_cases ht : ∃ n, localBump n t ≠ 0
  · obtain ⟨n, hn⟩ := ht
    rw [pivotOscillation, oscillation_eq_mode _ hn, mode, norm_axis, pivotAmplitude,
      norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_left (localBump_norm_le n t) (sq_nonneg (δ n))
    nlinarith [δ_pos n, δ_le_half n]
  · push Not at ht
    rw [pivotOscillation, oscillation_eq_zero _ ht, norm_zero]
    norm_num

private lemma anchorArg_pos (t : ℝ) : 0 < 1 - ‖pivotOscillation t‖ ^ 2 := by
  nlinarith [norm_nonneg (pivotOscillation t), pivotOscillation_norm_le t]

private noncomputable def anchor (t : ℝ) : ℝ := Real.sqrt (1 - ‖pivotOscillation t‖ ^ 2)

private lemma anchor_contDiff : ContDiff ℝ 1 anchor :=
  (contDiff_const.sub (pivotOscillation_contDiff.norm_sq (𝕜 := ℝ))).sqrt
    (fun t => (anchorArg_pos t).ne')

private noncomputable def pivotPath (t : ℝ) : E := axis 0 (anchor t) + pivotOscillation t

private lemma pivotPath_contDiff : ContDiff ℝ 1 pivotPath :=
  ((axis 0).contDiff.comp anchor_contDiff).add pivotOscillation_contDiff

private lemma pivotPath_norm_sq (t : ℝ) : ‖pivotPath t‖ ^ 2 = 1 := by
  have ho : inner ℝ (axis 0 (anchor t)) (pivotOscillation t) = 0 := by
    rw [axis_apply, lp.inner_single_left, pivotOscillation, oscillation_apply_zero, inner_zero_right]
  rw [pivotPath, norm_add_sq_real, ho, norm_axis, Real.norm_eq_abs]
  have hs := Real.sq_sqrt (anchorArg_pos t).le
  rw [anchor, abs_of_nonneg (Real.sqrt_nonneg _), hs]
  ring

private noncomputable def path (t : ℝ) : E := axis 0 (anchor t) + oscillation sourceAmplitude t

private lemma path_stronglyMeasurable : StronglyMeasurable path :=
  ((axis 0).continuous.comp anchor_contDiff.continuous).stronglyMeasurable.add
    (oscillation_stronglyMeasurable sourceAmplitude)

private lemma inclusion_mode (n : ℕ) (t : ℝ) :
    inclusion (mode sourceAmplitude n t) = mode pivotAmplitude n t := by
  rw [mode, mode, inclusion_axis, weight_succ, sourceAmplitude, pivotAmplitude]
  congr 1
  field_simp [(δ_pos n).ne']

private lemma inclusion_path (t : ℝ) : inclusion (path t) = pivotPath t := by
  rw [path, pivotPath, map_add, inclusion_axis, weight_zero, one_mul, pivotOscillation]
  congr 1
  by_cases ht : ∃ n, localBump n t ≠ 0
  · obtain ⟨n, hn⟩ := ht
    rw [oscillation_eq_mode _ hn, oscillation_eq_mode _ hn, inclusion_mode]
  · push Not at ht
    rw [oscillation_eq_zero _ ht, oscillation_eq_zero _ ht, map_zero]

private lemma path_norm_ge {n : ℕ} {t : ℝ} (ht : t ∈ plateau n) :
    sourceAmplitude n ≤ ‖path t‖ := by
  have hb := localBump_eq_one ht
  have hc : path t (n + 1) = sourceAmplitude n := by
    rw [path, oscillation_eq_mode _ (by rw [hb]; norm_num), mode, hb, mul_one]
    simp
  have h := lp.norm_apply_le_norm (by norm_num) (path t) (n + 1)
  rwa [hc, Real.norm_eq_abs, abs_of_nonneg (by unfold sourceAmplitude; positivity)] at h

private lemma plateau_integral (n : ℕ) :
    (∫ _ in plateau n, sourceAmplitude n ∂volume) = (2 : ℝ) ^ n := by
  have hvol : (volume : Measure ℝ).real (plateau n) = δ n / 2 := by
    rw [Measure.real, plateau, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [δ_pos n])]
    ring
  have hinv : (δ n)⁻¹ = (2 : ℝ) ^ (n + 1) := by
    rw [δ, ← inv_pow]
    norm_num
  rw [setIntegral_const, hvol, smul_eq_mul, sourceAmplitude]
  calc
    δ n / 2 * (δ n ^ 2)⁻¹ = (δ n)⁻¹ / 2 := by field_simp [(δ_pos n).ne']
    _ = (2 : ℝ) ^ n := by rw [hinv, pow_succ]; ring

private lemma not_integrable_path :
    ¬ IntegrableOn path (Ioo (0 : ℝ) 1) volume := by
  intro h
  have hnorm : IntegrableOn (fun t => ‖path t‖) (Ioo (0 : ℝ) 1) volume := h.norm
  have hle (n : ℕ) : (2 : ℝ) ^ n ≤ ∫ t in Ioo (0 : ℝ) 1, ‖path t‖ ∂volume := by
    have hs : MeasurableSet (plateau n) := measurableSet_Icc
    have hfin : (volume : Measure ℝ) (plateau n) ≠ ∞ := by
      rw [plateau, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    calc
      (2 : ℝ) ^ n = ∫ _ in plateau n, sourceAmplitude n ∂volume := (plateau_integral n).symm
      _ ≤ ∫ t in plateau n, ‖path t‖ ∂volume :=
        setIntegral_mono_on (integrableOn_const hfin) (hnorm.mono_set (plateau_subset n)) hs
          (fun _ ht => path_norm_ge ht)
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, ‖path t‖ ∂volume :=
        setIntegral_mono_set hnorm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall (plateau_subset n))
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn⟩ := (tendsto_atTop.1 hpow (1 + ∫ t in Ioo (0 : ℝ) 1, ‖path t‖ ∂volume)).exists
  linarith [hle n]

private lemma embeddedPath_contDiff : ContDiff ℝ 1 (fun t => dualInclusion (inclusion (path t))) := by
  have h : (fun t => dualInclusion (inclusion (path t))) = dualInclusion ∘ pivotPath := by
    funext t
    exact congrArg dualInclusion (inclusion_path t)
  rw [h]
  exact dualInclusion.contDiff.comp pivotPath_contDiff

private lemma path_ac : AbsolutelyContinuousOnInterval (fun t => ‖inclusion (path t)‖ ^ 2) 0 1 := by
  simp only [inclusion_path, pivotPath_norm_sq]
  exact (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma embeddedPath_deriv_memLp (q : ℝ≥0∞) :
    MemLp (deriv fun t => dualInclusion (inclusion (path t))) q
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hc := embeddedPath_contDiff.continuous_deriv_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : MemLp (deriv fun t => dualInclusion (inclusion (path t))) ∞
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    apply memLp_top_of_bound hc.stronglyMeasurable.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  exact hb.mono_exponent le_top

private theorem counterexample : type_of% @main := by
  refine ⟨inclusion, dualInclusion, path, inferInstance, separable_E, inclusion_injective,
    inclusion_dense, dualInclusion_injective, dualInclusion_dense,
    fun v h => dualInclusion_apply h v, path_stronglyMeasurable, path_ac,
    embeddedPath_contDiff, ?_⟩
  intro p q hp _ _ _ _
  refine ⟨embeddedPath_deriv_memLp q, fun hu => not_integrable_path ?_⟩
  exact hu.integrable hp.le

end OMA.S_mo_462093

theorem OMA.solution : type_of% @OMA.S_mo_462093.main := OMA.S_mo_462093.counterexample
