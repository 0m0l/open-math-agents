import OMAStatements.S_mo_498060

-- Problem: Is $\|V\|(\partial B_\rho)$ always 0 for a stationary varifold $V$?
-- Upstream: formal-conjectures statements/mo-498060.lean:0 (declaration OMA.S_mo_498060.main)
-- Credit: @magician-blue
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo498060

open OMA.S_mo_498060
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

variable {d n : ℕ}

private theorem trace_projection (P : Submodule ℝ (Space d)) :
    LinearMap.trace ℝ (Space d) P.starProjection.toLinearMap = Module.finrank ℝ P := by
  rw [Submodule.starProjection, ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
  have heq : P.orthogonalProjectionOnto.toLinearMap.comp P.subtypeL.toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact P.orthogonalProjectionOnto_mem_subspace_eq_self v
  rw [heq, LinearMap.trace_id]

private theorem inner_projection (P : Submodule ℝ (Space d)) (v : Space d) :
    ⟪v, P.starProjection v⟫ = ‖P.starProjection v‖ ^ 2 := by
  rw [real_inner_comm]
  exact P.re_inner_starProjection_eq_normSq v

private theorem div_smul (T : Space d → Submodule ℝ (Space d))
    {y : Space d} {g : Space d → ℝ} {D : Space d →L[ℝ] ℝ} (hg : HasFDerivAt g D y)
    {X : Space d → Space d} {DX : Space d →L[ℝ] Space d} (hX : HasFDerivAt X DX y) :
    tangentialDiv T (fun w => g w • X w) y =
      g y * tangentialDiv T X y + D ((T y).starProjection (X y)) := by
  have hd : HasFDerivAt (fun w => g w • X w) (g y • DX + D.smulRight (X y)) y := hg.smul hX
  rw [tangentialDiv, hd.fderiv, tangentialDiv, hX.fderiv]
  have hmap : ((g y • DX + D.smulRight (X y)).toLinearMap).comp
      (T y).starProjection.toLinearMap =
      g y • (DX.toLinearMap.comp (T y).starProjection.toLinearMap) +
      (D.toLinearMap.comp (T y).starProjection.toLinearMap).smulRight (X y) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [hmap, map_add, map_smul, LinearMap.trace_smulRight]
  rfl

private theorem div_sub (T : Space d → Submodule ℝ (Space d)) (z y : Space d) :
    tangentialDiv T (fun w => w - z) y = Module.finrank ℝ (T y) := by
  have hd : HasFDerivAt (fun w : Space d => w - z) (ContinuousLinearMap.id ℝ (Space d)) y :=
    (hasFDerivAt_id y).sub_const z
  rw [tangentialDiv, hd.fderiv]
  exact trace_projection (T y)

private theorem div_const (T : Space d → Submodule ℝ (Space d)) (v y : Space d) :
    tangentialDiv T (fun _ => v) y = 0 := by
  simp [tangentialDiv]

private theorem div_smul_const (T : Space d → Submodule ℝ (Space d))
    (v y : Space d) (g : Space d → ℝ) (D : Space d →L[ℝ] ℝ) (hg : HasFDerivAt g D y) :
    tangentialDiv T (fun w => g w • v) y = D ((T y).starProjection v) := by
  rw [tangentialDiv, (hg.smul_const v).fderiv]
  have hmap : (D.smulRight v).toLinearMap.comp (T y).starProjection.toLinearMap =
      (D.toLinearMap.comp (T y).starProjection.toLinearMap).smulRight v := rfl
  rw [hmap, LinearMap.trace_smulRight]
  rfl

private def cutoff (t : ℝ) : ℝ := Real.smoothTransition (1 - t)

private theorem cutoff_smooth {order : ℕ∞} : ContDiff ℝ order cutoff := by
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := Real.smoothTransition.nonneg _

private theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := Real.smoothTransition.le_one _

private theorem cutoff_pos {t : ℝ} (ht : t < 1) : 0 < cutoff t :=
  Real.smoothTransition.pos_of_pos (sub_pos.mpr ht)

private theorem cutoff_zero {t : ℝ} (ht : 1 ≤ t) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

private theorem cutoff_antitone : Antitone cutoff := fun _ _ hab =>
  Real.smoothTransition.monotone (sub_le_sub_left hab 1)

private theorem cutoff_deriv_nonpos (t : ℝ) : deriv cutoff t ≤ 0 :=
  cutoff_antitone.deriv_nonpos

private theorem cutoff_deriv_zero {t : ℝ} (ht : 1 < t) : deriv cutoff t = 0 := by
  apply HasDerivAt.deriv
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu using cutoff_zero (le_of_lt hu)

private def primitive (t : ℝ) : ℝ := ∫ u in t..1, cutoff u

private theorem primitive_deriv (t : ℝ) : HasDerivAt primitive (-cutoff t) t := by
  exact intervalIntegral.integral_hasDerivAt_left
    ((cutoff_smooth (order := 1)).continuous.intervalIntegrable _ _)
    (cutoff_smooth (order := 1)).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (cutoff_smooth (order := 1)).continuous.continuousAt

private theorem primitive_contDiff : ContDiff ℝ 1 primitive := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (primitive_deriv t).differentiableAt, ?_⟩
  have hd : deriv primitive = fun t => -cutoff t := funext fun t => (primitive_deriv t).deriv
  rw [hd]
  exact (cutoff_smooth (order := 1)).continuous.neg

private theorem primitive_zero {t : ℝ} (ht : 1 ≤ t) : primitive t = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_symm]
  have heq : (∫ u in 1..t, cutoff u) = ∫ _ in 1..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun _ hu => cutoff_zero hu.1
  simp [heq]

private theorem primitive_nonneg (t : ℝ) : 0 ≤ primitive t := by
  by_cases ht : t ≤ 1
  · exact intervalIntegral.integral_nonneg ht fun u _ => cutoff_nonneg u
  · rw [primitive_zero (le_of_not_ge ht)]

private def q (a x : Space d) : ℝ := ‖x - a‖ ^ 2

private theorem q_contDiff {order : WithTop ℕ∞} (a : Space d) :
    ContDiff ℝ order (q a) := (contDiff_id.sub contDiff_const).norm_sq ℝ

private theorem q_fderiv (a x : Space d) :
    HasFDerivAt (q a) ((2 : ℕ) • innerSL ℝ (x - a)) x := by
  unfold q
  simpa only [q, id_eq, ContinuousLinearMap.comp_id] using
    ((hasFDerivAt_id x).sub_const a).norm_sq

private def scaleArg (a : Space d) (r : ℝ) (x : Space d) : ℝ := q a x / r ^ 2

private def kernel (a : Space d) (r : ℝ) (x : Space d) : ℝ := cutoff (scaleArg a r x)

private def testPrimitive (a : Space d) (r : ℝ) (x : Space d) : ℝ :=
  (r ^ 2 / 2) * primitive (scaleArg a r x)

private theorem scaleArg_ge_one {a x : Space d} {r : ℝ} (hr : 0 < r)
    (hx : x ∉ ball a r) : 1 ≤ scaleArg a r x := by
  rw [scaleArg, le_div_iff₀ (sq_pos_of_pos hr), one_mul]
  have h : r ≤ ‖x - a‖ := by simpa [mem_ball, dist_eq_norm] using hx
  exact pow_le_pow_left₀ hr.le h 2

private theorem kernel_support {a : Space d} {r : ℝ} (hr : 0 < r) :
    Function.support (kernel a r) ⊆ ball a r := by
  intro x hx
  by_contra h
  exact hx (cutoff_zero (scaleArg_ge_one hr h))

private theorem testPrimitive_support {a : Space d} {r : ℝ} (hr : 0 < r) :
    Function.support (testPrimitive a r) ⊆ ball a r := by
  intro x hx
  by_contra h
  exact hx (by simp only [testPrimitive, primitive_zero (scaleArg_ge_one hr h), mul_zero])

private theorem compactSupport_of_ball {B : Type*} [Zero B] {F : Space d → B}
    {a : Space d} {r : ℝ} (hF : Function.support F ⊆ ball a r) : HasCompactSupport F :=
  (isCompact_closedBall a r).of_isClosed_subset isClosed_closure
    (closure_minimal (hF.trans ball_subset_closedBall) isClosed_closedBall)

private theorem scaleArg_fderiv (a x : Space d) (r : ℝ) :
    HasFDerivAt (scaleArg a r) ((2 / r ^ 2 : ℝ) • innerSL ℝ (x - a)) x := by
  unfold scaleArg
  have h := (q_fderiv a x).const_mul (r ^ 2)⁻¹
  simpa only [div_eq_inv_mul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul] using h

private theorem kernel_contDiff (a : Space d) (r : ℝ) : ContDiff ℝ 1 (kernel a r) := by
  exact cutoff_smooth.comp ((q_contDiff a).div_const (r ^ 2))

private theorem kernel_fderiv (a x : Space d) (r : ℝ) :
    HasFDerivAt (kernel a r)
      ((deriv cutoff (scaleArg a r x) * (2 / r ^ 2)) • innerSL ℝ (x - a)) x := by
  have hc := (cutoff_smooth (order := 1)).differentiable (by decide) (scaleArg a r x)
  unfold kernel
  simpa only [smul_smul, Function.comp_def] using
    hc.hasDerivAt.comp_hasFDerivAt x (scaleArg_fderiv a x r)

private theorem testPrimitive_contDiff (a : Space d) (r : ℝ) :
    ContDiff ℝ 1 (testPrimitive a r) :=
  contDiff_const.mul (primitive_contDiff.comp ((q_contDiff a).div_const (r ^ 2)))

private theorem testPrimitive_fderiv (a x : Space d) {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (testPrimitive a r) ((-kernel a r x) • innerSL ℝ (x - a)) x := by
  have hd := ((primitive_deriv (scaleArg a r x)).comp_hasFDerivAt x
    (scaleArg_fderiv a x r)).const_mul (r ^ 2 / 2)
  have hs : r ^ 2 / 2 * (-cutoff (scaleArg a r x) * (2 / r ^ 2)) = -kernel a r x := by
    unfold kernel
    field_simp
  change HasFDerivAt (fun y => (r ^ 2 / 2) * primitive (scaleArg a r y)) _ x
  simpa only [Function.comp_def, smul_smul, hs] using hd

private def radialSlope (n : ℕ) (a : Space d) (f : Space d → ℝ) (r : ℝ) (x : Space d) : ℝ :=
  f x * (-(n : ℝ) * kernel a r x - (2 / r ^ 2) * q a x * deriv cutoff (scaleArg a r x))

private theorem radialSlope_zero {a x : Space d} {r : ℝ} (hr : 0 < r)
    (hx : r < dist x a) (f : Space d → ℝ) : radialSlope n a f r x = 0 := by
  have harg : 1 < scaleArg a r x := by
    rw [scaleArg, lt_div_iff₀ (sq_pos_of_pos hr), one_mul]
    rw [dist_eq_norm] at hx
    unfold q
    gcongr
  simp only [radialSlope, kernel, cutoff_zero harg.le, cutoff_deriv_zero harg, mul_zero, sub_zero]

private theorem radialSlope_continuousOn (a : Space d) {f : Space d → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p : ℝ × Space d => radialSlope n a f p.1 p.2 / p.1 ^ (n + 1))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))) := by
  have hq : Continuous (q a) := (q_contDiff (order := 1) a).continuous
  have hder : Continuous (deriv cutoff) :=
    (contDiff_one_iff_deriv.mp (cutoff_smooth (order := 1))).2
  have harg : ContinuousOn (fun p : ℝ × Space d => scaleArg a p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))) :=
    (hq.comp continuous_snd).continuousOn.div (continuous_fst.pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (ne_of_gt hp.1))
  have hker := ((cutoff_smooth (order := 1)).continuous.comp_continuousOn harg)
  have hderarg := hder.comp_continuousOn harg
  unfold radialSlope kernel
  apply ContinuousOn.div _ (continuous_fst.pow _).continuousOn
    (fun p hp => pow_ne_zero _ (ne_of_gt hp.1))
  apply (hf.comp continuous_snd).continuousOn.mul
  refine (continuousOn_const.mul hker).sub ?_
  exact ((continuousOn_const.div (continuous_fst.pow 2).continuousOn
    (fun p hp => pow_ne_zero _ (ne_of_gt hp.1))).mul (hq.comp continuous_snd).continuousOn).mul hderarg

private theorem weighted_hasDerivAt (a x : Space d) (f : Space d → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => f x * kernel a s x / s ^ n)
      (radialSlope n a f r x / r ^ (n + 1)) r := by
  have harg : HasDerivAt (fun s : ℝ => scaleArg a s x) (-(2 * q a x) / r ^ 3) r := by
    have h := (hasDerivAt_const r (q a x)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')
    suffices heq : (0 * r ^ 2 - q a x * ((2 : ℕ) * r ^ (2 - 1))) / (r ^ 2) ^ 2 =
        -(2 * q a x) / r ^ 3 by
      rw [← heq]
      exact h
    push_cast
    field_simp
    <;> ring
  have hc := (cutoff_smooth (order := 1)).differentiable (by decide) (scaleArg a r x)
  have hker : HasDerivAt (fun s => kernel a s x)
      (deriv cutoff (scaleArg a r x) * (-(2 * q a x) / r ^ 3)) r := hc.hasDerivAt.comp r harg
  have h := (hker.const_mul (f x)).div (hasDerivAt_pow n r) (pow_ne_zero _ hr.ne')
  suffices heq : (f x * (deriv cutoff (scaleArg a r x) * (-(2 * q a x) / r ^ 3)) * r ^ n -
      f x * kernel a r x * ((n : ℝ) * r ^ (n - 1))) / (r ^ n) ^ 2 =
        radialSlope n a f r x / r ^ (n + 1) by
    rw [← heq]
    exact h
  unfold radialSlope
  cases n with
  | zero => simp; ring
  | succ n => simp only [Nat.cast_succ, Nat.add_one_sub_one, pow_succ] ; field_simp ; ring

private def weightedMean (n : ℕ) (μ : Measure (Space d)) (a : Space d)
    (f : Space d → ℝ) (r : ℝ) : ℝ := ∫ x, f x * kernel a r x / r ^ n ∂μ

private theorem weightedMean_deriv (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (a : Space d) {f : Space d → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => radialSlope n a f r x / r ^ (n + 1)) μ ∧
    HasDerivAt (weightedMean n μ a f) (∫ x, radialSlope n a f r x / r ^ (n + 1) ∂μ) r := by
  let s := Ioo (r / 2) (2 * r)
  let K := closedBall a (2 * r)
  let D := fun p : ℝ × Space d => radialSlope n a f p.1 p.2 / p.1 ^ (n + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcont : ContinuousOn D (Icc (r / 2) (2 * r) ×ˢ K) :=
    (radialSlope_continuousOn (n := n) a hf).mono
      (fun p hp => ⟨lt_of_lt_of_le (by linarith : 0 < r / 2) hp.1.1, mem_univ _⟩)
  obtain ⟨bound, hbound⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hcont
  have hs : s ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hD : Continuous (D ∘ fun x => (r, x)) :=
    (radialSlope_continuousOn (n := n) a hf).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, mem_univ _⟩)
  have hFcont (t : ℝ) : Continuous (fun x => f x * kernel a t x / t ^ n) :=
    (hf.mul (kernel_contDiff a t).continuous).div_const _
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K.indicator fun _ => max bound 0)
    (F := fun t x => f x * kernel a t x / t ^ n)
    (F' := fun t x => D (t, x)) hs (Eventually.of_forall fun t => (hFcont t).aestronglyMeasurable)
    ((hFcont r).integrable_of_hasCompactSupport ?_) hD.aestronglyMeasurable ?_ ?_ ?_
  · apply compactSupport_of_ball (a := a) (r := r)
    intro x hx
    by_contra hb
    apply hx
    simp only [kernel, cutoff_zero (scaleArg_ge_one hr hb), mul_zero, zero_div]
  · exact Eventually.of_forall fun x t ht => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact (hbound (t, x) ⟨Ioo_subset_Icc_self ht, hx⟩).trans (le_max_left ..)
      · rw [indicator_of_notMem hx]
        have hx' : 2 * r < dist x a := lt_of_not_ge hx
        have ht' : 0 < t := lt_trans (by linarith : 0 < r / 2) ht.1
        change ‖radialSlope n a f t x / t ^ (n + 1)‖ ≤ 0
        rw [radialSlope_zero ht' (ht.2.trans hx'), zero_div, norm_zero]
  · rw [integrable_indicator_iff hK.measurableSet]
    letI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
    exact integrable_const _
  · exact Eventually.of_forall fun x t ht =>
      weighted_hasDerivAt (n := n) a x f (lt_trans (by linarith : 0 < r / 2) ht.1)

private theorem radialSlope_div_le (T : Space d → Submodule ℝ (Space d))
    {f : Space d → ℝ} {G : Space d → Space d} (hG : ContDiff ℝ 1 G)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (a x : Space d) {r : ℝ} (hr : 0 < r) (h_rank : Module.finrank ℝ (T x) = n)
    (hpos : x ∈ closedBall a r → 0 ≤ f x ∧ 0 ≤ tangentialDiv T G x) :
    0 ≤ radialSlope n a f r x +
      (tangentialDiv T (fun y => (f y * kernel a r y) • (y - a)) x +
        tangentialDiv T (fun y => testPrimitive a r y • G y) x) := by
  have hsub : HasFDerivAt (fun y : Space d => y - a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have hg1 : HasFDerivAt (fun y => f y * kernel a r y)
      (f x • ((deriv cutoff (scaleArg a r x) * (2 / r ^ 2)) • innerSL ℝ (x - a)) +
        kernel a r x • innerSL ℝ (G x)) x := (hf x).mul (kernel_fderiv a x r)
  rw [div_smul T hg1 hsub,
    div_smul T (testPrimitive_fderiv a x hr) ((hG.differentiable (by decide) x).hasFDerivAt),
    div_sub, h_rank]
  have hsymm : ⟪x - a, (T x).starProjection (G x)⟫ =
      ⟪G x, (T x).starProjection (x - a)⟫ := by
    rw [← (T x).inner_starProjection_left_eq_right, real_inner_comm]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, hsymm, inner_projection (T x) (x - a)]
  have heq : radialSlope n a f r x +
      (f x * kernel a r x * (n : ℝ) +
        (f x * ((deriv cutoff (scaleArg a r x) * (2 / r ^ 2)) * ‖(T x).starProjection (x - a)‖ ^ 2) +
          kernel a r x * ⟪G x, (T x).starProjection (x - a)⟫) +
        (testPrimitive a r x * tangentialDiv T G x +
          -kernel a r x * ⟪G x, (T x).starProjection (x - a)⟫)) =
      testPrimitive a r x * tangentialDiv T G x +
        f x * (2 / r ^ 2) * (deriv cutoff (scaleArg a r x) *
          (‖(T x).starProjection (x - a)‖ ^ 2 - q a x)) := by
    unfold radialSlope
    ring
  rw [heq]
  by_cases hx : x ∈ closedBall a r
  · have hsq : ‖(T x).starProjection (x - a)‖ ^ 2 ≤ q a x :=
      pow_le_pow_left₀ (norm_nonneg _) ((T x).norm_starProjection_apply_le _) 2
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (primitive_nonneg _)) (hpos hx).2)
      (mul_nonneg (mul_nonneg (hpos hx).1 (by positivity))
        (mul_nonneg_of_nonpos_of_nonpos (cutoff_deriv_nonpos _) (sub_nonpos.mpr hsq)))
  · have hx' : 1 < scaleArg a r x := by
      rw [scaleArg, lt_div_iff₀ (sq_pos_of_pos hr), one_mul]
      have hh : r < ‖x - a‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
      unfold q
      gcongr
    simp only [testPrimitive, primitive_zero hx'.le, cutoff_deriv_zero hx', mul_zero, zero_mul,
      add_zero, le_rfl]

private theorem weightedMean_mono (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T)
    (h_rank : ∀ᵐ x ∂μ, Module.finrank ℝ (T x) = n) {f : Space d → ℝ} (hf : ContDiff ℝ 1 f)
    {G : Space d → Space d} (hG : ContDiff ℝ 1 G)
    (hgrad : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x) (a : Space d) {R : ℝ}
    (hpos : ∀ᵐ x ∂μ, x ∈ closedBall a R → 0 ≤ f x ∧ 0 ≤ tangentialDiv T G x) :
    MonotoneOn (weightedMean n μ a f) (Ioc 0 R) := by
  have hdiff (r : ℝ) (hr : r ∈ Ioc 0 R) := weightedMean_deriv (n := n) μ a hf.continuous hr.1
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 R)
    (fun r hr => (hdiff r hr).2.continuousAt.continuousWithinAt)
    (fun r hr => (hdiff r (interior_subset hr)).2.differentiableAt.differentiableWithinAt)
  intro r hr
  have hr' : r ∈ Ioc 0 R := interior_subset hr
  let A : Space d → Space d := fun y => (f y * kernel a r y) • (y - a)
  let B : Space d → Space d := fun y => testPrimitive a r y • G y
  have hA := hstat A ((hf.mul (kernel_contDiff a r)).smul (contDiff_id.sub contDiff_const))
    (((compactSupport_of_ball (kernel_support (a := a) hr'.1)).mul_left (f := f)).smul_right)
  have hB := hstat B ((testPrimitive_contDiff a r).smul hG)
    ((compactSupport_of_ball (testPrimitive_support (a := a) hr'.1)).smul_right)
  have hAE : ∀ᵐ x ∂μ,
      0 ≤ radialSlope n a f r x / r ^ (n + 1) +
        (tangentialDiv T A x + tangentialDiv T B x) / r ^ (n + 1) := by
    filter_upwards [h_rank, hpos] with x hx_rank hx_pos
    rw [← add_div]
    exact div_nonneg (radialSlope_div_le T hG hgrad a x hr'.1 hx_rank
      (fun hx => hx_pos (closedBall_subset_closedBall hr'.2 hx))) (pow_nonneg hr'.1.le _)
  have hh := integral_nonneg_of_ae hAE
  have hab : Integrable (fun x => (tangentialDiv T A x + tangentialDiv T B x) / r ^ (n + 1)) μ :=
    (hA.1.add hB.1).div_const _
  rw [integral_add (hdiff r hr').1 hab,
    integral_div (r ^ (n + 1)) (fun x => tangentialDiv T A x + tangentialDiv T B x),
    integral_add hA.1 hB.1, hA.2, hB.2, add_zero, zero_div, add_zero] at hh
  rwa [(hdiff r hr').2.deriv]

private theorem affine_mono (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T)
    (h_rank : ∀ᵐ x ∂μ, Module.finrank ℝ (T x) = n) (a v : Space d) (b : ℝ) {R : ℝ}
    (hpos : ∀ᵐ x ∂μ, x ∈ closedBall a R → 0 ≤ innerSL ℝ v x + b) :
    MonotoneOn (weightedMean n μ a (fun x => innerSL ℝ v x + b)) (Ioc 0 R) :=
  weightedMean_mono μ hstat h_rank ((innerSL ℝ v).contDiff.add contDiff_const)
    (G := fun _ => v) contDiff_const (fun x => (innerSL ℝ v).hasFDerivAt.add_const b) a
    (hpos.mono fun x hx hxR => ⟨hx hxR, (div_const T v x).ge⟩)

private theorem affine_sq_mono (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T)
    (h_rank : ∀ᵐ x ∂μ, Module.finrank ℝ (T x) = n) (a v : Space d) (b R : ℝ) :
    MonotoneOn (weightedMean n μ a (fun x => (innerSL ℝ v x + b) ^ 2)) (Ioc 0 R) := by
  let l := fun x => innerSL ℝ v x + b
  have hl : ContDiff ℝ 1 l := (innerSL ℝ v).contDiff.add contDiff_const
  have hld (x : Space d) : HasFDerivAt l (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt.add_const b
  refine weightedMean_mono μ hstat h_rank (hl.pow 2)
    (G := fun x => (2 * l x) • v) ((contDiff_const.mul hl).smul contDiff_const) ?_ a ?_
  · intro x
    have hd := (hld x).pow 2
    have heq : innerSL ℝ ((2 * l x) • v) = (2 * l x) • innerSL ℝ v := by
      ext w
      simp [real_inner_smul_left]
    rw [heq]
    simpa using hd
  · exact Eventually.of_forall fun x _ => by
      refine ⟨sq_nonneg _, ?_⟩
      have h := div_smul T ((hld x).const_mul 2) (hasFDerivAt_const v x)
      rw [h, div_const, mul_zero, zero_add]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_projection]
      positivity

private theorem kernel_integrable (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (a : Space d) {f : Space d → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => f x * kernel a r x) μ :=
  (hf.mul (kernel_contDiff a r).continuous).integrable_of_hasCompactSupport
    ((compactSupport_of_ball (kernel_support (a := a) hr)).mul_left (f := f))

private theorem kernel_scale (a x : Space d) {r : ℝ} (hr : 0 < r) :
    kernel a r x = kernel (0 : Space d) 1 (r⁻¹ • (x - a)) := by
  simp only [kernel, scaleArg, q, sub_zero, one_pow, inv_one, one_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow, div_eq_inv_mul]

private theorem kernel_moment (a x : Space d) {r : ℝ} (hr : 0 < r) :
    (q a x / r ^ 2) * kernel a r x =
      q (0 : Space d) (r⁻¹ • (x - a)) * kernel (0 : Space d) 1 (r⁻¹ • (x - a)) := by
  rw [kernel_scale a x hr]
  simp only [q, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow, div_eq_inv_mul]

private def massConstant (n : ℕ) : ℝ := ∫ x : Space n, kernel 0 1 x

private def momentConstant (n : ℕ) : ℝ := ∫ x : Space n, q 0 x * kernel 0 1 x

private theorem massConstant_pos (n : ℕ) : 0 < massConstant n := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space n))
    (kernel_contDiff 0 1).continuous ?_ (fun _ => cutoff_nonneg _) ?_
  · simpa only [one_mul] using kernel_integrable (volume : Measure (Space n)) 0
      (f := fun _ => 1) continuous_const zero_lt_one
  · exact (cutoff_pos (by simp [scaleArg, q] : scaleArg (0 : Space n) 1 0 < 1)).ne'

private theorem momentConstant_pos (hn : 0 < n) : 0 < momentConstant n := by
  haveI : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa only [finrank_euclideanSpace_fin] using hn)
  obtain ⟨v, hv, hvnorm⟩ : ∃ v : Space n, v ≠ 0 ∧ ‖v‖ < 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Space n)
    refine ⟨(2 * ‖v‖)⁻¹ • v, smul_ne_zero (by positivity) hv, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [inv_mul_eq_div]
    exact (div_lt_one (by positivity)).2 (by linarith [norm_pos_iff.mpr hv])
  have hp : 0 < scaleArg (0 : Space n) 1 v := by simp [scaleArg, q, hv]
  have hlt : scaleArg (0 : Space n) 1 v < 1 := by
    simp only [scaleArg, q, sub_zero, one_pow, div_one]
    nlinarith [norm_nonneg v]
  exact integral_pos_of_integrable_nonneg_nonzero (x := v)
    ((q_contDiff (order := 1) 0).continuous.mul (kernel_contDiff 0 1).continuous)
    (kernel_integrable volume 0 (q_contDiff (order := 1) 0).continuous zero_lt_one)
    (fun _ => mul_nonneg (sq_nonneg _) (cutoff_nonneg _))
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hv))) (cutoff_pos hlt)).ne'

private theorem plane_integral (P : Submodule ℝ (Space d)) (hP : Module.finrank ℝ P = n)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ x in (P : Set (Space d)), ψ ‖x‖ ∂(Measure.euclideanHausdorffMeasure n)) =
      ∫ x : Space n, ψ ‖x‖ := by
  let eqv : P ≃ₗᵢ[ℝ] Space n :=
    ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)).repr
  let i : Space n →ₗᵢ[ℝ] Space d := P.subtypeₗᵢ.comp eqv.symm.toLinearIsometry
  have hrange : range i = (P : Set (Space d)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (eqv.symm y).property
    · intro hx
      exact ⟨eqv ⟨x, hx⟩, by simp [i]⟩
  have hm := i.isometry.map_euclideanHausdorffMeasure (d := n)
  rw [hrange, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hm
  have hψ' : Continuous (fun x : Space d => ψ ‖x‖) := hψ.comp continuous_norm
  rw [← hm, integral_map i.continuous.aemeasurable hψ'.aestronglyMeasurable]
  simp only [i.norm_map]

private theorem weightedMass_tendsto (μ : Measure (Space d)) (a : Space d) (m : ℕ)
    (P : Submodule ℝ (Space d)) (ht : HasTangentPlane n μ a m P) :
    Tendsto (weightedMean n μ a (fun _ => 1)) (𝓝[>] 0) (𝓝 ((m : ℝ) * massConstant n)) := by
  have hl := ht.2 (kernel 0 1) (kernel_contDiff 0 1).continuous
    (compactSupport_of_ball (kernel_support zero_lt_one))
  have heq := plane_integral P ht.1 (ψ := fun s => cutoff (s ^ 2))
    ((cutoff_smooth (order := 1)).continuous.comp (continuous_id.pow 2))
  simp only [massConstant, kernel, scaleArg, q, sub_zero, one_pow, div_one] at heq ⊢ hl
  rw [heq] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  unfold weightedMean
  simp only [one_mul, integral_div]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simpa only [kernel, scaleArg, q, sub_zero, one_pow, div_one] using (kernel_scale a x hr').symm

private theorem weightedMoment_tendsto (μ : Measure (Space d)) (a : Space d) (m : ℕ)
    (P : Submodule ℝ (Space d)) (ht : HasTangentPlane n μ a m P) :
    Tendsto (fun r => weightedMean n μ a (q a) r / r ^ 2) (𝓝[>] 0)
      (𝓝 ((m : ℝ) * momentConstant n)) := by
  have hl := ht.2 (fun x => q 0 x * kernel 0 1 x)
    ((q_contDiff (order := 1) 0).continuous.mul (kernel_contDiff 0 1).continuous)
    ((compactSupport_of_ball (kernel_support zero_lt_one)).mul_left (f := q 0))
  have heq := plane_integral P ht.1 (ψ := fun s => s ^ 2 * cutoff (s ^ 2))
    ((continuous_id.pow 2).mul ((cutoff_smooth (order := 1)).continuous.comp (continuous_id.pow 2)))
  simp only [momentConstant, kernel, scaleArg, q, sub_zero, one_pow, div_one] at heq ⊢ hl
  rw [heq] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  unfold weightedMean
  rw [← integral_div]
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hs := congrArg (fun t : ℝ => t / r ^ n) (kernel_moment a x hr').symm
    rw [show (q a x / r ^ 2 * kernel a r x) / r ^ n =
        (q a x * kernel a r x / r ^ n) / r ^ 2 by ring] at hs
    simpa only [kernel, scaleArg, q, sub_zero, one_pow, div_one] using hs

private theorem nhds_pos_small {R : ℝ} (hR : 0 < R) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 R := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR)] with r hpos hlt
  exact ⟨hpos, hlt.le⟩

private theorem meanValue (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (a : Space d) {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (weightedMean n μ a (fun _ => 1)) (𝓝[>] 0) (𝓝 L))
    {f : Space d → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R)
    (hmono : MonotoneOn (weightedMean n μ a f) (Ioc 0 R)) :
    f a * L ≤ weightedMean n μ a f R := by
  by_contra! hlt
  obtain ⟨B, hB₁, hB₂⟩ := exists_between ((div_lt_iff₀ hL).2 hlt)
  have hae : ∀ᶠ r in 𝓝[>] (0 : ℝ), B * weightedMean n μ a (fun _ => 1) r ≤ weightedMean n μ a f R := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt.eventually (lt_mem_nhds hB₂))
    filter_upwards [nhds_pos_small (lt_min hδ hR)] with r hr
    have hr' : 0 < r := hr.1
    have hbound : B * weightedMean n μ a (fun _ => 1) r ≤ weightedMean n μ a f r := by
      unfold weightedMean
      simp only [one_mul, integral_div]
      rw [← mul_div_assoc, ← integral_const_mul]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hr'.le n)
      have hBi := kernel_integrable μ a (f := fun _ => B) continuous_const hr'
      apply integral_mono hBi (kernel_integrable μ a hf hr')
      intro x
      by_cases hx : x ∈ ball a r
      · exact mul_le_mul_of_nonneg_right (hclose (ball_subset_ball (hr.2.trans (min_le_left ..)) hx)).le
          (cutoff_nonneg _)
      · simp only [kernel, cutoff_zero (scaleArg_ge_one hr' hx), mul_zero, le_rfl]
    exact hbound.trans (hmono ⟨hr.1, hr.2.trans (min_le_right ..)⟩ ⟨hR, le_rfl⟩
      (hr.2.trans (min_le_right ..)))
  exact (not_lt_of_ge (le_of_tendsto (tendsto_const_nhds.mul hlim) hae)) ((div_lt_iff₀ hL).1 hB₁)

private theorem measureBall_bound (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (a : Space d) {L : ℝ}
    (hlim : Tendsto (weightedMean n μ a (fun _ => 1)) (𝓝[>] 0) (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), μ.real (closedBall a r) / r ^ n ≤ C := by
  have hcut : 0 < cutoff (1 / 4) := cutoff_pos (by norm_num)
  refine ⟨2 ^ n * (|L| + 1) / cutoff (1 / 4), by positivity, ?_⟩
  have hscale : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : ℝ => 2 * r) := continuous_const.mul continuous_id
      have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [mul_zero] using h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos zero_lt_two (show 0 < r from hr)
  filter_upwards [self_mem_nhdsWithin,
    (hlim.comp hscale).eventually (gt_mem_nhds (show L < |L| + 1 by linarith [le_abs_self L]))]
    with r hr hsmall
  have hr' : 0 < r := hr
  have hle : cutoff (1 / 4) * μ.real (closedBall a r) ≤ ∫ x, kernel a (2 * r) x ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ isClosed_closedBall.measurableSet]
    have hi : Integrable ((closedBall a r).indicator fun _ => cutoff (1 / 4)) μ := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      let : IsFiniteMeasure (μ.restrict (closedBall a r)) :=
        ⟨by simpa using (isCompact_closedBall a r).measure_lt_top (μ := μ)⟩
      exact integrable_const _
    have hk := kernel_integrable μ a (f := fun _ => 1) continuous_const (show 0 < 2 * r by positivity)
    simp only [one_mul] at hk
    refine integral_mono hi hk fun x => ?_
    by_cases hx : x ∈ closedBall a r
    · rw [indicator_of_mem hx]
      apply cutoff_antitone
      rw [scaleArg, div_le_iff₀ (by positivity)]
      have h := pow_le_pow_left₀ (norm_nonneg (x - a)) (by simpa [mem_closedBall, dist_eq_norm] using hx) 2
      unfold q
      nlinarith
    · rw [indicator_of_notMem hx]
      exact cutoff_nonneg _
  have hmean : (∫ x, kernel a (2 * r) x ∂μ) / (2 * r) ^ n < |L| + 1 := by
    simpa only [Function.comp_apply, weightedMean, one_mul, integral_div] using hsmall
  have h := hle.trans ((div_lt_iff₀ (pow_pos (mul_pos zero_lt_two hr') n)).mp hmean).le
  rw [mul_pow] at h
  apply (div_le_iff₀ (pow_pos hr' n)).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hcut).2
  convert h using 1 <;> ring

private theorem outsideMass_tendsto (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (a : Space d) (S : Set (Space d)) {C : ℝ}
    (hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ.real (closedBall a r) / r ^ n ≤ C)
    (hden : Tendsto (fun r => μ (Sᶜ ∩ closedBall a r) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => μ.real (Sᶜ ∩ closedBall a r) / r ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hdr : Tendsto (fun r => μ.real (Sᶜ ∩ closedBall a r) / μ.real (closedBall a r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_div, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hden
  have hlim := hdr.mul (tendsto_const_nhds (x := C))
  rw [zero_mul] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (show 0 ≤ r from le_of_lt hr) _)
  · filter_upwards [hball, self_mem_nhdsWithin] with r hrC hr
    change 0 < r at hr
    have hfin := (isCompact_closedBall a r).measure_lt_top (μ := μ)
    by_cases hz : μ (closedBall a r) = 0
    · have hzero := measure_mono_null (inter_subset_right (s := Sᶜ)) hz
      simp [measureReal_def, hz, hzero]
    · have hp := ENNReal.toReal_pos hz hfin.ne
      calc
        _ = (μ.real (Sᶜ ∩ closedBall a r) / μ.real (closedBall a r)) *
            (μ.real (closedBall a r) / r ^ n) := by
              rw [div_mul_div_comm, mul_comm (μ.real (closedBall a r)) (r ^ n)]
              exact (mul_div_mul_right _ _ hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hrC (div_nonneg ENNReal.toReal_nonneg hp.le)

private theorem kernel_indicator_bound (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {S : Set (Space d)} (hS : MeasurableSet S) {a y : Space d} {r s : ℝ} (hs : 0 < s)
    (hsubset : ball y s ⊆ closedBall a r) {f : Space d → ℝ} (hf : Continuous f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ᵐ x ∂μ, x ∈ closedBall a r → (x ∈ S → f x ≤ A) ∧ (x ∉ S → f x ≤ B)) :
    weightedMean n μ y f s ≤
      (A * μ.real (closedBall a r) + B * μ.real (Sᶜ ∩ closedBall a r)) / s ^ n := by
  classical
  let D := closedBall a r
  let E := Sᶜ ∩ D
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := hS.compl.inter hD
  have hi {U : Set (Space d)} (hU : MeasurableSet U) (hUD : U ⊆ D) (b : ℝ) :
      Integrable (U.indicator (fun _ => b)) μ := by
    rw [integrable_indicator_iff hU]
    let : IsFiniteMeasure (μ.restrict U) := ⟨by
      simpa [Measure.restrict_apply, hU] using
        (measure_mono hUD).trans_lt ((isCompact_closedBall a r).measure_lt_top (μ := μ))⟩
    exact integrable_const _
  have hd := hi hD Subset.rfl A
  have he := hi hE inter_subset_right B
  unfold weightedMean
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
  calc
    _ ≤ ∫ x, D.indicator (fun _ => A) x + E.indicator (fun _ => B) x ∂μ := by
      apply integral_mono_ae (kernel_integrable μ y hf hs) (hd.add he)
      filter_upwards [hbound] with x hx
      change _ ≤ D.indicator (fun _ => A) x + E.indicator (fun _ => B) x
      have hnon : 0 ≤ D.indicator (fun _ => A) x + E.indicator (fun _ => B) x :=
        add_nonneg (indicator_nonneg (fun _ _ => hA) _) (indicator_nonneg (fun _ _ => hB) _)
      by_cases hxy : x ∈ ball y s
      · have hxD : x ∈ D := hsubset hxy
        rw [indicator_of_mem hxD]
        by_cases hxS : x ∈ S
        · have hxE : x ∉ E := fun he => he.1 hxS
          rw [indicator_of_notMem hxE, add_zero]
          exact (mul_le_mul_of_nonneg_right ((hx hxD).1 hxS) (cutoff_nonneg _)).trans
            (mul_le_of_le_one_right hA (cutoff_le_one _))
        · have hxE : x ∈ E := ⟨hxS, hxD⟩
          rw [indicator_of_mem hxE]
          exact ((mul_le_mul_of_nonneg_right ((hx hxD).2 hxS) (cutoff_nonneg _)).trans
            (mul_le_of_le_one_right hB (cutoff_le_one _))).trans (le_add_of_nonneg_left hA)
      · simpa only [kernel, cutoff_zero (scaleArg_ge_one hs hxy), mul_zero] using hnon
    _ = _ := by
      rw [integral_add hd he, integral_indicator_const _ hD, integral_indicator_const _ hE]
      simp only [smul_eq_mul, D, E, mul_comm]

private theorem weightedMean_const_sub (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (a : Space d) {f g : Space d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    weightedMean n μ a (fun x => c * f x - g x) r =
      c * weightedMean n μ a f r - weightedMean n μ a g r := by
  simp only [weightedMean, integral_div, sub_mul, mul_assoc]
  rw [integral_sub ((kernel_integrable μ a hf hr).const_mul c) (kernel_integrable μ a hg hr),
    integral_const_mul]
  ring

private def height (a x : Space d) : ℝ := innerSL ℝ (-a) x + ‖a‖ ^ 2

private theorem height_continuous (a : Space d) : Continuous (height a) :=
  (innerSL ℝ (-a)).continuous.add continuous_const

private theorem height_center (a : Space d) : height a a = 0 := by
  simp [height]

private theorem height_on_sphere {a x : Space d} {ρ : ℝ}
    (ha : a ∈ sphere 0 ρ) (hx : x ∈ sphere 0 ρ) : height a x = q a x / 2 := by
  have han : ‖a‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using ha
  have hxn : ‖x‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hx
  simp only [height, q, norm_sub_sq_real, innerSL_apply_apply, inner_neg_left, han, hxn,
    real_inner_comm a x]
  ring

private theorem abs_height_le {a x : Space d} {r : ℝ} (hx : x ∈ closedBall a r) :
    |height a x| ≤ ‖a‖ * r := by
  have heq : height a x = innerSL ℝ (-a) (x - a) := by
    rw [map_sub]
    simp [height, sub_eq_add_neg]
  rw [heq, innerSL_apply_apply]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hx) (norm_nonneg _))

private theorem q_le_radius_sq {a x : Space d} {r : ℝ} (hx : x ∈ closedBall a r) :
    q a x ≤ r ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hx) 2

private theorem halve_height_bound (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T)
    {θ : Space d → ℕ} (htan : ∀ᵐ y ∂μ, 0 < θ y ∧ HasTangentPlane n μ y (θ y) (T y))
    {a : Space d} {ρ : ℝ} (ha : a ∈ sphere 0 ρ) {r K C δ : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hball : μ.real (closedBall a r) / r ^ n ≤ C)
    (hoff : μ.real ((sphere 0 ρ)ᶜ ∩ closedBall a r) / r ^ n ≤ δ)
    (hsmall : 2 ^ n * (C / 4 + δ * K ^ 2) ≤ massConstant n * (K ^ 2 / 16))
    (hheight : ∀ᵐ x ∂μ, x ∈ closedBall a r → |height a x| ≤ K * r ^ 2) :
    ∀ᵐ y ∂μ, y ∈ closedBall a (r / 2) → |height a y| ≤ K * (r / 2) ^ 2 := by
  have h_rank := htan.mono fun _ hx => hx.2.1
  have hs : 0 < r / 2 := by positivity
  have hM := massConstant_pos n
  filter_upwards [htan] with y hy hyball
  have hyL : 0 < (θ y : ℝ) * massConstant n := mul_pos (by exact_mod_cast hy.1) hM
  have hm := meanValue μ y hyL (weightedMass_tendsto μ y _ _ hy.2)
    ((height_continuous a).pow 2) hs (affine_sq_mono μ hstat h_rank y (-a) (‖a‖ ^ 2) (r / 2))
  have hθ : 1 ≤ (θ y : ℝ) := by exact_mod_cast hy.1
  have hlow : height a y ^ 2 * massConstant n ≤ weightedMean n μ y (fun x => height a x ^ 2) (r / 2) := by
    apply le_trans _ hm
    have hmul := mul_le_mul_of_nonneg_right hθ hM.le
    rw [one_mul] at hmul
    exact mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
  have hsubset : ball y (r / 2) ⊆ closedBall a r := by
    intro x hx
    rw [mem_ball] at hx
    rw [mem_closedBall] at hyball ⊢
    linarith [dist_triangle x y a]
  have hS : MeasurableSet (sphere (0 : Space d) ρ) := isClosed_sphere.measurableSet
  have hbound : ∀ᵐ x ∂μ, x ∈ closedBall a r →
      (x ∈ sphere 0 ρ → height a x ^ 2 ≤ r ^ 4 / 4) ∧
      (x ∉ sphere 0 ρ → height a x ^ 2 ≤ K ^ 2 * r ^ 4) := by
    filter_upwards [hheight] with x hx hxball
    refine ⟨fun hxS => ?_, fun _ => ?_⟩
    · rw [height_on_sphere ha hxS]
      calc
        (q a x / 2) ^ 2 ≤ (r ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ (by unfold q; positivity) (by linarith [q_le_radius_sq hxball]) 2
        _ = _ := by ring
    · calc
        height a x ^ 2 = |height a x| ^ 2 := (sq_abs _).symm
        _ ≤ (K * r ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hx hxball) 2
        _ = _ := by ring
  have hupper := kernel_indicator_bound (n := n) μ hS hs hsubset
    (f := fun x => height a x ^ 2) ((height_continuous a).pow 2)
    (by positivity) (by positivity) hbound
  have hnum : r ^ 4 / 4 * μ.real (closedBall a r) + K ^ 2 * r ^ 4 * μ.real ((sphere 0 ρ)ᶜ ∩ closedBall a r)
        ≤ r ^ n * ((C / 4 + δ * K ^ 2) * r ^ 4) := by
    have hp : 0 < r ^ n := pow_pos hr _
    calc
      _ ≤ r ^ 4 / 4 * (C * r ^ n) + K ^ 2 * r ^ 4 * (δ * r ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).1 hball) (by positivity))
          (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).1 hoff) (by positivity))
      _ = _ := by ring
  have hratio : (r ^ n * ((C / 4 + δ * K ^ 2) * r ^ 4)) / (r / 2) ^ n =
      (2 ^ n * (C / 4 + δ * K ^ 2)) * r ^ 4 := by
    rw [div_pow]
    have hp : r ^ n ≠ 0 := pow_ne_zero _ hr.ne'
    have ht : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hsq := hlow.trans (hupper.trans (div_le_div_of_nonneg_right hnum (pow_nonneg hs.le _)))
  rw [hratio] at hsq
  have hh := hsq.trans (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ r ^ 4))
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (le_of_mul_le_mul_right _ hM)
  convert hh using 1 <;> ring

private theorem dyadic_height_bound (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T)
    {θ : Space d → ℕ} (htan : ∀ᵐ y ∂μ, 0 < θ y ∧ HasTangentPlane n μ y (θ y) (T y))
    {a : Space d} {ρ : ℝ} (ha : a ∈ sphere 0 ρ) {C : ℝ} (hC : 0 < C)
    (hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ.real (closedBall a r) / r ^ n ≤ C)
    (hoff : Tendsto (fun r => μ.real ((sphere 0 ρ)ᶜ ∩ closedBall a r) / r ^ n) (𝓝[>] 0) (𝓝 0)) :
    ∃ (K : ℝ) (rs : ℕ → ℝ), 0 < K ∧ (∀ j, 0 < rs j) ∧ Tendsto rs atTop (𝓝[>] 0) ∧
      ∀ j, ∀ᵐ x ∂μ, x ∈ closedBall a (rs j) → |height a x| ≤ K * (rs j) ^ 2 := by
  let δ : ℝ := massConstant n / (32 * 2 ^ n)
  have hM := massConstant_pos n
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear := hball.and (hoff.eventually (gt_mem_nhds hδ))
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let r₀ := ε / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  let K : ℝ := 1 + ‖a‖ / r₀ + 8 * 2 ^ n * C / massConstant n
  have hK₀ : 1 ≤ K := by
    dsimp [K]
    linarith only [show 0 ≤ ‖a‖ / r₀ by positivity,
      show 0 ≤ 8 * 2 ^ n * C / massConstant n by positivity]
  have hK : 0 < K := zero_lt_one.trans_le hK₀
  have hKC : 8 * 2 ^ n * C / massConstant n ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_left (by positivity)
  have hsmall : 2 ^ n * (C / 4 + δ * K ^ 2) ≤ massConstant n * (K ^ 2 / 16) := by
    have hh := (div_le_iff₀ hM).1 hKC
    have hKK : K ≤ K ^ 2 := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hK₀)]
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hKK hM.le)
    have hδeq : (2 : ℝ) ^ n * δ = massConstant n / 32 := by
      have ht : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [δ]
      field_simp
    rw [mul_add, ← mul_assoc, hδeq]
    linarith only [hh']
  let rs : ℕ → ℝ := fun j => r₀ * (1 / 2 : ℝ) ^ j
  have hpos (j : ℕ) : 0 < rs j := by dsimp [rs]; positivity
  have hle (j : ℕ) : rs j ≤ r₀ := by
    dsimp [rs]
    exact mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨K, rs, hK, hpos, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hpos⟩, ?_⟩
  · simpa only [rs, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r₀
  · intro j
    induction j with
    | zero =>
      apply Eventually.of_forall
      intro x hx
      simp only [rs, pow_zero, mul_one] at hx ⊢
      have hh : ‖a‖ / r₀ ≤ K := by
        dsimp [K]
        linarith [show 0 ≤ 8 * 2 ^ n * C / massConstant n by positivity]
      have hh' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr₀).1 hh) hr₀.le
      exact (abs_height_le hx).trans (by convert hh' using 1 <;> ring)
    | succ j ih =>
      have hmem : rs j ∈ U ∩ Ioi (0 : ℝ) := by
        refine ⟨hεU ?_, hpos j⟩
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hpos j)]
        exact (hle j).trans_lt (by dsimp [r₀]; linarith)
      obtain ⟨hb, ho⟩ := hsub hmem
      have hnext : rs (j + 1) = rs j / 2 := by simp only [rs, pow_succ]; ring
      rw [hnext]
      exact halve_height_bound μ hstat htan ha (hpos j) hK.le hδ.le hb ho.le hsmall ih

private theorem height_mean_upper (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T)
    (h_rank : ∀ᵐ x ∂μ, Module.finrank ℝ (T x) = n) (a : Space d)
    {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (weightedMean n μ a (fun _ => 1)) (𝓝[>] 0) (𝓝 L))
    {K r : ℝ} (hr : 0 < r)
    (hb : ∀ᵐ x ∂μ, x ∈ closedBall a r → |height a x| ≤ K * r ^ 2) :
    weightedMean n μ a (height a) r / r ^ 2 ≤ K * (weightedMean n μ a (fun _ => 1) r - L) := by
  have heq : (fun x => K * r ^ 2 * (1 : ℝ) - height a x) =
      fun x => innerSL ℝ a x + (K * r ^ 2 - ‖a‖ ^ 2) := by
    funext x
    simp only [height, innerSL_apply_apply, inner_neg_left]
    ring
  have hpos : ∀ᵐ x ∂μ, x ∈ closedBall a r → 0 ≤ innerSL ℝ a x + (K * r ^ 2 - ‖a‖ ^ 2) := by
    filter_upwards [hb] with x hx hxball
    rw [← congrFun heq x]
    linarith only [(le_abs_self (height a x)).trans (hx hxball)]
  have hcont : Continuous (fun x => K * r ^ 2 * (1 : ℝ) - height a x) :=
    continuous_const.sub (height_continuous a)
  have hmono := affine_mono μ hstat h_rank a a (K * r ^ 2 - ‖a‖ ^ 2) hpos
  rw [← heq] at hmono
  have h := meanValue μ a hL hlim hcont hr hmono
  rw [weightedMean_const_sub μ a continuous_const (height_continuous a) _ hr,
    height_center, sub_zero, mul_one] at h
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  nlinarith only [h]

private theorem moment_mean_upper (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {a : Space d} {ρ : ℝ} (ha : a ∈ sphere 0 ρ) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hb : ∀ᵐ x ∂μ, x ∈ closedBall a r → |height a x| ≤ K * r ^ 2) :
    (weightedMean n μ a (q a) r / r ^ 2) / 2 - weightedMean n μ a (height a) r / r ^ 2 ≤
      (K + 1 / 2) * (μ.real ((sphere 0 ρ)ᶜ ∩ closedBall a r) / r ^ n) := by
  have hS : MeasurableSet (sphere (0 : Space d) ρ) := isClosed_sphere.measurableSet
  have hbound : ∀ᵐ x ∂μ, x ∈ closedBall a r →
      (x ∈ sphere 0 ρ → (1 / 2 : ℝ) * q a x - height a x ≤ 0) ∧
      (x ∉ sphere 0 ρ → (1 / 2 : ℝ) * q a x - height a x ≤ (K + 1 / 2) * r ^ 2) := by
    filter_upwards [hb] with x hx hxball
    refine ⟨fun hxS => ?_, fun _ => ?_⟩
    · rw [height_on_sphere ha hxS]
      linarith
    · linarith only [q_le_radius_sq hxball, (neg_le_abs (height a x)).trans (hx hxball)]
  have h := kernel_indicator_bound (n := n) μ hS hr ball_subset_closedBall
    (f := fun x => (1 / 2 : ℝ) * q a x - height a x)
    (((q_contDiff (order := 1) a).continuous.const_mul (1 / 2)).sub (height_continuous a))
    (A := 0) (B := (K + 1 / 2) * r ^ 2) le_rfl (by positivity) hbound
  rw [weightedMean_const_sub μ a (q_contDiff (order := 1) a).continuous (height_continuous a) _ hr,
    zero_mul, zero_add] at h
  calc
    _ = ((1 / 2 : ℝ) * weightedMean n μ a (q a) r - weightedMean n μ a (height a) r) / r ^ 2 := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (sq_pos_of_pos hr)).2
      calc
        _ ≤ ((K + 1 / 2) * r ^ 2 * μ.real ((sphere 0 ρ)ᶜ ∩ closedBall a r)) / r ^ n := h
        _ = _ := by ring

private theorem stationary_sphere_null (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    {T : Space d → Submodule ℝ (Space d)} (hstat : Stationary μ T) (hn : 0 < n)
    {θ : Space d → ℕ} (htan : ∀ᵐ x ∂μ, 0 < θ x ∧ HasTangentPlane n μ x (θ x) (T x))
    (ρ : ℝ) : μ (sphere 0 ρ) = 0 := by
  by_contra hnon
  let S := sphere (0 : Space d) ρ
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  haveI : (ae (μ.restrict S)).NeBot := ae_restrict_neBot.2 hnon
  have hden := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hS.compl
  obtain ⟨a, ha, ⟨hma, hta⟩, hda⟩ := ((ae_restrict_mem hS).and
    ((ae_restrict_of_ae htan).and (ae_restrict_of_ae hden))).exists
  have ha' : a ∉ Sᶜ := fun h => h ha
  rw [indicator_of_notMem ha'] at hda
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) at hda
  have hmass := weightedMass_tendsto μ a (θ a) (T a) hta
  let L : ℝ := (θ a : ℝ) * massConstant n
  have hma' : 0 < (θ a : ℝ) := by exact_mod_cast hma
  have hL : 0 < L := mul_pos hma' (massConstant_pos n)
  obtain ⟨C, hC, hball⟩ := measureBall_bound μ a hmass
  have hoff := outsideMass_tendsto μ a S hball hda
  obtain ⟨K, rs, hK, hr, hrs, hb⟩ := dyadic_height_bound μ hstat htan ha hC hball hoff
  have h_rank := htan.mono fun _ hx => hx.2.1
  have hineq (j : ℕ) : (weightedMean n μ a (q a) (rs j) / (rs j) ^ 2) / 2 ≤
      K * (weightedMean n μ a (fun _ => 1) (rs j) - L) +
        (K + 1 / 2) * (μ.real (Sᶜ ∩ closedBall a (rs j)) / (rs j) ^ n) := by
    linarith only [height_mean_upper μ hstat h_rank a hL hmass (hr j) (hb j),
      moment_mean_upper (n := n) μ ha hK (hr j) (hb j)]
  have hmoment := (((weightedMoment_tendsto μ a (θ a) (T a) hta).comp hrs).div_const 2)
  have hmass' := ((hmass.comp hrs).sub (tendsto_const_nhds (x := L))).const_mul K
  have herror := (hoff.comp hrs).const_mul (K + 1 / 2)
  have hright := hmass'.add herror
  change Tendsto _ atTop (𝓝 (K * (L - L) + (K + 1 / 2) * 0)) at hright
  rw [sub_self, mul_zero, mul_zero, add_zero] at hright
  have hcontr := le_of_tendsto_of_tendsto hmoment hright (Eventually.of_forall hineq)
  exact (not_le_of_gt (div_pos (mul_pos hma' (momentConstant_pos hn)) zero_lt_two)) hcontr

end

end OMA.Mo498060

theorem OMA.solution : type_of% @OMA.S_mo_498060.main := by
  intro n k hn μ T hvar hstat ρ
  obtain ⟨hloc, _, θ, _, _, htan⟩ := hvar
  let : MeasureTheory.IsLocallyFiniteMeasure μ := hloc
  exact OMA.Mo498060.stationary_sphere_null μ hstat hn htan ρ

