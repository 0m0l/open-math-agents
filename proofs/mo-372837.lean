import OMAStatements.S_mo_372837
import Mathlib

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology ContDiff CompactConvergenceCLM

namespace OMA_Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem finite_le_smooth (j : ℕ) : (j : WithTop ENat) ≤ ↑(⊤ : ENat) :=
  WithTop.coe_le_coe.mpr le_top

private theorem mul_smooth {B : TopologicalSpace.Opens E}
    {a : E → ℝ} (ha : ContDiffOn ℝ (↑(⊤ : ENat)) a (B : Set E))
    (φ : TestFunction B ℝ ⊤) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun x => a x * φ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (B : Set E)
  · exact (ha.contDiffAt (B.isOpen.mem_nhds hx)).mul φ.contDiff.contDiffAt
  · have hs : x ∉ tsupport φ := fun h => hx (φ.tsupport_subset h)
    apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    change φ y = 0 at hy
    simp [hy]

private theorem global_bound [FiniteDimensional ℝ E] {G : Type*}
    [NormedAddCommGroup G] {g : E → G}
    (hc : Continuous g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · have hz := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [hz]

private theorem small_derivatives {g : E → ℝ}
    (hg : ContDiff ℝ (↑(⊤ : ENat)) g) {N : ℕ}
    (hzero : ∀ j < N, iteratedFDeriv ℝ j g 0 = 0)
    {r C : ℝ} (hr : 0 ≤ r)
    (hC : ∀ x ∈ closedBall (0 : E) r, ‖iteratedFDeriv ℝ N g x‖ ≤ C) :
    ∀ j ≤ N, ∀ x ∈ closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ j g x‖ ≤ C * r ^ (N - j) := by
  suffices hh : ∀ d ≤ N, ∀ x ∈ closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ (N - d) g x‖ ≤ C * r ^ d by
    intro j hj
    have h : N - (N - j) = j := by omega
    intro x hx
    exact (congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ k g x‖) h).symm.le.trans
      (hh (N - j) (by omega) x hx)
  intro d
  induction d with
  | zero => simpa using fun (_ : 0 ≤ N) => hC
  | succ d ih =>
    intro hd x hx
    let j := N - (d + 1)
    have hj : j < N := by dsimp [j]; omega
    have hj' : j + 1 = N - d := by dsimp [j]; omega
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j g) :=
      hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
    have hbound : ∀ y ∈ closedBall (0 : E) r,
        ‖fderiv ℝ (iteratedFDeriv ℝ j g) y‖ ≤ C * r ^ d := by
      intro y hy
      rw [norm_fderiv_iteratedFDeriv]
      exact (congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ k g y‖) hj').le.trans
        (ih (by omega) y hy)
    have h := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hdiff y) hbound (mem_closedBall_self hr) hx
    rw [hzero j hj, sub_zero, sub_zero] at h
    rw [pow_succ, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_zero_right] using hx)
      (le_trans (norm_nonneg _) (ih (by omega) 0 (mem_closedBall_self hr))))

private noncomputable def bump [HasContDiffBump E] : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def cutoff [HasContDiffBump E] (t : ℝ) (x : E) : ℝ :=
  (bump : ContDiffBump (0 : E)) (t • x)

private theorem cutoff_smooth [HasContDiffBump E] (t : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (cutoff (E := E) t) :=
  (bump : ContDiffBump (0 : E)).contDiff.comp (contDiff_id.const_smul t)

private theorem cutoff_near_zero [HasContDiffBump E] (t : ℝ) :
    cutoff (E := E) t =ᶠ[𝓝 0] 1 := by
  have hc : Continuous (fun x : E => t • x) := continuous_id.const_smul t
  have he := (bump : ContDiffBump (0 : E)).eventuallyEq_one_of_mem_ball
    (x := 0) (mem_ball_self (by change 0 < (1 : ℝ) / 2; norm_num))
  have ht : Tendsto (fun x : E => t • x) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using hc.continuousAt (x := 0) |>.tendsto
  exact he.comp_tendsto ht

private theorem cutoff_off [HasContDiffBump E] {t : ℝ} (ht : 0 < t) {x : E}
    (hx : t⁻¹ < ‖x‖) : cutoff t =ᶠ[𝓝 x] 0 := by
  have h : t * ‖x‖ > 1 := by simpa [mul_comm] using (inv_lt_iff_one_lt_mul₀ ht).mp hx
  have hs : t • x ∉ tsupport (bump : ContDiffBump (0 : E)) := by
    rw [ContDiffBump.tsupport_eq]
    simpa [bump, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      using not_le.mpr h
  have hc : Continuous (fun y : E => t • y) := continuous_id.const_smul t
  exact (notMem_tsupport_iff_eventuallyEq.mp hs).comp_tendsto hc.continuousAt

private theorem cutoff_derivative_off [HasContDiffBump E] {t : ℝ} (ht : 0 < t)
    {x : E} (hx : t⁻¹ < ‖x‖) (g : E → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => cutoff t y * g y) x = 0 := by
  have hz : (fun y => cutoff t y * g y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [cutoff_off ht hx] with y hy
    change cutoff t y = 0 at hy
    simp [hy]
  simpa using (hz.iteratedFDeriv ℝ k).eq_of_nhds

private theorem cutoff_derivative_bound [HasContDiffBump E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (↑(⊤ : ENat)) g) (hs : HasCompactSupport g)
    {N : ℕ} (hzero : ∀ j < N, iteratedFDeriv ℝ j g 0 = 0)
    {k : ℕ} (hk : k ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : E,
      ‖iteratedFDeriv ℝ k (fun y => cutoff t y * g y) x‖ ≤ C := by
  obtain ⟨A, hA, hgA⟩ := global_bound
    (hg.continuous_iteratedFDeriv (finite_le_smooth N)) (hs.iteratedFDeriv N)
  let b : ContDiffBump (0 : E) := bump
  have hb : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖iteratedFDeriv ℝ j b x‖ ≤ M :=
    fun j => global_bound (b.contDiff.continuous_iteratedFDeriv (finite_le_smooth j))
      (b.hasCompactSupport.iteratedFDeriv j)
  choose M hM hbM using hb
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M j * A,
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (by positivity) (hM j)) hA), fun t ht x => ?_⟩
  have ht0 : 0 < t := by linarith
  by_cases hx : x ∈ closedBall (0 : E) t⁻¹
  · have hsmall := small_derivatives hg hzero (inv_nonneg.mpr ht0.le)
      (fun y _ => hgA y)
    refine (norm_iteratedFDeriv_mul_le (cutoff_smooth t) hg x (finite_le_smooth k)).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := by simpa using hj
    have hcut : ‖iteratedFDeriv ℝ j (cutoff (E := E) t) x‖ ≤ t ^ j * M j := by
      change ‖iteratedFDeriv ℝ j (fun y => b (t • y)) x‖ ≤ _
      rw [iteratedFDeriv_comp_const_smul t (b.contDiff.of_le (finite_le_smooth j))]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0.le _)]
      exact mul_le_mul_of_nonneg_left (hbM j (t • x)) (pow_nonneg ht0.le _)
    have hpower : (t⁻¹) ^ (N - (k - j)) ≤ (t⁻¹) ^ j :=
      pow_le_pow_of_le_one (inv_nonneg.mpr ht0.le) (inv_le_one_of_one_le₀ ht) (by omega)
    have hgsmall : ‖iteratedFDeriv ℝ (k - j) g x‖ ≤ A * (t⁻¹) ^ j :=
      (hsmall (k - j) (by omega) x hx).trans (mul_le_mul_of_nonneg_left hpower hA)
    calc
      _ ≤ (k.choose j : ℝ) * (t ^ j * M j) * (A * (t⁻¹) ^ j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcut (by positivity)) hgsmall
          (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht0.le _) (hM j)))
      _ = (k.choose j : ℝ) * M j * A := by
        rw [show (k.choose j : ℝ) * (t ^ j * M j) * (A * (t⁻¹) ^ j) =
          (k.choose j : ℝ) * M j * A * (t * t⁻¹) ^ j by rw [mul_pow]; ring]
        simp [ht0.ne']
  · have hx' : t⁻¹ < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    rw [cutoff_derivative_off ht0 hx' g k, norm_zero]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (by positivity) (hM j)) hA)

private theorem derivative_eval_continuous {g : E → ℝ}
    (hg : ContDiff ℝ (↑(⊤ : ENat)) g) (k : ℕ) (d : Fin k → E) :
    Continuous (fun x => iteratedFDeriv ℝ k g x d) :=
  (continuous_eval_const d).comp (hg.continuous_iteratedFDeriv (finite_le_smooth k))

section Pairing

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {u : E → ℝ}

private theorem term_integrable (hu : Integrable u μ) {g : E → ℝ}
    (hg : ContDiff ℝ (↑(⊤ : ENat)) g) (hs : HasCompactSupport g)
    (k : ℕ) (d : Fin k → E) :
    Integrable (fun x => u x * iteratedFDeriv ℝ k g x d) μ := by
  obtain ⟨C, _, hC⟩ := global_bound
    (hg.continuous_iteratedFDeriv (finite_le_smooth k)) (hs.iteratedFDeriv k)
  apply (hu.bdd_mul (derivative_eval_continuous hg k d).aestronglyMeasurable
    (c := C * ∏ j, ‖d j‖) ?_).congr
  · exact Eventually.of_forall fun x => mul_comm _ _
  · exact Eventually.of_forall fun x => ((iteratedFDeriv ℝ k g x).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hC x) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

private noncomputable def term {B : TopologicalSpace.Opens E}
    (hu : Integrable u μ) {a : E → ℝ}
    (ha : ContDiffOn ℝ (↑(⊤ : ENat)) a (B : Set E))
    (k : ℕ) (d : Fin k → E) : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, u x * iteratedFDeriv ℝ k (fun y => a y * φ y) x d ∂μ
  map_add' φ ψ := by
    have h : (fun y => a y * (φ + ψ) y) =
        (fun y => a y * φ y) + (fun y => a y * ψ y) := by
      funext y
      change a y * (φ y + ψ y) = a y * φ y + a y * ψ y
      ring
    simp_rw [h, iteratedFDeriv_add_apply
      ((mul_smooth ha φ).of_le (finite_le_smooth k)).contDiffAt
      ((mul_smooth ha ψ).of_le (finite_le_smooth k)).contDiffAt,
      add_apply, mul_add]
    exact integral_add
      (term_integrable hu (mul_smooth ha φ) φ.hasCompactSupport.mul_left k d)
      (term_integrable hu (mul_smooth ha ψ) ψ.hasCompactSupport.mul_left k d)
  map_smul' c φ := by
    have h : (fun y => a y * (c • φ) y) = c • (fun y => a y * φ y) := by
      funext y
      change a y * (c * φ y) = c * (a y * φ y)
      ring
    simp_rw [h, iteratedFDeriv_const_smul_apply
      ((mul_smooth ha φ).of_le (finite_le_smooth k)).contDiffAt,
      smul_apply, smul_eq_mul, RingHom.id_apply]
    simpa only [mul_left_comm (u _)] using
      (integral_const_mul c (fun x => u x * iteratedFDeriv ℝ k (fun y => a y * φ y) x d))

private def scale (q : ℕ) : ℝ := ((q + 2 : ℕ) : ℝ)

private theorem scale_ge (q : ℕ) : 1 ≤ scale q := by
  dsimp [scale]
  exact_mod_cast (show 1 ≤ q + 2 by omega)

private theorem scale_tendsto : Tendsto (fun q => (scale q)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

private theorem term_tendsto [HasContDiffBump E] [NullSingletonClass μ]
    (hu : Integrable u μ) {g : E → ℝ} (hg : ContDiff ℝ (↑(⊤ : ENat)) g)
    (hs : HasCompactSupport g) {N : ℕ}
    (hzero : ∀ j < N, iteratedFDeriv ℝ j g 0 = 0)
    {k : ℕ} (hk : k ≤ N) (d : Fin k → E) :
    Tendsto (fun q => ∫ x, u x *
      iteratedFDeriv ℝ k (fun y => cutoff (scale q) y * g y) x d ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := cutoff_derivative_bound hg hs hzero hk
  let D : ℝ := C * ∏ j, ‖d j‖
  let F (q : ℕ) (x : E) :=
    u x * iteratedFDeriv ℝ k (fun y => cutoff (scale q) y * g y) x d
  have hm (q : ℕ) : AEStronglyMeasurable (F q) μ :=
    hu.aestronglyMeasurable.mul
      (derivative_eval_continuous ((cutoff_smooth (scale q)).mul hg) k d).aestronglyMeasurable
  have hi : Integrable (fun x => D * ‖u x‖) μ := hu.norm.const_mul D
  have hb (q : ℕ) (x : E) : ‖F q x‖ ≤ D * ‖u x‖ := by
    rw [mul_comm D, show ‖F q x‖ = ‖u x‖ *
      ‖iteratedFDeriv ℝ k (fun y => cutoff (scale q) y * g y) x d‖ from norm_mul _ _]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((iteratedFDeriv ℝ k (fun y => cutoff (scale q) y * g y) x).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hbound (scale q) (scale_ge q) x)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  have ht : ∀ᵐ x ∂μ, Tendsto (fun q => F q x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [μ.ae_ne (0 : E)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [scale_tendsto.eventually_lt_const (norm_pos_iff.mpr hx)] with q hq
    have hpos : 0 < scale q := lt_of_lt_of_le zero_lt_one (scale_ge q)
    simp [F, cutoff_derivative_off hpos hq g k]
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun x => D * ‖u x‖) hm hi (fun q => Eventually.of_forall (hb q)) ht)

end Pairing

private noncomputable def cut_test [HasContDiffBump E]
    {B : TopologicalSpace.Opens E} (t : ℝ) (φ : TestFunction B ℝ ⊤) :
    TestFunction B ℝ ⊤ :=
  ⟨fun x => cutoff t x * φ x, (cutoff_smooth t).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans φ.tsupport_subset⟩

private theorem cut_difference_support [HasContDiffBump E]
    {B : TopologicalSpace.Opens E} (t : ℝ) (φ : TestFunction B ℝ ⊤) :
    tsupport (φ - cut_test t φ : TestFunction B ℝ ⊤) ⊆ (B : Set E) \ {0} := by
  have he : ⇑(φ - cut_test t φ : TestFunction B ℝ ⊤) =ᶠ[𝓝 0] 0 := by
    filter_upwards [cutoff_near_zero (E := E) t] with x hx
    change cutoff t x = 1 at hx
    change φ x - cutoff t x * φ x = 0
    simp [hx]
  intro x hx
  refine ⟨(φ - cut_test t φ).tsupport_subset hx, ?_⟩
  rintro rfl
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx

private theorem product_jet_zero {B : TopologicalSpace.Opens E}
    (hB : (0 : E) ∈ (B : Set E)) {a : E → ℝ}
    (ha : ContDiffOn ℝ (↑(⊤ : ENat)) a (B : Set E))
    (φ : TestFunction B ℝ ⊤) {N : ℕ}
    (hφ : ∀ j < N, iteratedFDeriv ℝ j (φ : E → ℝ) 0 = 0) :
    ∀ j < N, iteratedFDeriv ℝ j (fun y => a y * φ y) 0 = 0 := by
  intro j hj
  have hu := B.isOpen.uniqueDiffOn (𝕜 := ℝ)
  apply norm_le_zero_iff.mp
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu
    ((mul_smooth ha φ).of_le (finite_le_smooth j)).contDiffAt hB]
  refine (norm_iteratedFDerivWithin_mul_le ha φ.contDiff.contDiffOn hu hB
    (finite_le_smooth j)).trans ?_
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
    (φ.contDiff.of_le (finite_le_smooth (j - i))).contDiffAt hB,
    hφ (j - i) (by omega), norm_zero, mul_zero]

section Operator

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {u : E → ℝ}
variable {B : TopologicalSpace.Opens E} {N : ℕ}
variable {ι : Fin (N + 1) → Type*} [∀ k, Fintype (ι k)]
variable {a : (k : Fin (N + 1)) → ι k → E → ℝ}
variable (d : (k : Fin (N + 1)) → ι k → Fin k.val → E)
variable (hu : Integrable u μ)
variable (ha : ∀ k i, ContDiffOn ℝ (↑(⊤ : ENat)) (a k i) (B : Set E))

private noncomputable def operator : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ :=
  ∑ k : Fin (N + 1), ∑ i : ι k, ((-1 : ℝ) ^ k.val) • term hu (ha k i) k.val (d k i)

private theorem operator_apply (hμB : ∀ᵐ x ∂μ, x ∈ (B : Set E))
    (φ : TestFunction B ℝ ⊤) :
    operator d hu ha φ =
      ∫ x, u x * ∑ k : Fin (N + 1), ∑ i : ι k, (-1 : ℝ) ^ k.val *
        iteratedFDerivWithin ℝ k.val (fun y => a k i y * φ y) (B : Set E) x (d k i) ∂μ := by
  let f (k : Fin (N + 1)) (i : ι k) (x : E) := (-1 : ℝ) ^ k.val *
    (u x * iteratedFDeriv ℝ k.val (fun y => a k i y * φ y) x (d k i))
  have hi (k : Fin (N + 1)) (i : ι k) : Integrable (f k i) μ :=
    (term_integrable hu (mul_smooth (ha k i) φ) φ.hasCompactSupport.mul_left
      k.val (d k i)).const_mul _
  calc
    operator d hu ha φ = ∫ x, ∑ k : Fin (N + 1), ∑ i : ι k, f k i x ∂μ := by
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hi k i))]
      simp only [operator, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun i _ => hi k i)]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hμB] with x hx
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (B.isOpen.uniqueDiffOn)
        ((mul_smooth (ha k i) φ).of_le (finite_le_smooth k.val)).contDiffAt hx]
      dsimp [f]
      ring

private theorem operator_kills_jet [HasContDiffBump E] [NullSingletonClass μ]
    (hB : (0 : E) ∈ (B : Set E))
    (hv : Distribution.IsVanishingOn (operator d hu ha) ((B : Set E) \ {0}))
    (φ : TestFunction B ℝ ⊤)
    (hφ : ∀ j < N, iteratedFDeriv ℝ j (φ : E → ℝ) 0 = 0) :
    operator d hu ha φ = 0 := by
  have he (q : ℕ) : operator d hu ha (cut_test (scale q) φ) = operator d hu ha φ := by
    have hz := hv (φ - cut_test (scale q) φ) (cut_difference_support (scale q) φ)
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  have hterm (k : Fin (N + 1)) (i : ι k) :
      Tendsto (fun q => (-1 : ℝ) ^ k.val *
        term hu (ha k i) k.val (d k i) (cut_test (scale q) φ)) atTop (𝓝 0) := by
    have ht := term_tendsto hu (mul_smooth (ha k i) φ) φ.hasCompactSupport.mul_left
      (product_jet_zero hB (ha k i) φ hφ) (show k.val ≤ N by omega) (d k i)
    have hprod (q : ℕ) : (fun y => a k i y * cut_test (scale q) φ y) =
        (fun y => cutoff (scale q) y * (a k i y * φ y)) := by
      funext y
      change a k i y * (cutoff (scale q) y * φ y) = _
      ring
    simp only [term, LinearMap.coe_mk, AddHom.coe_mk, hprod]
    simpa only [mul_zero] using ht.const_mul ((-1 : ℝ) ^ k.val)
  have hk (k : Fin (N + 1)) :
      Tendsto (fun q => ∑ i : ι k, (-1 : ℝ) ^ k.val *
        term hu (ha k i) k.val (d k i) (cut_test (scale q) φ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => hterm k i))
  have ht : Tendsto (fun q => operator d hu ha (cut_test (scale q) φ)) atTop (𝓝 0) := by
    simpa only [operator, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun k _ => hk k))
  exact tendsto_nhds_unique
    (tendsto_const_nhds (x := operator d hu ha φ) (f := atTop))
    (ht.congr' (Eventually.of_forall he))

end Operator

private noncomputable def derivative_at_zero {B : TopologicalSpace.Opens E}
    {s : ENat} (j : ℕ) (hj : (j : ENat) ≤ s) :
    TestFunction B ℝ s →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ := by
  let L : TestFunction B ℝ s →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ :=
    { toFun := fun φ => iteratedFDeriv ℝ j (φ : E → ℝ) 0
      map_add' := fun φ ψ => iteratedFDeriv_add_apply
        ((φ.contDiff.of_le (WithTop.coe_le_coe.mpr hj)).contDiffAt)
        ((ψ.contDiff.of_le (WithTop.coe_le_coe.mpr hj)).contDiffAt)
      map_smul' := fun c φ => iteratedFDeriv_const_smul_apply (a := c)
        ((φ.contDiff.of_le (WithTop.coe_le_coe.mpr hj)).contDiffAt) }
  refine ⟨L, (TestFunction.continuous_iff_continuous_comp L).mpr ?_⟩
  intro K hK
  let F := L.comp (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  change Continuous F
  apply continuous_of_tendsto_nhds_zero F
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hc := (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ s K).continuous_seminorm j
  have ht : Tendsto (ContDiffMapSupportedIn.seminorm ℝ E ℝ s K j) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using hc.tendsto 0
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun φ =>
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ hj (f := φ) (x := 0)) ht

private noncomputable def jet {B : TopologicalSpace.Opens E} {ι : Type*}
    (b : Module.Basis ι ℝ E) (m : ℕ) :
    TestFunction B ℝ (m : ENat) →L[ℝ] ((Σ j : Fin (m + 1), Fin j.val → ι) → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin p.1.val => E) ℝ →L[ℝ] ℝ :=
      { toFun := fun f => f (fun i => b (p.2 i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const _ }
    ev.comp (derivative_at_zero p.1.val (by exact_mod_cast (show p.1.val ≤ m by omega)))

private theorem extend_from_jet {B : TopologicalSpace.Opens E} {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℝ E) (m : ℕ)
    (L : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ)
    (hL : ∀ φ : TestFunction B ℝ ⊤,
      (∀ j ≤ m, iteratedFDeriv ℝ j (φ : E → ℝ) 0 = 0) → L φ = 0) :
    ∃ T : Distribution B ℝ (m : ENat),
      ∀ φ : TestFunction B ℝ ⊤,
        T (TestFunction.monoCLM ℝ φ : TestFunction B ℝ (m : ENat)) = L φ := by
  classical
  let R : TestFunction B ℝ ⊤ →L[ℝ] TestFunction B ℝ (m : ENat) := TestFunction.monoCLM ℝ
  let J := (jet (B := B) b m).toLinearMap.comp R.toLinearMap
  have hker : J.ker ≤ L.ker := by
    intro φ hφ
    apply LinearMap.mem_ker.mpr
    apply hL
    intro j hj
    have hc : (R φ : E → ℝ) = φ := by
      simpa only [if_pos (show (m : ENat) ≤ ⊤ ∧ B ≤ B from ⟨le_top, le_rfl⟩)] using
        (TestFunction.monoCLM_apply (𝕜 := ℝ) (Ω₂ := B) (n₂ := (m : ENat)) φ)
    ext v
    have he : (iteratedFDeriv ℝ j (φ : E → ℝ) 0).toMultilinearMap = 0 := by
      apply Module.Basis.ext_multilinear (fun _ => b)
      intro w
      have hw := congrFun (LinearMap.mem_ker.mp hφ) (⟨⟨j, by omega⟩, w⟩)
      change iteratedFDeriv ℝ j (R φ : E → ℝ) 0 (fun i => b (w i)) = 0 at hw
      simpa [hc] using hw
    exact DFunLike.congr_fun he v
  let Q := J.quotKerEquivRange
  let F := (J.ker.liftQ L hker).comp Q.symm.toLinearMap
  obtain ⟨A, hA⟩ := F.exists_extend
  let Ac : ((Σ j : Fin (m + 1), Fin j.val → ι) → ℝ) →L[ℝ] ℝ :=
    ⟨A, A.continuous_of_finiteDimensional⟩
  refine ⟨Ac.comp (jet b m), fun φ => ?_⟩
  have h := DFunLike.congr_fun hA (Q (Submodule.Quotient.mk φ))
  change A (↑(Q (Submodule.Quotient.mk φ))) =
    J.ker.liftQ L hker (Q.symm (Q (Submodule.Quotient.mk φ))) at h
  rw [LinearEquiv.symm_apply_apply, Submodule.liftQ_apply] at h
  change A (J φ) = L φ
  exact (J.quotKerEquivRange_apply_mk φ) ▸ h

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_372837.main := by
  intro n N hn E B μ a u ha _ hu Du hv
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d (k : Fin (N + 1)) (i : Fin k.val → Fin n) (j : Fin k.val) : E :=
    EuclideanSpace.single (i j) 1
  let L : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ := operator d hu ha
  have hLu (φ : TestFunction B ℝ ⊤) : L φ = Du φ :=
    operator_apply d hu ha (ae_restrict_mem B.isOpen.measurableSet) φ
  have hvan : Distribution.IsVanishingOn L ((B : Set E) \ {0}) :=
    fun φ hφ => (hLu φ).trans (hv φ hφ)
  have hB : (0 : E) ∈ (B : Set E) := mem_ball_self zero_lt_one
  have hL (φ : TestFunction B ℝ ⊤)
      (hφ : ∀ j < N, iteratedFDeriv ℝ j (φ : E → ℝ) 0 = 0) : L φ = 0 :=
    operator_kills_jet d hu ha hB hvan φ hφ
  cases N with
  | zero =>
    exact Or.inl (fun φ => (hLu φ).symm.trans (hL φ (fun j hj => by omega)))
  | succ m =>
    have hL' (φ : TestFunction B ℝ ⊤)
        (hφ : ∀ j ≤ m, iteratedFDeriv ℝ j (φ : E → ℝ) 0 = 0) : L φ = 0 :=
      hL φ (fun j hj => hφ j (by omega))
    obtain ⟨T, hT⟩ := extend_from_jet (EuclideanSpace.basisFun (Fin n) ℝ).toBasis m L hL'
    exact Or.inr ⟨m, Nat.lt_succ_self m, T, fun φ => (hT φ).trans (hLu φ)⟩
