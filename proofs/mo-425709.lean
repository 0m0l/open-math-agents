import OMAStatements.S_mo_425709
import Mathlib

-- Problem: Isometric embedding of a 2-dimensional orbifold with constant curvature and three cone points
-- Upstream: formal-conjectures statements/mo-425709.lean:0 (declaration OMA.S_mo_425709.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10df77ba5cc772c9e091226e1da220be5cd3a96b/proofs/mo-141151.lean#L1116-L1183 (via LTS Wiki)
section
open Set Polynomial Finset Metric
namespace ConvexAnalysis
section Polynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private theorem eval_det_X_smul_add_one {n : Type*} [Fintype n] [DecidableEq n]
  (M : Matrix n n ℝ) (t : ℝ) :
  eval t (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix n n ℝ).map C)) = (1 + t • M).det := by
 rw [← coe_evalRingHom, RingHom.map_det]
 congr 1
 ext i j
 rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
  Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, map_add, smul_eq_mul,
  smul_eq_mul, map_mul, coe_evalRingHom, eval_X, eval_C, eval_C, add_comm, mul_comm]
theorem exists_eval_eq_det_one_add_smul (L : E →L[ℝ] E) :
  ∃ p : ℝ[X], p.natDegree ≤ Module.finrank ℝ E ∧
   ∀ t : ℝ, p.eval t = (1 + t • L).det := by
 let b := Module.finBasis ℝ E
 let M := LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)
 refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin _) (Fin _) ℝ).map C), ?_, ?_⟩
 ·simpa using natDegree_det_X_add_C_le M (1 : Matrix (Fin _) (Fin _) ℝ)
 ·intro t
  have h1 : ((1 + t • L : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • (L : E →ₗ[ℝ] E) := by
   ext; simp
  have h2 : LinearMap.toMatrix b b (1 + t • (L : E →ₗ[ℝ] E)) = 1 + t • M := by
   rw [map_add, map_smul, LinearMap.toMatrix_one]
  rw [eval_det_X_smul_add_one, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h1, h2]
theorem exists_eval_eq_integral_det_one_add_smul [MeasurableSpace E] (μ : MeasureTheory.Measure E)
  {L : E → E →L[ℝ] E} (hint : ∀ t : ℝ, MeasureTheory.Integrable (fun x ↦ (1 + t • L x).det) μ) :
  ∃ Q : ℝ[X], ∀ t, Q.eval t = ∫ x, (1 + t • L x).det ∂μ := by
 set n := Module.finrank ℝ E
 have hinj : Set.InjOn (fun j : ℕ ↦ (j : ℝ)) (Finset.range (n + 1) : Set ℕ) :=
  fun i _ j _ h ↦ Nat.cast_injective h
 refine ⟨Lagrange.interpolate (range (n + 1)) (fun j : ℕ ↦ (j : ℝ))
  (fun j ↦ ∫ x, (1 + (j : ℝ) • L x).det ∂μ), fun t ↦ ?_⟩
 have hpt : ∀ x, (1 + t • L x).det = ∑ j ∈ range (n + 1), (1 + (j : ℝ) • L x).det *
   (Lagrange.basis (range (n + 1)) (fun j : ℕ ↦ (j : ℝ)) j).eval t := by
  intro x
  obtain ⟨p, hp, hpe⟩ := exists_eval_eq_det_one_add_smul (L x)
  have hdeg : p.degree < #(range (n + 1)) := by
   rw [card_range]
   exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  rw [← hpe]
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  simp [Lagrange.interpolate_apply, eval_finsetSum, hpe]
 simp_rw [hpt]
 rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint _).mul_const _]
 simp [Lagrange.interpolate_apply, eval_finsetSum, MeasureTheory.integral_mul_const]
end Polynomial
section Milnor
open MeasureTheory Filter Topology
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem injective_one_add_smul {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
  Function.Injective ((1 + s • L : E →L[ℝ] E) : E → E) := by
 have hK : ‖s • L‖₊ < (1 : ℝ≥0)⁻¹ := by
  rw [inv_one, ← NNReal.coe_lt_coe, coe_nnnorm, norm_smul, Real.norm_eq_abs]
  simpa using h
 exact (AntilipschitzWith.id.add_lipschitzWith (s • L).lipschitz hK).injective
theorem det_one_add_smul_ne_zero {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
  (1 + s • L).det ≠ 0 := by
 intro h0
 rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
 exact h0 (LinearMap.ker_eq_bot.2 (injective_one_add_smul h))
theorem det_one_add_smul_pos {L : E →L[ℝ] E} {t : ℝ} (ht : 0 ≤ t) (h : t * ‖L‖ < 1) :
  0 < (1 + t • L).det := by
 by_contra hneg
 push Not at hneg
 have hc : ContinuousOn (fun s : ℝ ↦ (1 + s • L).det) (Icc 0 t) :=
  (ContinuousLinearMap.continuous_det.comp (continuous_const.add
   (continuous_id.smul continuous_const))).continuousOn
 obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hc ⟨hneg, by simp [ContinuousLinearMap.det]⟩
 refine det_one_add_smul_ne_zero ?_ hs0
 rw [abs_of_nonneg hs.1]
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg L)) h
theorem integral_det_one_add_smul_eq_measureReal [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {A B U W : Set E} {g : E → E} {g' : E → E →L[ℝ] E}
  (hB : Convex ℝ B) (hg' : ∀ x ∈ B, HasStrictFDerivAt g (g' x) x) {C : ℝ}
  (hC : ∀ x ∈ B, ‖g' x‖ ≤ C) {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1) (hA : IsCompact A)
  (hAB : A ⊆ B) (hUo : IsOpen U) (hUA : U ⊆ A) (hU : U.Nonempty) (hW : IsPreconnected W)
  (hUW : ∀ x ∈ U, x + t • g x ∈ W) (hWU : ∀ x ∈ A, x + t • g x ∈ W → x ∈ U) :
  ∫ x in U, (1 + t • g' x).det ∂μ = μ.real W := by
 set f : E → E := fun x ↦ x + t • g x
 have hf' : ∀ x ∈ B, HasStrictFDerivAt f (1 + t • g' x) x := fun x hx ↦
  (hasStrictFDerivAt_id x).add ((hg' x hx).const_smul t)
 have hfc : ContinuousOn f A := fun x hx ↦ (hf' x (hAB hx)).continuousAt.continuousWithinAt
 have htV : ∀ x ∈ B, t * ‖g' x‖ < 1 := fun x hx ↦
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht0) htC
 have hinj : InjOn f B := by
  intro x hx y hy hxy
  have hlip := hB.norm_image_sub_le_of_norm_hasFDerivWithin_le
   (fun z hz ↦ (hg' z hz).hasFDerivAt.hasFDerivWithinAt) hC hx hy
  have h1 : x - y = t • (g y - g x) := by
   simp only [f] at hxy
   rw [smul_sub]
   linear_combination (norm := module) hxy
  have h2 : ‖x - y‖ ≤ t * C * ‖x - y‖ := by
   calc ‖x - y‖ = t * ‖g y - g x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht0]
    _ ≤ t * (C * ‖y - x‖) := mul_le_mul_of_nonneg_left hlip ht0
    _ = t * C * ‖x - y‖ := by rw [norm_sub_rev]; ring
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)
 have himage : f '' U = W := by
  refine Subset.antisymm (image_subset_iff.2 hUW) ?_
  have hopen : IsOpen (f '' U) := by
   refine isOpen_iff_mem_nhds.2 ?_
   rintro _ ⟨x, hx, rfl⟩
   have hx' := hAB (hUA hx)
   rw [← (hf' x hx').map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.injective_iff_surjective.1 (injective_one_add_smul
     (by rw [abs_of_nonneg ht0]; exact htV x hx'))))]
   exact image_mem_map (hUo.mem_nhds hx)
  obtain ⟨x₀, hx₀⟩ := hU
  refine hW.subset_of_closure_inter_subset hopen ⟨f x₀, hUW x₀ hx₀, x₀, hx₀, rfl⟩ ?_
  rintro y ⟨hy, hyW⟩
  obtain ⟨x, hx, rfl⟩ :=
   closure_minimal (image_mono hUA) (hA.image_of_continuousOn hfc).isClosed hy
  exact ⟨x, hWU x hx hyW, rfl⟩
 have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ hUo.measurableSet
  (fun x hx ↦ (hf' x (hAB (hUA hx))).hasFDerivAt.hasFDerivWithinAt)
  (hinj.mono (hUA.trans hAB)) (fun _ ↦ (1 : ℝ))
 rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcv
 rw [hcv]
 refine setIntegral_congr_fun hUo.measurableSet fun x hx ↦ ?_
 rw [smul_eq_mul, mul_one, abs_of_pos (det_one_add_smul_pos ht0 (htV x (hAB (hUA hx))))]
end Milnor
section NoRetraction
open MeasureTheory Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private theorem det_eq_zero_of_hasFDerivAt_of_eventually_norm_eq {r : E → E} {x : E}
  {L : E →L[ℝ] E} (hr : HasFDerivAt r L x) (h1 : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : L.det = 0 := by
 have h2 := hr.norm_sq
 have h3 : HasFDerivAt (fun y ↦ ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
  (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy ↦ by simp [hy])
 have h0 := h2.unique h3
 by_contra hdet
 have hinj : Function.Injective (L : E →ₗ[ℝ] E) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hker
  exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)
 obtain ⟨h, hh⟩ := LinearMap.injective_iff_surjective.1 hinj (r x)
 have := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ h) h0
 simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
  zero_apply] at this
 rw [ContinuousLinearMap.coe_coe] at hh
 rw [hh, real_inner_self_eq_norm_sq, h1.self_of_nhds] at this
 norm_num at this
private theorem false_of_contDiffAt_retraction {r : E → E}
  (hr : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x)
  (hrS : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hid : ∀ x, ‖x‖ = 1 → r x = x) : False := by
 borelize E
 let μ : Measure E := Measure.addHaar
 set r' := fderiv ℝ r
 have hr' : ∀ x ∈ closedBall (0 : E) 1, HasStrictFDerivAt r (r' x) x := fun x hx ↦
  (hr x hx).hasStrictFDerivAt one_ne_zero
 have hr'c : ContinuousOn r' (closedBall (0 : E) 1) := fun x hx ↦
  ((hr x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
 have hVc : ContinuousOn (fun x ↦ r' x - 1) (closedBall (0 : E) 1) :=
  (continuous_id.sub continuous_const).comp_continuousOn hr'c
 obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hVc
 have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
 have key : ∀ t, 0 ≤ t → t < 1 → t * C < 1 →
   ∫ x in ball (0 : E) 1, (1 + t • (r' x - 1)).det ∂μ = μ.real (ball (0 : E) 1) := by
  intro t ht0 ht1 htC
  refine integral_det_one_add_smul_eq_measureReal μ (convex_closedBall (0 : E) 1)
   (g := fun x ↦ r x - x) (fun x hx ↦ (hr' x hx).sub (hasStrictFDerivAt_id x)) hC ht0 htC
   (isCompact_closedBall 0 1) subset_rfl isOpen_ball ball_subset_closedBall
   ⟨0, mem_ball_self one_pos⟩ (convex_ball (0 : E) 1).isPreconnected (fun x hx ↦ ?_)
   fun x hx hxW ↦ ?_
  ·have hx' : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
   rw [mem_ball_zero_iff] at hx ⊢
   have e : x + t • (r x - x) = (1 - t) • x + t • r x := by module
   rw [e]
   calc ‖(1 - t) • x + t • r x‖ ≤ (1 - t) * ‖x‖ + t * ‖r x‖ := by
         refine (norm_add_le _ _).trans ?_
         rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < 1 := by rw [hrS x hx']; nlinarith
  ·rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
   ·exact mem_ball_zero_iff.2 hlt
   ·rw [hid x heq, sub_self, smul_zero, add_zero, mem_ball_zero_iff, heq] at hxW
    exact absurd hxW (lt_irrefl _)
 have hint : ∀ s : ℝ, Integrable (fun x ↦ (1 + s • (r' x - 1)).det) (μ.restrict (ball 0 1)) :=
  fun s ↦ (((ContinuousLinearMap.continuous_det.comp
   ((continuous_const_smul s).const_add 1)).comp_continuousOn hVc).integrableOn_compact
   (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
 obtain ⟨Q, hQ⟩ := exists_eval_eq_integral_det_one_add_smul _ hint
 have hQc : Q = Polynomial.C (μ.real (ball (0 : E) 1)) := by
  refine sub_eq_zero.1 (eq_zero_of_infinite_isRoot _
   ((Set.Ico_infinite (by positivity : (0 : ℝ) < 1 / (C + 1))).mono fun t ht ↦ ?_))
  have h := ht.2
  rw [lt_div_iff₀ (by positivity)] at h
  simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, hQ,
   key t ht.1 (by nlinarith [ht.1]) (by nlinarith [ht.1]), sub_self]
 have h1 := hQ 1
 rw [hQc, eval_C] at h1
 have h0 : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (r' x - 1)).det ∂μ = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [one_smul, add_sub_cancel]
  refine det_eq_zero_of_hasFDerivAt_of_eventually_norm_eq
   (hr' x (ball_subset_closedBall hx)).hasFDerivAt ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hrS y (ball_subset_closedBall hy)
 have hpos : 0 < μ.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
 linarith
private theorem exists_isFixedPt_unitBall_of_contDiffAt {g : E → E}
  (hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x)
  (hgK : MapsTo g (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
  ∃ x ∈ closedBall (0 : E) 1, Function.IsFixedPt g x := by
 by_contra hfix
 push Not at hfix
 set a : E → ℝ := fun y ↦ ‖y - g y‖ ^ 2
 set b : E → ℝ := fun y ↦ ⟪y, y - g y⟫_ℝ
 set c : E → ℝ := fun y ↦ 1 - ‖y‖ ^ 2
 set D : E → ℝ := fun y ↦ b y ^ 2 + a y * c y
 set s : E → ℝ := fun y ↦ (-b y + √(D y)) / a y
 set r : E → E := fun y ↦ y + s y • (y - g y)
 have ha : ∀ y ∈ closedBall (0 : E) 1, 0 < a y := fun y hy ↦ by
  have : y - g y ≠ 0 := sub_ne_zero.2 fun h ↦ hfix y hy h.symm
  simp only [a]
  positivity
 have hc : ∀ y ∈ closedBall (0 : E) 1, 0 ≤ c y := fun y hy ↦ by
  have : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  simp only [c]
  nlinarith [norm_nonneg y]
 have hb : ∀ y ∈ closedBall (0 : E) 1, a y - c y ≤ 2 * b y := fun y hy ↦ by
  have hg1 : ‖g y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hgK hy)
  have e : ‖y - g y‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, g y⟫_ℝ + ‖g y‖ ^ 2 := norm_sub_sq_real y (g y)
  simp only [a, b, c, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (g y)]
 have hD : ∀ y ∈ closedBall (0 : E) 1, 0 < D y := fun y hy ↦ by
  have := ha y hy; have := hc y hy; have := hb y hy
  simp only [D]
  rcases (hc y hy).lt_or_eq with hcp | hc0
  ·nlinarith [sq_nonneg (b y), mul_pos (ha y hy) hcp]
  ·rw [← hc0] at this ⊢
   nlinarith
 have hrS : ∀ y ∈ closedBall (0 : E) 1, ‖r y‖ = 1 := by
  intro y hy
  have hay := ha y hy
  have hS : √(D y) ^ 2 = D y := Real.sq_sqrt (hD y hy).le
  have hsa : s y * a y = -b y + √(D y) := by simp only [s]; field_simp
  have e : ‖r y‖ ^ 2 = ‖y‖ ^ 2 + 2 * s y * b y + s y ^ 2 * a y := by
   simp only [r, a, b]
   rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
   ring
  have e2 : 2 * s y * b y + s y ^ 2 * a y = c y := by
   have h1 : (2 * s y * b y + s y ^ 2 * a y) * a y = c y * a y := by
    have : (s y * a y) ^ 2 + 2 * b y * (s y * a y) = c y * a y := by
     rw [hsa]; nlinarith [hS]
    nlinarith [this]
   exact mul_right_cancel₀ hay.ne' h1
  have : ‖r y‖ ^ 2 = 1 := by rw [e, add_assoc, e2]; simp only [c]; ring
  have h0 : 0 ≤ ‖r y‖ := norm_nonneg _
  nlinarith
 have hid : ∀ y, ‖y‖ = 1 → r y = y := by
  intro y hy
  have hy' : y ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hy.le
  have hc0 : c y = 0 := by simp only [c, hy]; norm_num
  have hbpos : 0 < b y := by have := hb y hy'; have := ha y hy'; linarith
  have hs0 : s y = 0 := by
   simp only [s, D, hc0, mul_zero, add_zero, Real.sqrt_sq hbpos.le, neg_add_cancel, zero_div]
  simp only [r, hs0, zero_smul, add_zero]
 have hr : ∀ y ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r y := by
  intro y hy
  have hw : ContDiffAt ℝ 1 (fun z ↦ z - g z) y := contDiffAt_id.sub (hg y hy)
  have ha' : ContDiffAt ℝ 1 a y := hw.norm_sq ℝ
  have hb' : ContDiffAt ℝ 1 b y := contDiffAt_id.inner ℝ hw
  have hc' : ContDiffAt ℝ 1 c y := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have hD' : ContDiffAt ℝ 1 D y := (hb'.pow 2).add (ha'.mul hc')
  have hs' : ContDiffAt ℝ 1 s y :=
   (hb'.neg.add (hD'.sqrt (hD y hy).ne')).div ha' (ha y hy).ne'
  exact contDiffAt_id.add (hs'.smul hw)
 exact false_of_contDiffAt_retraction hr hrS hid
theorem exists_isFixedPt_unitBall {f : E → E}
  (hf : ContinuousOn f (closedBall (0 : E) 1))
  (hfK : MapsTo f (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
  ∃ x ∈ closedBall (0 : E) 1, Function.IsFixedPt f x := by
 by_contra hfix
 push Not at hfix
 have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
 obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
  (hf.sub continuousOn_id).norm
 set δ := ‖f x₀ - x₀‖
 have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hfix x₀ hx₀))
 obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuousOn_iff.1
  (hBc.uniformContinuousOn_of_continuous hf) (δ / 2) (by positivity)
 obtain ⟨t, htB, htf, hcov⟩ := finite_cover_balls_of_compact hBc (half_pos hη)
 set T := htf.toFinset
 let φ : ∀ z : E, ContDiffBump z := fun _ ↦ ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
 set S : E → ℝ := fun x ↦ ∑ z ∈ T, φ z x
 set g : E → E := fun x ↦ (S x)⁻¹ • ∑ z ∈ T, φ z x • f z
 have hS : ∀ x ∈ closedBall (0 : E) 1, 1 ≤ S x := by
  intro x hx
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hx)
  have h1 : φ z x = 1 := (φ z).one_of_mem_closedBall (ball_subset_closedBall hxz)
  calc 1 = φ z x := h1.symm
   _ ≤ S x := Finset.single_le_sum (f := fun z ↦ φ z x) (fun z _ ↦ (φ z).nonneg)
     (htf.mem_toFinset.2 hzt)
 have hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x := by
  intro x hx
  have hS' : ContDiff ℝ 1 S := ContDiff.sum fun z _ ↦ (φ z).contDiff
  have hN : ContDiff ℝ 1 (fun x ↦ ∑ z ∈ T, φ z x • f z) :=
   ContDiff.sum fun z _ ↦ (φ z).contDiff.smul contDiff_const
  exact (hS'.contDiffAt.inv (by linarith [hS x hx])).smul hN.contDiffAt
 have hgw : ∀ x, g x = ∑ z ∈ T, ((S x)⁻¹ * φ z x) • f z := fun x ↦ by
  simp only [g, Finset.smul_sum, smul_smul]
 have hw1 : ∀ x ∈ closedBall (0 : E) 1, ∑ z ∈ T, (S x)⁻¹ * φ z x = 1 := fun x hx ↦ by
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ (by linarith [hS x hx])
 have hw0 : ∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ T, 0 ≤ (S x)⁻¹ * φ z x := fun x hx z _ ↦
  mul_nonneg (inv_nonneg.2 (by linarith [hS x hx])) (φ z).nonneg
 have hgK : MapsTo g (closedBall (0 : E) 1) (closedBall (0 : E) 1) := fun x hx ↦ by
  rw [hgw]
  exact (convex_closedBall 0 1).sum_mem (hw0 x hx) (hw1 x hx) fun z hz ↦
   hfK (htB (htf.mem_toFinset.1 hz))
 have hclose : ∀ x ∈ closedBall (0 : E) 1, ‖g x - f x‖ ≤ δ / 2 := by
  intro x hx
  have e : g x - f x = ∑ z ∈ T, ((S x)⁻¹ * φ z x) • (f z - f x) := by
   rw [hgw]
   simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1 x hx, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ T, ‖((S x)⁻¹ * φ z x) • (f z - f x)‖
    ≤ ∑ z ∈ T, ((S x)⁻¹ * φ z x) * (δ / 2) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 x hx z hz)]
        rcases eq_or_ne (φ z x) 0 with h0 | h0
        ·simp [h0]
        ·refine mul_le_mul_of_nonneg_left ?_ (hw0 x hx z hz)
         have hxz : x ∈ ball z η := by
          have : x ∈ Function.support (φ z) := h0
          rwa [(φ z).support_eq] at this
         rw [← dist_eq_norm]
         exact (hfη z (htB (htf.mem_toFinset.1 hz)) x hx (mem_ball'.1 hxz)).le
   _ = δ / 2 := by rw [← Finset.sum_mul, hw1 x hx, one_mul]
 obtain ⟨x, hx, hgx⟩ := exists_isFixedPt_unitBall_of_contDiffAt hg hgK
 have h1 : δ ≤ ‖f x - x‖ := hmin hx
 have h2 := hclose x hx
 rw [Function.IsFixedPt.eq hgx, norm_sub_rev] at h2
 linarith
end NoRetraction
end ConvexAnalysis
end
namespace SG
noncomputable section
open Set Topology
theorem exists_fixed_of_bounded {ι : Type} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
  (hf : Continuous f) (C : ℝ) (hC : ∀ x i, |f x i| ≤ C) : ∃ x, f x = x := by
 classical
 set R : ℝ := Real.sqrt ((Fintype.card ι : ℝ) * C ^ 2) + 1 with hR
 have hR0 : 0 < R := by positivity
 let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z =>
  R⁻¹ • WithLp.toLp 2 (f (R • WithLp.ofLp z))
 have hg : Continuous g := by
  have h1 : Continuous fun z : EuclideanSpace ℝ ι => R • WithLp.ofLp z :=
   (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).const_smul R
  have h2 : Continuous fun z : EuclideanSpace ℝ ι => WithLp.toLp 2 (f (R • WithLp.ofLp z)) :=
   (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (hf.comp h1)
  exact h2.const_smul R⁻¹
 have hmaps : MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  intro z _
  rw [mem_closedBall_zero_iff]
  show ‖R⁻¹ • WithLp.toLp 2 (f (R • WithLp.ofLp z))‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), inv_mul_le_iff₀ hR0, mul_one,
   EuclideanSpace.norm_eq]
  refine le_trans (Real.sqrt_le_sqrt ?_) (by rw [hR]; linarith : _ ≤ R)
  calc ∑ i, ‖(WithLp.toLp 2 (f (R • WithLp.ofLp z))) i‖ ^ 2 ≤ ∑ _i : ι, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hC (R • WithLp.ofLp z) i
        show ‖f (R • WithLp.ofLp z) i‖ ^ 2 ≤ C ^ 2
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
   _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp
 obtain ⟨z, -, hz⟩ := ConvexAnalysis.exists_isFixedPt_unitBall hg.continuousOn hmaps
 refine ⟨R • WithLp.ofLp z, ?_⟩
 have hz' : g z = z := hz
 have h2 : R • g z = R • z := by rw [hz']
 have h3 : R • g z = WithLp.toLp 2 (f (R • WithLp.ofLp z)) := by
  show R • (R⁻¹ • _) = _
  rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
 rw [h3] at h2
 have := congrArg WithLp.ofLp h2
 simpa using this
def gK (K x : ℝ) : ℝ := Real.sinh (2 * min x K) / 2 + max (x - K) 0
theorem gK_continuous (K : ℝ) : Continuous (gK K) := by
 unfold gK
 fun_prop
theorem gK_mono (K : ℝ) : Monotone (gK K) := by
 intro x y h
 unfold gK
 have h1 : Real.sinh (2 * min x K) ≤ Real.sinh (2 * min y K) :=
  Real.sinh_le_sinh.2 (by have := min_le_min_right K h; linarith)
 have h2 : max (x - K) 0 ≤ max (y - K) 0 := max_le_max_right 0 (by linarith)
 linarith
theorem gK_zero {K : ℝ} (hK : 0 ≤ K) : gK K 0 = 0 := by
 unfold gK
 rw [min_eq_left hK, max_eq_right (by linarith)]
 simp
theorem gK_nonneg {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : 0 ≤ gK K x := by
 rw [← gK_zero hK]; exact gK_mono K hx
theorem le_gK {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : x ≤ gK K x := by
 unfold gK
 have h1 : 2 * min x K ≤ Real.sinh (2 * min x K) :=
  Real.self_le_sinh_iff.2 (by have := le_min hx hK; linarith)
 rcases le_total x K with h | h
 ·rw [min_eq_left h] at *
  have := le_max_right (x - K) 0
  linarith
 ·rw [min_eq_right h] at *
  have := le_max_left (x - K) 0
  linarith
theorem gK_eq {K x : ℝ} (hx : x ≤ K) : gK K x = Real.sinh (2 * x) / 2 := by
 unfold gK
 rw [min_eq_left hx, max_eq_right (by linarith)]; ring
def dn (i : ℕ) : ℕ := if i = 0 then 1 else i - 1
def up (m j : ℕ) : ℕ := if j = m then m - 1 else j + 1
def om (m i : ℕ) : ℝ := if i = 0 ∨ i = m then 1 / 2 else 1
theorem om_pos (m i : ℕ) : 0 < om m i := by unfold om; split_ifs <;> norm_num
theorem om_le (m i : ℕ) : om m i ≤ 1 := by unfold om; split_ifs <;> norm_num
theorem half_le_om (m i : ℕ) : 1 / 2 ≤ om m i := by unfold om; split_ifs <;> norm_num
def mass (m : ℕ) (K B : ℝ) (u : ℕ → ℕ → ℝ) : ℝ :=
 ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), om m i * om m j * (B / m ^ 2) * gK K (u i j)
structure DiscSol (m : ℕ) (K B lam : ℝ) (u : ℕ → ℕ → ℝ) : Prop where
 lam_pos : 0 < lam
 nonneg : ∀ i j, 0 ≤ u i j
 zero : ∀ j, u m j = 0
 anti_x : ∀ i j, i < m → u (i + 1) j ≤ u i j
 anti_y : ∀ i j, j < m → u i (j + 1) ≤ u i j
 eq : ∀ i j, i < m → j ≤ m →
  (m : ℝ) ^ 2 * (2 * u i j - u (dn i) j - u (i + 1) j)
   + (m / B) ^ 2 * (2 * u i j - u i (dn j) - u i (up m j))
   = lam * gK K (u i j) + if i = 0 ∧ j = 0 then Real.pi / 6 * 4 * (m ^ 2 / B) else 0
 mass_eq : lam * mass m K B u = Real.pi / 12
structure Cls (m : ℕ) (M : ℝ) (u : ℕ → ℕ → ℝ) : Prop where
 nonneg : ∀ i j, i ≤ m → j ≤ m → 0 ≤ u i j
 le : ∀ i j, i ≤ m → j ≤ m → u i j ≤ M * (1 - ((i : ℝ) / m) ^ 2)
 anti_x : ∀ i j, i < m → j ≤ m → u (i + 1) j ≤ u i j
 anti_y : ∀ i j, i ≤ m → j < m → u i (j + 1) ≤ u i j
theorem Cls.anti {m : ℕ} {M : ℝ} {u : ℕ → ℕ → ℝ} (h : Cls m M u) {i i' j j' : ℕ}
  (hi : i ≤ i') (hj : j ≤ j') (hi' : i' ≤ m) (hj' : j' ≤ m) : u i' j' ≤ u i j := by
 have h1 : ∀ k, i ≤ k → k ≤ m → u k j' ≤ u i j' := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih => intro hkm; exact (h.anti_x k j' (by omega) hj').trans (ih (by omega))
 have h2 : ∀ k, j ≤ k → k ≤ m → u i k ≤ u i j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih => intro hkm; exact (h.anti_y i k (by omega) (by omega)).trans (ih (by omega))
 exact (h1 i' hi hi').trans (h2 j' hj hj')
def clp (m : ℕ) (M : ℝ) (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
 max 0 (min (u i j) (M * (1 - ((i : ℝ) / m) ^ 2)))
theorem rng_ne (m : ℕ) : (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).Nonempty :=
 ⟨(0, 0), by simp⟩
def ret (m : ℕ) (M : ℝ) (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
 if i ≤ m ∧ j ≤ m then
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).sup' (rng_ne m)
   (fun p => clp m M u (max i p.1) (max j p.2))
 else 0
theorem ret_continuous (m : ℕ) (M : ℝ) : Continuous (ret m M) := by
 refine continuous_pi fun i => continuous_pi fun j => ?_
 unfold ret
 split_ifs with h
 ·refine Continuous.finset_sup'_apply _ fun p _ => ?_
  unfold clp
  fun_prop
 ·exact continuous_const
theorem ret_cls {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M) (u : ℕ → ℕ → ℝ) : Cls m M (ret m M u) := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have hb : ∀ i : ℕ, i ≤ m → 0 ≤ M * (1 - ((i : ℝ) / m) ^ 2) := by
  intro i hi
  have h1 : (i : ℝ) / m ≤ 1 := by
   rw [div_le_one hm0]; exact_mod_cast hi
  have h0 : 0 ≤ (i : ℝ) / m := by positivity
  have : ((i : ℝ) / m) ^ 2 ≤ 1 := by nlinarith
  exact mul_nonneg hM (by linarith)
 have hstep : ∀ i j i' j', i ≤ i' → j ≤ j' → i' ≤ m → j' ≤ m → ret m M u i' j' ≤ ret m M u i j := by
  intro i j i' j' hi hj hi' hj'
  unfold ret
  rw [if_pos ⟨hi', hj'⟩, if_pos ⟨hi.trans hi', hj.trans hj'⟩]
  refine Finset.sup'_le _ _ fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hp
  have := Finset.le_sup' (f := fun p : ℕ × ℕ => clp m M u (max i p.1) (max j p.2))
   (s := Finset.range (m + 1) ×ˢ Finset.range (m + 1)) (b := (max i' p.1, max j' p.2))
   (by simp only [Finset.mem_product, Finset.mem_range]; omega)
  have e1 : max i (max i' p.1) = max i' p.1 := by omega
  have e2 : max j (max j' p.2) = max j' p.2 := by omega
  simp only [e1, e2] at this
  exact this
 refine ⟨?_, ?_, ?_, ?_⟩
 ·intro i j hi hj
  unfold ret
  rw [if_pos ⟨hi, hj⟩]
  refine le_trans ?_ (Finset.le_sup' (f := fun p : ℕ × ℕ => clp m M u (max i p.1) (max j p.2))
   (b := (0, 0)) (by simp))
  exact le_max_left _ _
 ·intro i j hi hj
  unfold ret
  rw [if_pos ⟨hi, hj⟩]
  refine Finset.sup'_le _ _ fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hp
  refine max_le (hb i hi) ((min_le_right _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hM
  have : (i : ℝ) / m ≤ ((max i p.1 : ℕ) : ℝ) / m := by
   gcongr; exact le_max_left _ _
  have h0 : 0 ≤ (i : ℝ) / m := by positivity
  have := pow_le_pow_left₀ h0 this 2
  linarith
 ·intro i j hi hj
  exact hstep i j (i + 1) j (by omega) le_rfl (by omega) hj
 ·intro i j hi hj
  exact hstep i j i (j + 1) le_rfl (by omega) hi (by omega)
theorem ret_eq {m : ℕ} {M : ℝ} {u : ℕ → ℕ → ℝ} (h : Cls m M u) {i j : ℕ}
  (hi : i ≤ m) (hj : j ≤ m) : ret m M u i j = u i j := by
 unfold ret
 rw [if_pos ⟨hi, hj⟩]
 have hc : ∀ i j, i ≤ m → j ≤ m → clp m M u i j = u i j := by
  intro i j hi hj
  unfold clp
  rw [min_eq_left (h.le i j hi hj), max_eq_right (h.nonneg i j hi hj)]
 apply le_antisymm
 ·refine Finset.sup'_le _ _ fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rw [hc _ _ (by omega) (by omega)]
  exact h.anti (le_max_left _ _) (le_max_left _ _) (by omega) (by omega)
 ·have := Finset.le_sup' (f := fun p : ℕ × ℕ => clp m M u (max i p.1) (max j p.2))
   (s := Finset.range (m + 1) ×ˢ Finset.range (m + 1)) (b := (i, j))
   (by simp only [Finset.mem_product, Finset.mem_range]; omega)
  simp only [max_self] at this
  rwa [hc i j hi hj] at this
theorem ret_out {m : ℕ} {M : ℝ} {u : ℕ → ℕ → ℝ} {i j : ℕ} (h : ¬ (i ≤ m ∧ j ≤ m)) :
  ret m M u i j = 0 := by
 unfold ret; rw [if_neg h]
def stp (m : ℕ) (B : ℝ) (F : ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
 if i < m ∧ j ≤ m then
  ((m : ℝ) ^ 2 * (u (dn i) j + 2 * u i j + u (i + 1) j)
   + (m / B) ^ 2 * (u i (dn j) + 2 * u i j + u i (up m j)) + F i j)
   / (4 * ((m : ℝ) ^ 2 + (m / B) ^ 2))
 else 0
theorem stp_cls {m : ℕ} (hm : 2 ≤ m) {M B : ℝ} (hB : 0 < B) {F u : ℕ → ℕ → ℝ}
  (hu : Cls m M u) (hF0 : ∀ i j, i < m → j ≤ m → 0 ≤ F i j)
  (hF1 : ∀ i j, i < m → j ≤ m → F i j ≤ 2 * M)
  (hFx : ∀ i j, i + 1 < m → j ≤ m → F (i + 1) j ≤ F i j)
  (hFy : ∀ i j, i < m → j < m → F i (j + 1) ≤ F i j) : Cls m M (stp m B F u) := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 have hD : 0 < 4 * ((m : ℝ) ^ 2 + (m / B) ^ 2) := by positivity
 have ha : 0 ≤ (m : ℝ) ^ 2 := by positivity
 have hb : 0 ≤ ((m : ℝ) / B) ^ 2 := by positivity
 have hdn : ∀ i, i ≤ m → dn i ≤ m := by intro i hi; unfold dn; split_ifs <;> omega
 have hup : ∀ i, i ≤ m → up m i ≤ m := by intro i hi; unfold up; split_ifs <;> omega
 have hnn : ∀ i j, i ≤ m → j ≤ m → 0 ≤ stp m B F u i j := by
  intro i j hi hj
  unfold stp
  split_ifs with h
  ·have h1 := hu.nonneg (dn i) j (hdn i hi) hj
   have h2 := hu.nonneg i j hi hj
   have h3 := hu.nonneg (i + 1) j (by omega) hj
   have h4 := hu.nonneg i (dn j) hi (hdn j hj)
   have h5 := hu.nonneg i (up m j) hi (hup j hj)
   have h6 := hF0 i j h.1 h.2
   positivity
  ·exact le_rfl
 refine ⟨hnn, ?_, ?_, ?_⟩
 ·intro i j hi hj
  unfold stp
  split_ifs with h
  ·rw [div_le_iff₀ hD]
   have h1 := hu.le (dn i) j (hdn i hi) hj
   have h2 := hu.le i j hi hj
   have h3 := hu.le (i + 1) j (by omega) hj
   have h4 := hu.le i (dn j) hi (hdn j hj)
   have h5 := hu.le i (up m j) hi (hup j hj)
   have h6 := hF1 i j h.1 h.2
   have hc : M * (1 - (((dn i : ℕ) : ℝ) / m) ^ 2) + 2 * (M * (1 - ((i : ℝ) / m) ^ 2))
     + M * (1 - (((i + 1 : ℕ) : ℝ) / m) ^ 2) = 4 * (M * (1 - ((i : ℝ) / m) ^ 2)) - 2 * M / m ^ 2 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    ·subst h0; simp [dn]; field_simp; ring
    ·have : ((dn i : ℕ) : ℝ) = i - 1 := by
      unfold dn; rw [if_neg (by omega)]; push_cast [Nat.cast_sub h0]; ring
     rw [this]; push_cast; field_simp; ring
   have e1 : (m : ℝ) ^ 2 * (u (dn i) j + 2 * u i j + u (i + 1) j)
     ≤ (m : ℝ) ^ 2 * (4 * (M * (1 - ((i : ℝ) / m) ^ 2)) - 2 * M / m ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ ha
    linarith
   have e2 : ((m : ℝ) / B) ^ 2 * (u i (dn j) + 2 * u i j + u i (up m j))
     ≤ ((m : ℝ) / B) ^ 2 * (4 * (M * (1 - ((i : ℝ) / m) ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ hb
    linarith
   have e3 : (m : ℝ) ^ 2 * (2 * M / m ^ 2) = 2 * M := by field_simp
   nlinarith
  ·have hj' : ¬ i < m := fun hlt => h ⟨hlt, hj⟩
   have : i = m := by omega
   subst this
   rw [div_self hm0.ne']; simp
 ·intro i j hi hj
  by_cases h : i + 1 < m
  ·unfold stp
   rw [if_pos ⟨h, hj⟩, if_pos ⟨hi, hj⟩]
   refine div_le_div_of_nonneg_right ?_ hD.le
   have h1 : u (dn (i + 1)) j + 2 * u (i + 1) j + u (i + 1 + 1) j ≤ u (dn i) j + 2 * u i j + u (i + 1) j := by
    have e : dn (i + 1) = i := by unfold dn; rw [if_neg (by omega)]; omega
    rw [e]
    have a1 := hu.anti_x (i + 1) j h hj
    have a2 := hu.anti_x i j hi hj
    rcases Nat.eq_zero_or_pos i with h0 | h0
    ·subst h0; simp only [dn, if_true] at *; norm_num at *; linarith
    ·have e' : dn i + 1 = i := by unfold dn; rw [if_neg (by omega)]; omega
     have a3 := hu.anti_x (dn i) j (by omega) hj
     rw [e'] at a3
     linarith
   have h2 : u (i + 1) (dn j) + 2 * u (i + 1) j + u (i + 1) (up m j) ≤ u i (dn j) + 2 * u i j + u i (up m j) := by
    have a1 := hu.anti_x i (dn j) hi (hdn j hj)
    have a2 := hu.anti_x i j hi hj
    have a3 := hu.anti_x i (up m j) hi (hup j hj)
    linarith
   have h3 := hFx i j h hj
   have := mul_le_mul_of_nonneg_left h1 ha
   have := mul_le_mul_of_nonneg_left h2 hb
   linarith
  ·have : stp m B F u (i + 1) j = 0 := by unfold stp; rw [if_neg (by omega)]
   rw [this]; exact hnn i j hi.le hj
 ·intro i j hi hj
  by_cases h : i < m
  ·unfold stp
   rw [if_pos ⟨h, hj⟩, if_pos ⟨h, hj.le⟩]
   refine div_le_div_of_nonneg_right ?_ hD.le
   have h1 : u i (dn (j + 1)) + 2 * u i (j + 1) + u i (up m (j + 1)) ≤ u i (dn j) + 2 * u i j + u i (up m j) := by
    have e : dn (j + 1) = j := by unfold dn; rw [if_neg (by omega)]; omega
    have e2 : up m j = j + 1 := by unfold up; rw [if_neg (by omega)]
    rw [e, e2]
    have a2 := hu.anti_y i j hi hj
    have a1 : u i (up m (j + 1)) ≤ u i j := by
     unfold up; split_ifs with h'
     ·have : m - 1 = j := by omega
      rw [this]
     ·exact (hu.anti_y i (j + 1) hi (by omega)).trans a2
    have a1' : u i (up m (j + 1)) + u i (j + 1) ≤ 2 * u i j - (u i j - u i (j + 1)) := by linarith
    rcases Nat.eq_zero_or_pos j with h0 | h0
    ·subst h0
     have : u i (up m (0 + 1)) ≤ u i 1 := by
      unfold up; rw [if_neg (by omega)]; exact hu.anti_y i 1 hi (by omega)
     simp only [dn, if_true] at *; norm_num at *; linarith
    ·have e' : dn j + 1 = j := by unfold dn; rw [if_neg (by omega)]; omega
     have a3 := hu.anti_y i (dn j) hi (by omega)
     rw [e'] at a3
     linarith
   have h2 : u (dn i) (j + 1) + 2 * u i (j + 1) + u (i + 1) (j + 1) ≤ u (dn i) j + 2 * u i j + u (i + 1) j := by
    have a1 := hu.anti_y (dn i) j (hdn i hi) hj
    have a2 := hu.anti_y i j hi hj
    have a3 := hu.anti_y (i + 1) j (by omega) hj
    linarith
   have h3 := hFy i j h hj
   have := mul_le_mul_of_nonneg_left h1 hb
   have := mul_le_mul_of_nonneg_left h2 ha
   linarith
  ·have : stp m B F u i (j + 1) = 0 := by unfold stp; rw [if_neg (by omega)]
   rw [this]; exact hnn i j hi hj.le
end
noncomputable section
open Set Topology
theorem mass_continuous (m : ℕ) (K : ℝ) :
  Continuous fun p : (ℕ → ℕ → ℝ) × ℝ => mass m K p.2 p.1 := by
 unfold mass
 refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
 have h1 : Continuous fun p : (ℕ → ℕ → ℝ) × ℝ => gK K (p.1 i j) :=
  (gK_continuous K).comp (by fun_prop)
 have h2 : Continuous fun p : (ℕ → ℕ → ℝ) × ℝ => om m i * om m j * (p.2 / m ^ 2) := by fun_prop
 exact h2.mul h1
theorem mass_term_le {m : ℕ} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) {u : ℕ → ℕ → ℝ}
  (hu : ∀ i j, i < m → j ≤ m → 0 ≤ u i j) {i j : ℕ} (hi : i < m) (hj : j ≤ m) :
  1 / 4 * (B / m ^ 2) * gK K (u i j) ≤ mass m K B u := by
 have hnn : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range (m + 1),
   0 ≤ om m i * om m j * (B / m ^ 2) * gK K (u i j) := by
  intro i hi j hj
  simp only [Finset.mem_range] at hi hj
  have h1 := om_pos m i
  have h2 := om_pos m j
  have h3 := gK_nonneg hK (hu i j hi (by omega))
  positivity
 have h1 : om m i * om m j * (B / m ^ 2) * gK K (u i j) ≤ mass m K B u := by
  unfold mass
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (m + 1),
   om m i * om m j * (B / m ^ 2) * gK K (u i j))
   (fun i hi => Finset.sum_nonneg (hnn i hi)) (Finset.mem_range.2 hi))
  exact Finset.single_le_sum (f := fun j => om m i * om m j * (B / m ^ 2) * gK K (u i j))
   (hnn i (Finset.mem_range.2 hi)) (Finset.mem_range.2 (by omega))
 refine le_trans ?_ h1
 have h2 := half_le_om m i
 have h3 := half_le_om m j
 have h4 : 1 / 4 ≤ om m i * om m j := by nlinarith
 have h5 := gK_nonneg hK (hu i j hi hj)
 have h6 : 0 ≤ B / m ^ 2 := by positivity
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 h6) h5
theorem exists_disc {m : ℕ} (hm : 2 ≤ m) {K : ℝ} (hK : 0 ≤ K) {B1 B2 : ℝ} (hB1 : 0 < B1)
  (hB12 : B1 ≤ B2) (Φ : (ℕ → ℕ → ℝ) × ℝ × ℝ → ℝ) (hΦ : Continuous Φ) :
  ∃ u B lam, B1 ≤ B ∧ B ≤ B2 ∧ DiscSol m K B lam u ∧
   (Φ (u, lam, B) = 0 ∨ (B = B1 ∧ Φ (u, lam, B) ≤ 0) ∨ (B = B2 ∧ 0 ≤ Φ (u, lam, B))) := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 have hpi := Real.pi_pos
 let ι := Option (Fin (m + 1) × Fin (m + 1))
 let ext : (ι → ℝ) → ℕ → ℕ → ℝ := fun x i j =>
  if h : i < m + 1 ∧ j < m + 1 then x (some (⟨i, h.1⟩, ⟨j, h.2⟩)) else 0
 have hext : Continuous ext := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun x : ι → ℝ => if h : i < m + 1 ∧ j < m + 1 then x (some (⟨i, h.1⟩, ⟨j, h.2⟩)) else 0
  split_ifs with h
  ·exact continuous_apply _
  ·exact continuous_const
 let M : ℝ := Real.pi / 2 * (m ^ 2 / B1)
 have hM : 0 ≤ M := by positivity
 let β : (ι → ℝ) → ℝ := fun x => max B1 (min B2 (x none))
 have hβ : Continuous β := by show Continuous fun x : ι → ℝ => max B1 (min B2 (x none)); fun_prop
 have hβ1 : ∀ x, B1 ≤ β x := fun x => le_max_left _ _
 have hβ2 : ∀ x, β x ≤ B2 := fun x => max_le hB12 (min_le_left _ _)
 have hβ0 : ∀ x, 0 < β x := fun x => hB1.trans_le (hβ1 x)
 let w : (ι → ℝ) → ℕ → ℕ → ℝ := fun x => ret m M (ext x)
 have hw : Continuous w := (ret_continuous m M).comp hext
 let sr : (ι → ℝ) → ℝ := fun x => Real.pi / 6 * 4 * (m ^ 2 / β x)
 have hsr : Continuous sr := by
  show Continuous fun x : ι → ℝ => Real.pi / 6 * 4 * (m ^ 2 / β x)
  exact continuous_const.mul (continuous_const.div hβ fun x => (hβ0 x).ne')
 have hsr0 : ∀ x, 0 < sr x := by
  intro x; have := hβ0 x
  show 0 < Real.pi / 6 * 4 * (m ^ 2 / β x)
  positivity
 let D : (ι → ℝ) → ℝ := fun x => 4 * ((m : ℝ) ^ 2 + (m / β x) ^ 2)
 have hD0 : ∀ x, 0 < D x := by
  intro x; have := hβ0 x
  show 0 < 4 * ((m : ℝ) ^ 2 + (m / β x) ^ 2)
  positivity
 have hD : Continuous D := by
  show Continuous fun x : ι → ℝ => 4 * ((m : ℝ) ^ 2 + (m / β x) ^ 2)
  exact continuous_const.mul (continuous_const.add
   ((continuous_const.div hβ fun x => (hβ0 x).ne').pow 2))
 let ε : (ι → ℝ) → ℝ := fun x => 1 / 4 * (β x / m ^ 2) * (sr x / D x)
 have hε0 : ∀ x, 0 < ε x := by
  intro x; have := hβ0 x; have := hsr0 x; have := hD0 x
  show 0 < 1 / 4 * (β x / m ^ 2) * (sr x / D x)
  positivity
 have hε : Continuous ε := by
  show Continuous fun x : ι → ℝ => 1 / 4 * (β x / m ^ 2) * (sr x / D x)
  exact (continuous_const.mul (hβ.div_const _)).mul (hsr.div hD fun x => (hD0 x).ne')
 let lam : (ι → ℝ) → ℝ := fun x => Real.pi / 12 / max (mass m K (β x) (w x)) (ε x)
 have hlam0 : ∀ x, 0 < lam x := by
  intro x
  have : 0 < max (mass m K (β x) (w x)) (ε x) := lt_max_of_lt_right (hε0 x)
  show 0 < Real.pi / 12 / max (mass m K (β x) (w x)) (ε x)
  positivity
 have hlam : Continuous lam := by
  refine continuous_const.div ?_ fun x => (lt_max_of_lt_right (hε0 x)).ne'
  exact ((mass_continuous m K).comp (hw.prodMk hβ)).max hε
 let F : (ι → ℝ) → ℕ → ℕ → ℝ := fun x i j =>
  lam x * gK K (w x i j) + if i = 0 ∧ j = 0 then sr x else 0
 have hF : Continuous F := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun x => lam x * gK K (w x i j) + if i = 0 ∧ j = 0 then sr x else 0
  refine (hlam.mul ((gK_continuous K).comp ?_)).add ?_
  ·exact (continuous_apply j).comp ((continuous_apply i).comp hw)
  ·split_ifs
   ·exact hsr
   ·exact continuous_const
 let st : (ι → ℝ) → ℕ → ℕ → ℝ := fun x => stp m (β x) (F x) (w x)
 have hwij : ∀ i j, Continuous fun x => w x i j := fun i j =>
  (continuous_apply j).comp ((continuous_apply i).comp hw)
 have hst : ∀ i j, Continuous fun x => st x i j := by
  intro i j
  show Continuous fun x => stp m (β x) (F x) (w x) i j
  unfold stp
  split_ifs with h
  ·refine Continuous.div ?_ hD fun x => (hD0 x).ne'
   have hFij : Continuous fun x => F x i j := (continuous_apply j).comp ((continuous_apply i).comp hF)
   have hb : Continuous fun x => ((m : ℝ) / β x) ^ 2 :=
    (continuous_const.div hβ fun x => (hβ0 x).ne').pow 2
   exact ((continuous_const.mul (((hwij _ _).add (continuous_const.mul (hwij _ _))).add (hwij _ _))).add
    (hb.mul (((hwij _ _).add (continuous_const.mul (hwij _ _))).add (hwij _ _)))).add hFij
  ·exact continuous_const
 have hwC : ∀ x, Cls m M (w x) := fun x => ret_cls (by omega) hM _
 have hlg : ∀ x i j, i < m → j ≤ m → lam x * gK K (w x i j) ≤ Real.pi / 3 * (m ^ 2 / β x) := by
  intro x i j hi hj
  have hb := hβ0 x
  have h1 := mass_term_le (m := m) hK hb.le (u := w x)
   (fun i j hi hj => (hwC x).nonneg i j hi.le hj) hi hj
  have h2 : lam x * mass m K (β x) (w x) ≤ Real.pi / 12 := by
   have hpos : 0 < max (mass m K (β x) (w x)) (ε x) := lt_max_of_lt_right (hε0 x)
   show Real.pi / 12 / max (mass m K (β x) (w x)) (ε x) * mass m K (β x) (w x) ≤ _
   rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
   exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h1 (hlam0 x).le).trans h2
  have h4 : 0 < β x / m ^ 2 := by positivity
  have h5 : lam x * gK K (w x i j) * (β x / m ^ 2) ≤ Real.pi / 3 := by nlinarith
  have h6 : (m : ℝ) ^ 2 / β x = (β x / m ^ 2)⁻¹ := by rw [inv_div]
  rw [h6, ← div_eq_mul_inv, le_div_iff₀ h4]; exact h5
 have hstC : ∀ x, Cls m M (st x) := by
  intro x
  refine stp_cls hm (hβ0 x) (hwC x) ?_ ?_ ?_ ?_
  ·intro i j hi hj
   have h1 := gK_nonneg hK ((hwC x).nonneg i j hi.le hj)
   have h2 := hlam0 x
   have h3 := hsr0 x
   show 0 ≤ lam x * gK K (w x i j) + if i = 0 ∧ j = 0 then sr x else 0
   split_ifs <;> positivity
  ·intro i j hi hj
   have h1 := hlg x i j hi hj
   have h3 := hsr0 x
   have h4 : (m : ℝ) ^ 2 / β x ≤ m ^ 2 / B1 :=
    div_le_div_of_nonneg_left (by positivity) hB1 (hβ1 x)
   have h5 : lam x * gK K (w x i j) + sr x ≤ 2 * M := by
    show lam x * gK K (w x i j) + Real.pi / 6 * 4 * (m ^ 2 / β x) ≤ 2 * (Real.pi / 2 * (m ^ 2 / B1))
    nlinarith
   show (lam x * gK K (w x i j) + if i = 0 ∧ j = 0 then sr x else 0) ≤ 2 * M
   split_ifs <;> linarith
  ·intro i j hi hj
   have h1 := mul_le_mul_of_nonneg_left (gK_mono K ((hwC x).anti_x i j (by omega) hj)) (hlam0 x).le
   have h3 := hsr0 x
   show (lam x * gK K (w x (i + 1) j) + if i + 1 = 0 ∧ j = 0 then sr x else 0) ≤
    lam x * gK K (w x i j) + if i = 0 ∧ j = 0 then sr x else 0
   rw [if_neg (by omega)]
   split_ifs <;> linarith
  ·intro i j hi hj
   have h1 := mul_le_mul_of_nonneg_left (gK_mono K ((hwC x).anti_y i j hi.le hj)) (hlam0 x).le
   have h3 := hsr0 x
   show (lam x * gK K (w x i (j + 1)) + if i = 0 ∧ j + 1 = 0 then sr x else 0) ≤
    lam x * gK K (w x i j) + if i = 0 ∧ j = 0 then sr x else 0
   rw [if_neg (by omega)]
   split_ifs <;> linarith
 let Ψ : (ι → ℝ) → (ι → ℝ) := fun x o =>
  match o with
  | none => max B1 (min B2 (β x + Φ (w x, lam x, β x)))
  | some p => st x p.1 p.2
 have hΨ : Continuous Ψ := by
  refine continuous_pi fun o => ?_
  cases o with
  | none =>
   show Continuous fun x => max B1 (min B2 (β x + Φ (w x, lam x, β x)))
   have : Continuous fun x => Φ (w x, lam x, β x) := hΦ.comp (hw.prodMk (hlam.prodMk hβ))
   fun_prop
  | some p => exact hst p.1 p.2
 obtain ⟨x, hx⟩ := exists_fixed_of_bounded Ψ hΨ (max B2 M) (by
  intro x o
  cases o with
  | none =>
   have h1 : B1 ≤ max B1 (min B2 (β x + Φ (w x, lam x, β x))) := le_max_left _ _
   have h2 : max B1 (min B2 (β x + Φ (w x, lam x, β x))) ≤ B2 := max_le hB12 (min_le_left _ _)
   show |max B1 (min B2 (β x + Φ (w x, lam x, β x)))| ≤ _
   rw [abs_of_nonneg (hB1.le.trans h1)]
   exact h2.trans (le_max_left _ _)
  | some p =>
   show |st x p.1 p.2| ≤ _
   have hp1 : (p.1 : ℕ) ≤ m := by have := p.1.2; omega
   have hp2 : (p.2 : ℕ) ≤ m := by have := p.2.2; omega
   rw [abs_of_nonneg ((hstC x).nonneg _ _ hp1 hp2)]
   refine ((hstC x).le _ _ hp1 hp2).trans (le_trans ?_ (le_max_right _ _))
   have : 0 ≤ (((p.1 : ℕ) : ℝ) / m) ^ 2 := by positivity
   nlinarith)
 have hxn : x none = max B1 (min B2 (β x + Φ (w x, lam x, β x))) := (congrFun hx none).symm
 have hb : β x = x none := by
  have h1 : B1 ≤ x none := by rw [hxn]; exact le_max_left _ _
  have h2 : x none ≤ B2 := by rw [hxn]; exact max_le hB12 (min_le_left _ _)
  show max B1 (min B2 (x none)) = _
  rw [min_eq_right h2, max_eq_right h1]
 have hxs : ∀ i j, i ≤ m → j ≤ m → ext x i j = st x i j := by
  intro i j hi hj
  have h : i < m + 1 ∧ j < m + 1 := by omega
  show (if h : i < m + 1 ∧ j < m + 1 then x (some (⟨i, h.1⟩, ⟨j, h.2⟩)) else 0) = _
  rw [dif_pos h]
  exact (congrFun hx (some (⟨i, h.1⟩, ⟨j, h.2⟩))).symm
 have hextC : Cls m M (ext x) := by
  have h := hstC x
  refine ⟨?_, ?_, ?_, ?_⟩
  ·intro i j hi hj; rw [hxs i j hi hj]; exact h.nonneg i j hi hj
  ·intro i j hi hj; rw [hxs i j hi hj]; exact h.le i j hi hj
  ·intro i j hi hj; rw [hxs i j hi.le hj, hxs (i + 1) j (by omega) hj]; exact h.anti_x i j hi hj
  ·intro i j hi hj; rw [hxs i j hi hj.le, hxs i (j + 1) hi (by omega)]; exact h.anti_y i j hi hj
 have hwst : ∀ i j, i ≤ m → j ≤ m → w x i j = st x i j := by
  intro i j hi hj
  rw [← hxs i j hi hj]
  exact ret_eq hextC hi hj
 have hwo : ∀ i j, ¬ (i ≤ m ∧ j ≤ m) → w x i j = 0 := fun i j h => ret_out h
 have hbx := hβ0 x
 have heq : ∀ i j, i < m → j ≤ m →
   (m : ℝ) ^ 2 * (2 * w x i j - w x (dn i) j - w x (i + 1) j)
    + (m / β x) ^ 2 * (2 * w x i j - w x i (dn j) - w x i (up m j)) = F x i j := by
  intro i j hi hj
  have h1 := hwst i j hi.le hj
  have h2 : st x i j = ((m : ℝ) ^ 2 * (w x (dn i) j + 2 * w x i j + w x (i + 1) j)
   + (m / β x) ^ 2 * (w x i (dn j) + 2 * w x i j + w x i (up m j)) + F x i j) / D x := by
   show stp m (β x) (F x) (w x) i j = _
   unfold stp
   rw [if_pos ⟨hi, hj⟩]
  rw [h2, eq_div_iff (hD0 x).ne'] at h1
  have h3 : w x i j * (4 * ((m : ℝ) ^ 2 + (m / β x) ^ 2)) = _ := h1
  linarith
 have hnn : ∀ i j, 0 ≤ w x i j := by
  intro i j
  by_cases h : i ≤ m ∧ j ≤ m
  ·exact (hwC x).nonneg i j h.1 h.2
  ·rw [hwo i j h]
 have hzero : ∀ j, w x m j = 0 := by
  intro j
  by_cases h : j ≤ m
  ·rw [hwst m j le_rfl h]
   show stp m (β x) (F x) (w x) m j = 0
   unfold stp; rw [if_neg (by omega)]
  ·exact hwo m j (by tauto)
 have hmass : lam x * mass m K (β x) (w x) = Real.pi / 12 := by
  have h1 : sr x / D x ≤ w x 0 0 := by
   rw [div_le_iff₀ (hD0 x)]
   have h2 := heq 0 0 (by omega) (by omega)
   have h3 : sr x ≤ F x 0 0 := by
    show sr x ≤ lam x * gK K (w x 0 0) + if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then sr x else 0
    rw [if_pos ⟨rfl, rfl⟩]
    have := mul_nonneg (hlam0 x).le (gK_nonneg hK (hnn 0 0))
    linarith
   show sr x ≤ w x 0 0 * (4 * ((m : ℝ) ^ 2 + (m / β x) ^ 2))
   have e1 := hnn (dn 0) 0
   have e2 := hnn (0 + 1) 0
   have e3 := hnn 0 (dn 0)
   have e4 := hnn 0 (up m 0)
   have e5 := hnn 0 0
   have a1 : 0 ≤ (m : ℝ) ^ 2 := by positivity
   have a2 : 0 ≤ ((m : ℝ) / β x) ^ 2 := by positivity
   have b1 := mul_nonneg a1 e1
   have b2 := mul_nonneg a1 e2
   have b3 := mul_nonneg a2 e3
   have b4 := mul_nonneg a2 e4
   have b5 := mul_nonneg a1 e5
   have b6 := mul_nonneg a2 e5
   nlinarith
  have h2 : ε x ≤ mass m K (β x) (w x) := by
   refine le_trans ?_ (mass_term_le hK hbx.le (fun i j _ _ => hnn i j) (i := 0) (j := 0)
    (by omega) (by omega))
   show 1 / 4 * (β x / m ^ 2) * (sr x / D x) ≤ _
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   exact h1.trans (le_gK hK (hnn 0 0))
  have h3 : 0 < mass m K (β x) (w x) := (hε0 x).trans_le h2
  show Real.pi / 12 / max (mass m K (β x) (w x)) (ε x) * mass m K (β x) (w x) = _
  rw [max_eq_left h2, div_mul_cancel₀ _ h3.ne']
 refine ⟨w x, β x, lam x, hβ1 x, hβ2 x, ⟨hlam0 x, hnn, hzero, ?_, ?_, heq, hmass⟩, ?_⟩
 ·intro i j hi
  by_cases h : j ≤ m
  ·exact (hwC x).anti_x i j hi h
  ·rw [hwo (i + 1) j (by tauto), hwo i j (by tauto)]
 ·intro i j hj
  by_cases h : i ≤ m
  ·exact (hwC x).anti_y i j h hj
  ·rw [hwo i (j + 1) (by tauto), hwo i j (by tauto)]
 ·rw [← hb] at hxn
  set φ := Φ (w x, lam x, β x) with hφ
  rcases lt_trichotomy φ 0 with h | h | h
  ·right; left
   refine ⟨?_, h.le⟩
   by_contra hne
   have h1 : B1 < β x := lt_of_le_of_ne (hβ1 x) (Ne.symm hne)
   rw [min_eq_right (by linarith [hβ2 x])] at hxn
   rcases le_total B1 (β x + φ) with h2 | h2
   ·rw [max_eq_right h2] at hxn; linarith
   ·rw [max_eq_left h2] at hxn; linarith
  ·left; exact h
  ·right; right
   refine ⟨?_, h.le⟩
   by_contra hne
   have h1 : β x < B2 := lt_of_le_of_ne (hβ2 x) hne
   have h2 : β x < max B1 (min B2 (β x + φ)) := lt_max_of_lt_right (lt_min h1 (by linarith))
   linarith
end
noncomputable section
open Topology Finset
theorem dn_succ (i : ℕ) : dn (i + 1) = i := by unfold dn; simp
theorem dn_zero : dn 0 = 1 := by unfold dn; simp
theorem up_lt {m j : ℕ} (h : j < m) : up m j = j + 1 := by unfold up; rw [if_neg (by omega)]
theorem up_self (m : ℕ) : up m m = m - 1 := by unfold up; simp
theorem om_zero (m : ℕ) : om m 0 = 1 / 2 := by unfold om; simp
theorem om_self (m : ℕ) : om m m = 1 / 2 := by unfold om; simp
theorem om_mid {m i : ℕ} (h0 : 0 < i) (h : i < m) : om m i = 1 := by
 unfold om; rw [if_neg (by omega)]
theorem tele {m : ℕ} (a : ℕ → ℝ) : ∀ J, J < m →
  ∑ j ∈ range (J + 1), om m j * (2 * a j - a (dn j) - a (j + 1)) = a J - a (J + 1) := by
 intro J
 induction J with
 | zero => intro _; simp [om_zero, dn_zero]; ring
 | succ J ih =>
  intro h
  rw [sum_range_succ, ih (by omega), om_mid (by omega) h, dn_succ]; ring
theorem tele_up {m : ℕ} (a : ℕ → ℝ) {J : ℕ} (hJ : J < m) :
  ∑ j ∈ range (J + 1), om m j * (2 * a j - a (dn j) - a (up m j)) = a J - a (J + 1) := by
 rw [← tele a J hJ]
 refine sum_congr rfl fun j hj => ?_
 rw [up_lt (by have := mem_range.1 hj; omega)]
theorem tele_full {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℝ) :
  ∑ j ∈ range (m + 1), om m j * (2 * a j - a (dn j) - a (up m j)) = 0 := by
 obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
 rw [sum_range_succ, tele_up a (by omega : k < k + 1), om_self, dn_succ, up_self]
 simp; ring
theorem green1 {m : ℕ} (a c : ℕ → ℝ) : ∀ I, I < m →
  ∑ i ∈ range (I + 1), om m i * (a i * (2 * c i - c (dn i) - c (i + 1)))
   = ∑ i ∈ range (I + 1), om m i * (c i * (2 * a i - a (dn i) - a (i + 1)))
    + (a (I + 1) * c I - a I * c (I + 1)) := by
 intro I
 induction I with
 | zero => intro _; simp [om_zero, dn_zero]; ring
 | succ J ih =>
  intro h
  rw [sum_range_succ, ih (by omega), sum_range_succ (n := J + 1), om_mid (by omega) h, dn_succ]; ring
def Lp (m : ℕ) (B : ℝ) (v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
 (m : ℝ) ^ 2 * (2 * v i j - v (dn i) j - v (i + 1) j)
  + (m / B) ^ 2 * (2 * v i j - v i (dn j) - v i (up m j))
theorem box_gen {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) (v : ℕ → ℕ → ℝ) {I J : ℕ} (hI : I < m)
  (q : ℕ → ℝ) (hq : ∀ i, ∑ j ∈ range (J + 1), om m j * (2 * v i j - v i (dn j) - v i (up m j)) = q i) :
  ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * Lp m B v i j
   = B * ∑ j ∈ range (J + 1), om m j * (v I j - v (I + 1) j)
    + 1 / B * ∑ i ∈ range (I + 1), om m i * q i := by
 have hm0 : (m : ℝ) ≠ 0 := by positivity
 have e : ∀ i j, om m i * om m j * (B / m ^ 2) * Lp m B v i j
   = B * (om m j * (om m i * (2 * v i j - v (dn i) j - v (i + 1) j)))
    + 1 / B * (om m i * (om m j * (2 * v i j - v i (dn j) - v i (up m j)))) := by
  intro i j; unfold Lp; field_simp
 simp_rw [e, sum_add_distrib, ← mul_sum]
 congr 1
 ·congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, tele (fun i => v i j) I hI]
 ·congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hq i]
theorem box_flux {m : ℕ} {B : ℝ} (hB : 0 < B) (v : ℕ → ℕ → ℝ) {I J : ℕ} (hI : I < m) (hJ : J < m) :
  ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * Lp m B v i j
   = B * ∑ j ∈ range (J + 1), om m j * (v I j - v (I + 1) j)
    + 1 / B * ∑ i ∈ range (I + 1), om m i * (v i J - v i (J + 1)) :=
 box_gen (by omega) hB v hI _ fun i => tele_up (fun j => v i j) hJ
theorem box_flux_full {m : ℕ} {B : ℝ} (hB : 0 < B) (v : ℕ → ℕ → ℝ) {I : ℕ} (hI : I < m) :
  ∑ i ∈ range (I + 1), ∑ j ∈ range (m + 1), om m i * om m j * (B / m ^ 2) * Lp m B v i j
   = B * ∑ j ∈ range (m + 1), om m j * (v I j - v (I + 1) j) := by
 rw [box_gen (by omega) hB v hI (fun _ => 0) fun i => tele_full (by omega) (fun j => v i j)]
 simp
def massb (m : ℕ) (K B : ℝ) (u : ℕ → ℕ → ℝ) (I J : ℕ) : ℝ :=
 ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * gK K (u i j)
theorem sum_om_ge {m : ℕ} : ∀ J, J ≤ m → (J : ℝ) ≤ ∑ j ∈ range (J + 1), om m j := by
 intro J
 induction J with
 | zero => intro _; simp [om_zero]
 | succ J ih =>
  intro h
  rcases Nat.lt_or_ge (J + 1) m with h1 | h1
  ·rw [sum_range_succ, om_mid (by omega) h1]
   have := ih (by omega); push_cast; linarith
  ·have hm : m = J + 1 := by omega
   subst hm
   rw [sum_range_succ, om_self]
   rcases Nat.eq_zero_or_pos J with h0 | h0
   ·subst h0; simp [om_zero]; norm_num
   ·obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
    have h2 : ∀ k', k' ≤ k → ((k' : ℝ) + 1 / 2) ≤ ∑ j ∈ range (k' + 1), om (k + 1 + 1) j := by
     intro k'
     induction k' with
     | zero => intro _; simp [om_zero]
     | succ k' ih' =>
      intro h'
      rw [sum_range_succ, om_mid (by omega) (by omega)]
      have := ih' (by omega); push_cast; linarith
    rw [sum_range_succ, om_mid (by omega) (by omega)]
    have := h2 k le_rfl; push_cast; linarith
theorem sum_om_full {m : ℕ} (hm : 1 ≤ m) : ∑ j ∈ range (m + 1), om m j = m := by
 obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
 have h2 : ∀ k', k' ≤ k → ∑ j ∈ range (k' + 1), om (k + 1) j = (k' : ℝ) + 1 / 2 := by
  intro k'
  induction k' with
  | zero => intro _; simp [om_zero]
  | succ k' ih' =>
   intro h'
   rw [sum_range_succ, om_mid (by omega) (by omega), ih' (by omega)]; push_cast; ring
 rw [sum_range_succ, h2 k le_rfl, om_self]; push_cast; ring
theorem sum_om_lt {m : ℕ} (hm : 1 ≤ m) : ∑ j ∈ range m, om m j = m - 1 / 2 := by
 have := sum_om_full hm
 rw [sum_range_succ, om_self] at this; linarith
section est
variable {m : ℕ} {K B lam : ℝ} {u : ℕ → ℕ → ℝ}
theorem DiscSol.antiX (h : DiscSol m K B lam u) {i i' : ℕ} (hi : i ≤ i') (hi' : i' ≤ m) (j : ℕ) :
  u i' j ≤ u i j := by
 induction i', hi using Nat.le_induction with
 | base => exact le_rfl
 | succ k hk ih => exact (h.anti_x k j (by omega)).trans (ih (by omega))
theorem DiscSol.antiY (h : DiscSol m K B lam u) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ m) (i : ℕ) :
  u i j' ≤ u i j := by
 induction j', hj using Nat.le_induction with
 | base => exact le_rfl
 | succ k hk ih => exact (h.anti_y i k (by omega)).trans (ih (by omega))
theorem DiscSol.Lp_eq (h : DiscSol m K B lam u) {i j : ℕ} (hi : i < m) (hj : j ≤ m) :
  Lp m B u i j = lam * gK K (u i j) + if i = 0 ∧ j = 0 then Real.pi / 6 * 4 * (m ^ 2 / B) else 0 :=
 h.eq i j hi hj
theorem DiscSol.box (h : DiscSol m K B lam u) (hB : 0 < B) {I J : ℕ} (hI : I < m) (hJ : J ≤ m) :
  ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * Lp m B u i j
   = lam * massb m K B u I J + Real.pi / 6 := by
 have hm0 : (m : ℝ) ≠ 0 := by have : 0 < m := by omega
                              positivity
 have e : ∀ i ∈ range (I + 1), ∀ j ∈ range (J + 1),
   om m i * om m j * (B / m ^ 2) * Lp m B u i j
   = lam * (om m i * om m j * (B / m ^ 2) * gK K (u i j))
    + if i = 0 then (if j = 0 then Real.pi / 6 else 0) else 0 := by
  intro i hi j hj
  rw [mem_range] at hi hj
  rw [h.Lp_eq (by omega) (by omega)]
  by_cases h0 : i = 0
  ·by_cases h1 : j = 0
   ·subst h0; subst h1; simp only [and_self, if_true, om_zero]; field_simp; ring
   ·simp only [h1, and_false, if_false, h0, if_true]; ring
  ·simp only [h0, false_and, if_false]; ring
 rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
 simp_rw [sum_add_distrib, ← mul_sum]
 congr 1
 rw [sum_eq_single 0]
 ·simp
 ·intro b _ hb; simp [hb]
 ·intro hh; simp at hh
theorem DiscSol.massb_nonneg (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) (I J : ℕ) :
  0 ≤ massb m K B u I J := by
 refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
 have := om_pos m i; have := om_pos m j; have := gK_nonneg hK (h.nonneg i j)
 positivity
theorem DiscSol.massb_full (h : DiscSol m K B lam u) (hm : 1 ≤ m) :
  lam * massb m K B u (m - 1) m = Real.pi / 12 := by
 rw [← h.mass_eq]; unfold massb mass
 rw [Nat.sub_add_cancel hm]
theorem DiscSol.massb_le (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {I J : ℕ} (hI : I < m)
  (hJ : J ≤ m) : lam * massb m K B u I J ≤ Real.pi / 12 := by
 rw [← h.massb_full (by omega)]
 refine mul_le_mul_of_nonneg_left ?_ h.lam_pos.le
 have hnn : ∀ i j, 0 ≤ om m i * om m j * (B / m ^ 2) * gK K (u i j) := by
  intro i j
  have := om_pos m i; have := om_pos m j; have := gK_nonneg hK (h.nonneg i j)
  positivity
 unfold massb
 calc _ ≤ ∑ i ∈ range (I + 1), ∑ j ∈ range (m + 1), om m i * om m j * (B / m ^ 2) * gK K (u i j) := by
       refine sum_le_sum fun i _ => ?_
       exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => hnn i j
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
    sum_nonneg fun j _ => hnn i j
theorem DiscSol.flux (h : DiscSol m K B lam u) (hB : 0 < B) {I J : ℕ} (hI : I < m) (hJ : J < m) :
  B * ∑ j ∈ range (J + 1), om m j * (u I j - u (I + 1) j)
    + 1 / B * ∑ i ∈ range (I + 1), om m i * (u i J - u i (J + 1))
   = lam * massb m K B u I J + Real.pi / 6 := by
 rw [← box_flux hB u hI hJ, h.box hB hI hJ.le]
theorem DiscSol.flux_full (h : DiscSol m K B lam u) (hB : 0 < B) {I : ℕ} (hI : I < m) :
  B * ∑ j ∈ range (m + 1), om m j * (u I j - u (I + 1) j) = lam * massb m K B u I m + Real.pi / 6 := by
 rw [← box_flux_full hB u hI, h.box hB hI le_rfl]
def colS (m : ℕ) (u : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (m + 1), om m j * u i j
def rowS (m : ℕ) (u : ℕ → ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range m, om m i * u i j
theorem DiscSol.colS_step (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {i : ℕ} (hi : i < m) :
  Real.pi / 6 ≤ B * (colS m u i - colS m u (i + 1)) ∧
   B * (colS m u i - colS m u (i + 1)) ≤ Real.pi / 4 := by
 have h1 := h.flux_full hB hi
 have e : colS m u i - colS m u (i + 1) = ∑ j ∈ range (m + 1), om m j * (u i j - u (i + 1) j) := by
  unfold colS; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
 rw [e, h1]
 have h2 := h.massb_le hK hB hi (le_refl m)
 have h3 := mul_nonneg h.lam_pos.le (h.massb_nonneg hK hB i m)
 constructor <;> linarith
theorem DiscSol.colS_bd (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {k : ℕ} : ∀ i, i + k ≤ m →
  Real.pi / 6 * k ≤ B * (colS m u i - colS m u (i + k)) ∧
   B * (colS m u i - colS m u (i + k)) ≤ Real.pi / 4 * k := by
 induction k with
 | zero => intro i _; simp
 | succ k ih =>
  intro i hi
  have h1 := ih i (by omega)
  have h2 := h.colS_step hK hB (i := i + k) (by omega)
  rw [← add_assoc]; push_cast
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
theorem DiscSol.colS_m (h : DiscSol m K B lam u) : colS m u m = 0 := by
 unfold colS; exact sum_eq_zero fun j _ => by rw [h.zero j, mul_zero]
theorem DiscSol.colS_le (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {i : ℕ} (hi : i ≤ m) :
  B * colS m u i ≤ Real.pi / 4 * (m - i) := by
 have := (h.colS_bd hK hB (k := m - i) i (by omega)).2
 rw [Nat.add_sub_cancel' hi, h.colS_m, sub_zero, Nat.cast_sub hi] at this; exact this
theorem DiscSol.le_colS (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {i : ℕ} (hi : i ≤ m) :
  Real.pi / 6 * (m - i) ≤ B * colS m u i := by
 have := (h.colS_bd hK hB (k := m - i) i (by omega)).1
 rw [Nat.add_sub_cancel' hi, h.colS_m, sub_zero, Nat.cast_sub hi] at this; exact this
theorem sum_om_lin {m : ℕ} : ∑ i ∈ range m, om m i * ((m : ℝ) - i) = (m : ℝ) ^ 2 / 2 := by
 rcases Nat.eq_zero_or_pos m with h | h
 ·subst h; simp
 have h2 : ∀ k, k < m → ∑ i ∈ range (k + 1), om m i * ((m : ℝ) - i) = m / 2 + k * m - k * (k + 1) / 2 := by
  intro k
  induction k with
  | zero => intro _; simp [om_zero]; ring
  | succ k ih => intro hk; rw [sum_range_succ, ih (by omega), om_mid (by omega) hk]; push_cast; ring
 obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
 rw [h2 k (by omega)]; push_cast; ring
theorem DiscSol.lam_le_one (h : DiscSol m K B lam u) (hm : 1 ≤ m) (hK : 0 ≤ K) (hB : 0 < B) : lam ≤ 1 := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have h1 : Real.pi / 12 ≤ mass m K B u := by
  have e : Real.pi / 12 = ∑ i ∈ range m, om m i * (1 / m ^ 2) * (Real.pi / 6 * (m - i)) := by
   have : ∀ i ∈ range m, om m i * (1 / (m : ℝ) ^ 2) * (Real.pi / 6 * (m - i))
     = Real.pi / 6 / m ^ 2 * (om m i * ((m : ℝ) - i)) := fun i _ => by ring
   rw [sum_congr rfl this, ← mul_sum, sum_om_lin]; field_simp; ring
  rw [e]; unfold mass
  refine sum_le_sum fun i hi => ?_
  have h2 := h.le_colS hK hB (mem_range.1 hi).le
  calc om m i * (1 / m ^ 2) * (Real.pi / 6 * (m - i)) ≤ om m i * (1 / m ^ 2) * (B * colS m u i) :=
     mul_le_mul_of_nonneg_left h2 (by have := om_pos m i; positivity)
   _ = ∑ j ∈ range (m + 1), om m i * om m j * (B / m ^ 2) * u i j := by
     unfold colS; rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => by ring
   _ ≤ _ := by
     refine sum_le_sum fun j _ => ?_
     refine mul_le_mul_of_nonneg_left (le_gK hK (h.nonneg i j)) ?_
     have := om_pos m i; have := om_pos m j; positivity
 have h2 := h.mass_eq
 by_contra hc
 push Not at hc
 have := Real.pi_pos
 nlinarith
theorem DiscSol.rowS_step (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {j : ℕ} (hj : j < m) :
  0 ≤ rowS m u j - rowS m u (j + 1) ∧ rowS m u j - rowS m u (j + 1) ≤ Real.pi / 4 * B := by
 have hm : m - 1 + 1 = m := by omega
 have h1 := h.flux hB (I := m - 1) (by omega) hj
 rw [hm] at h1
 have e : rowS m u j - rowS m u (j + 1) = ∑ i ∈ range m, om m i * (u i j - u i (j + 1)) := by
  unfold rowS; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
 have h2 := h.massb_le hK hB (I := m - 1) (by omega) hj.le
 have h3 : 0 ≤ ∑ j ∈ range (j + 1), om m j * (u (m - 1) j - u m j) :=
  sum_nonneg fun j _ => mul_nonneg (om_pos m j).le (by
   have := h.anti_x (m - 1) j (by omega); rw [hm] at this; linarith)
 rw [e]
 constructor
 ·exact sum_nonneg fun i _ => mul_nonneg (om_pos m i).le (by have := h.anti_y i j hj; linarith)
 ·have h4 : 1 / B * ∑ i ∈ range m, om m i * (u i j - u i (j + 1)) ≤ Real.pi / 4 := by
   have := mul_nonneg hB.le h3; linarith
  rw [one_div, inv_mul_le_iff₀ hB] at h4; linarith
theorem DiscSol.rowS_bd (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) : ∀ j, j ≤ m →
  rowS m u 0 - rowS m u j ≤ Real.pi / 4 * B * j := by
 intro j
 induction j with
 | zero => intro _; simp
 | succ j ih =>
  intro hj
  have h1 := ih (by omega)
  have h2 := (h.rowS_step hK hB (j := j) (by omega)).2
  push_cast; linarith
theorem DiscSol.decayY (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {j : ℕ} (hj : j ≤ m) :
  B * j * u 0 j ≤ Real.pi / 4 * m := by
 have h1 := h.colS_le hK hB (i := 0) (by omega)
 have h2 : (j : ℝ) * u 0 j ≤ colS m u 0 := by
  calc (j : ℝ) * u 0 j ≤ (∑ j' ∈ range (j + 1), om m j') * u 0 j :=
     mul_le_mul_of_nonneg_right (sum_om_ge j hj) (h.nonneg _ _)
   _ = ∑ j' ∈ range (j + 1), om m j' * u 0 j := by rw [sum_mul]
   _ ≤ ∑ j' ∈ range (j + 1), om m j' * u 0 j' := by
     refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (om_pos m k).le
     exact h.antiY (by have := mem_range.1 hk; omega) hj 0
   _ ≤ colS m u 0 := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ =>
     mul_nonneg (om_pos m k).le (h.nonneg _ _)
 have := mul_le_mul_of_nonneg_left h2 hB.le
 simp only [Nat.cast_zero, sub_zero] at h1
 linarith
theorem DiscSol.rowS_zero_le (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) (hm : B ≤ m) :
  rowS m u 0 ≤ 3 * Real.pi / 4 * m := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 set J := ⌊(m : ℝ) / B⌋₊ with hJ
 have hq : 1 ≤ (m : ℝ) / B := by rw [le_div_iff₀ hB0]; linarith
 have h1 : (J : ℝ) ≤ m / B := Nat.floor_le (by positivity)
 have h2 : (m : ℝ) / B < J + 1 := Nat.lt_floor_add_one _
 have hJ1 : 1 ≤ J := Nat.le_floor (by exact_mod_cast hq)
 have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
 have h3 : (m : ℝ) / B ≤ 2 * J := by linarith
 have hJB : B * J ≤ m := by rw [le_div_iff₀ hB0] at h1; linarith
 have hJB2 : (m : ℝ) ≤ 2 * (B * J) := by rw [div_le_iff₀ hB0] at h3; linarith
 have hJm : J ≤ m := by
  have : (J : ℝ) ≤ m := by nlinarith
  exact_mod_cast this
 have h4 := h.rowS_bd hK hB0 J hJm
 have h5 := h.decayY hK hB0 hJm
 have h6 : u 0 J ≤ Real.pi / 2 := by
  by_contra hc
  push Not at hc
  have := Real.pi_pos
  nlinarith
 have h7 : rowS m u J ≤ m * (Real.pi / 2) := by
  calc rowS m u J ≤ ∑ i ∈ range m, (Real.pi / 2) := by
        refine sum_le_sum fun i hi => ?_
        have h8 : u i J ≤ Real.pi / 2 := (h.antiX (Nat.zero_le i) (mem_range.1 hi).le J).trans h6
        have := om_pos m i; have := om_le m i; have := h.nonneg i J
        nlinarith
   _ = _ := by simp
 have := Real.pi_pos
 nlinarith
theorem DiscSol.decayX (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) (hm : B ≤ m) {i : ℕ} (hi : i ≤ m) :
  i * u i 0 ≤ 3 * Real.pi / 4 * m := by
 rcases Nat.lt_or_ge i m with hlt | hge
 ·refine le_trans ?_ (h.rowS_zero_le hK hB hm)
  calc (i : ℝ) * u i 0 ≤ (∑ j' ∈ range (i + 1), om m j') * u i 0 :=
     mul_le_mul_of_nonneg_right (sum_om_ge i hi) (h.nonneg _ _)
   _ = ∑ j' ∈ range (i + 1), om m j' * u i 0 := by rw [sum_mul]
   _ ≤ ∑ j' ∈ range (i + 1), om m j' * u j' 0 := by
     refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (om_pos m k).le
     exact h.antiX (by have := mem_range.1 hk; omega) hi 0
   _ ≤ rowS m u 0 := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ =>
     mul_nonneg (om_pos m k).le (h.nonneg _ _)
 ·have : i = m := by omega
  subst this; rw [h.zero 0]; have := Real.pi_pos; simp; positivity
theorem DiscSol.oscX (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {a b i : ℕ} (hai : a < i)
  (hi : i ≤ m) (hb : b ≤ m) :
  ((i : ℝ) - a) * u i 0 ≤ ((i : ℝ) - a) * u a b + Real.pi / 4 * B * b := by
 have hpi := Real.pi_pos
 have hai' : (a : ℝ) < i := by exact_mod_cast hai
 rcases Nat.lt_or_ge i m with hlt | hge
 ·have h1 := h.rowS_bd hK hB b hb
  have h2 : ∑ k ∈ Ico (a + 1) (i + 1), (u i 0 - u a b) ≤ rowS m u 0 - rowS m u b := by
   have e : rowS m u 0 - rowS m u b = ∑ k ∈ range m, om m k * (u k 0 - u k b) := by
    unfold rowS; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
   rw [e]
   have hnn : ∀ k ∈ range m, 0 ≤ om m k * (u k 0 - u k b) := fun k _ =>
    mul_nonneg (om_pos m k).le (by have := h.antiY (Nat.zero_le b) hb k; linarith)
   refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico (a + 1) (i + 1)) ?_ fun k hk _ => hnn k hk)
   ·refine sum_le_sum fun k hk => ?_
    rw [mem_Ico] at hk
    rw [om_mid (by omega) (by omega), one_mul]
    have := h.antiX (by omega : k ≤ i) hi 0
    have := h.antiX (by omega : a ≤ k) (by omega) b
    linarith
   ·intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
  have e : ((i + 1 - (a + 1) : ℕ) : ℝ) = (i : ℝ) - a := by
   rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e] at h2
  nlinarith
 ·have : i = m := by omega
  subst this
  rw [h.zero 0, mul_zero]
  have := h.nonneg a b
  have h3 : 0 < (i : ℝ) - a := by linarith
  positivity
theorem DiscSol.oscY (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {a b j : ℕ} (hbj : b < j)
  (hj : j ≤ m) (ha : a ≤ m) :
  B * (((j : ℝ) - b) * u 0 j) ≤ B * (((j : ℝ) - b) * u a b) + Real.pi / 2 * a := by
 have h1 := (h.colS_bd hK hB (k := a) 0 (by omega)).2
 rw [zero_add] at h1
 have h2 : ∑ k ∈ Ico (b + 1) (j + 1), (1 / 2 * (u 0 j - u a b)) ≤ colS m u 0 - colS m u a := by
  have e : colS m u 0 - colS m u a = ∑ k ∈ range (m + 1), om m k * (u 0 k - u a k) := by
   unfold colS; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
  rw [e]
  have hnn : ∀ k ∈ range (m + 1), 0 ≤ om m k * (u 0 k - u a k) := fun k _ =>
   mul_nonneg (om_pos m k).le (by have := h.antiX (Nat.zero_le a) ha k; linarith)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico (b + 1) (j + 1)) ?_ fun k hk _ => hnn k hk)
  ·refine sum_le_sum fun k hk => ?_
   rw [mem_Ico] at hk
   have h3 := h.antiY (by omega : k ≤ j) hj 0
   have h4 := h.antiY (by omega : b ≤ k) (by omega) a
   have h5 := h.antiX (Nat.zero_le a) ha k
   have h6 := half_le_om m k
   nlinarith
  ·intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
 rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
 have e : ((j + 1 - (b + 1) : ℕ) : ℝ) = (j : ℝ) - b := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring
 rw [e] at h2
 have := mul_le_mul_of_nonneg_left h2 hB.le
 linarith
theorem DiscSol.stepX (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) : ∀ N, N ≤ m →
  B * (u 0 0 - u N 0) ≤ Real.pi / 2 * N := by
 intro N
 induction N with
 | zero => intro _; simp
 | succ N ih =>
  intro hN
  have h1 := ih (by omega)
  have h2 := h.flux hB (I := N) (J := 0) (by omega) (by omega)
  have h3 := h.massb_le hK hB (I := N) (J := 0) (by omega) (by omega)
  have h4 : 0 ≤ 1 / B * ∑ i ∈ range (N + 1), om m i * (u i 0 - u i (0 + 1)) :=
   mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (om_pos m i).le
    (by have := h.anti_y i 0 (by omega); linarith))
  simp only [zero_add, sum_range_one, om_zero] at h2 h4
  push_cast
  nlinarith
end est
end
noncomputable section
open Topology Finset
set_option maxHeartbeats 4000000 in
theorem log_super {x y p q e : ℝ} (hp : 0 < p) (hq : 0 < q) (he : 9 * (p ^ 2 + q ^ 2) ≤ 4 * e) :
  0 ≤ 1 / p ^ 2 * (Real.log ((x - p) ^ 2 + y ^ 2 + e) + Real.log ((x + p) ^ 2 + y ^ 2 + e)
     - 2 * Real.log (x ^ 2 + y ^ 2 + e))
   + 1 / q ^ 2 * (Real.log (x ^ 2 + (y - q) ^ 2 + e) + Real.log (x ^ 2 + (y + q) ^ 2 + e)
     - 2 * Real.log (x ^ 2 + y ^ 2 + e)) := by
 have hH : 0 < p ^ 2 + q ^ 2 := by positivity
 have he0 : 0 < e := by linarith
 set D := x ^ 2 + y ^ 2 + e with hD
 have hDe : e ≤ D := by nlinarith [sq_nonneg x, sq_nonneg y]
 have hD0 : 0 < D := by linarith
 set N1 := 2 * D + p ^ 2 - 4 * x ^ 2 with hN1
 set N2 := 2 * D + q ^ 2 - 4 * y ^ 2 with hN2
 set P1 := D ^ 2 + p ^ 2 * N1 with hP1
 set P2 := D ^ 2 + q ^ 2 * N2 with hP2
 have a1 : 0 < (x - p) ^ 2 + y ^ 2 + e := by positivity
 have a2 : 0 < (x + p) ^ 2 + y ^ 2 + e := by positivity
 have a3 : 0 < x ^ 2 + (y - q) ^ 2 + e := by positivity
 have a4 : 0 < x ^ 2 + (y + q) ^ 2 + e := by positivity
 have e1 : ((x - p) ^ 2 + y ^ 2 + e) * ((x + p) ^ 2 + y ^ 2 + e) = P1 := by
  rw [hP1, hN1, hD]; ring
 have e2 : (x ^ 2 + (y - q) ^ 2 + e) * (x ^ 2 + (y + q) ^ 2 + e) = P2 := by
  rw [hP2, hN2, hD]; ring
 have hP1p : 0 < P1 := e1 ▸ mul_pos a1 a2
 have hP2p : 0 < P2 := e2 ▸ mul_pos a3 a4
 have key : ∀ P N s : ℝ, 0 < s → 0 < P → P = D ^ 2 + s ^ 2 * N →
   N / P ≤ 1 / s ^ 2 * (Real.log P - 2 * Real.log D) := by
  intro P N s hs hP hPN
  have h1 : Real.log P - 2 * Real.log D = Real.log (P / D ^ 2) := by
   rw [Real.log_div hP.ne' (by positivity), Real.log_pow]; push_cast; ring
  have h2 := Real.one_sub_inv_le_log_of_pos (x := P / D ^ 2) (by positivity)
  rw [h1]
  have h3 : N / P = 1 / s ^ 2 * (1 - (P / D ^ 2)⁻¹) := by
   rw [inv_div]
   have : N = (P - D ^ 2) / s ^ 2 := by rw [hPN]; field_simp; ring
   rw [this]; field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
 have k1 := key P1 N1 p hp hP1p hP1
 have k2 := key P2 N2 q hq hP2p hP2
 rw [← Real.log_mul a1.ne' a2.ne', ← Real.log_mul a3.ne' a4.ne', e1, e2]
 refine le_trans ?_ (add_le_add k1 k2)
 rw [div_add_div _ _ hP1p.ne' hP2p.ne']
 refine div_nonneg ?_ (by positivity)
 have hs : N1 + N2 = 4 * e + (p ^ 2 + q ^ 2) := by rw [hN1, hN2, hD]; ring
 have e3 : N1 * P2 + P1 * N2 = D ^ 2 * (4 * e + (p ^ 2 + q ^ 2)) + (p ^ 2 + q ^ 2) * (N1 * N2) := by
  rw [← hs, hP1, hP2]; ring
 rw [e3]
 have b1 : |N1| ≤ 22 / 9 * D := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg p, sq_nonneg q]
 have b2 : |N2| ≤ 22 / 9 * D := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg p, sq_nonneg q]
 have b3 : |N1 * N2| ≤ (22 / 9 * D) * (22 / 9 * D) := by
  rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
 have b4 := (abs_le.1 b3).1
 have b5 : (p ^ 2 + q ^ 2) * (-(22 / 9 * D * (22 / 9 * D))) ≤ (p ^ 2 + q ^ 2) * (N1 * N2) :=
  mul_le_mul_of_nonneg_left b4 hH.le
 have b6 : D ^ 2 * (9 * (p ^ 2 + q ^ 2)) ≤ D ^ 2 * (4 * e) :=
  mul_le_mul_of_nonneg_left he (by positivity)
 have b7 : 0 ≤ D ^ 2 * (p ^ 2 + q ^ 2) := by positivity
 nlinarith
theorem log_diff_ge {p q M : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ M) :
  (q - p) / M ≤ Real.log q - Real.log p := by
 have hq0 : 0 < q := by linarith
 rw [← Real.log_div hq0.ne' hp.ne']
 refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
 rw [inv_div]
 have : 1 - p / q = (q - p) / q := by field_simp
 rw [this]
 exact div_le_div_of_nonneg_left (by linarith) hq0 hq
theorem log_diff_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
  Real.log q - Real.log p ≤ (q - p) / p := by
 have hq0 : 0 < q := by linarith
 rw [← Real.log_div hq0.ne' hp.ne']
 refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) (le_of_eq ?_)
 field_simp
theorem green_box {m : ℕ} {B : ℝ} (hB : 0 < B) (v c : ℕ → ℕ → ℝ) {I J : ℕ} (hI : I < m) (hJ : J < m) :
  ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * (v i j * Lp m B c i j)
   = ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * (c i j * Lp m B v i j)
    + B * ∑ j ∈ range (J + 1), om m j * (v (I + 1) j * c I j - v I j * c (I + 1) j)
    + 1 / B * ∑ i ∈ range (I + 1), om m i * (v i (J + 1) * c i J - v i J * c i (J + 1)) := by
 have hm0 : (m : ℝ) ≠ 0 := by have : 0 < m := by omega
                              positivity
 have e : ∀ (v c : ℕ → ℕ → ℝ), ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
   om m i * om m j * (B / m ^ 2) * (v i j * Lp m B c i j)
   = B * ∑ j ∈ range (J + 1), om m j * ∑ i ∈ range (I + 1), om m i * (v i j * (2 * c i j - c (dn i) j - c (i + 1) j))
    + 1 / B * ∑ i ∈ range (I + 1), om m i * ∑ j ∈ range (J + 1), om m j * (v i j * (2 * c i j - c i (dn j) - c i (j + 1))) := by
  intro v c
  have : ∀ i ∈ range (I + 1), ∀ j ∈ range (J + 1),
    om m i * om m j * (B / m ^ 2) * (v i j * Lp m B c i j)
    = B * (om m j * (om m i * (v i j * (2 * c i j - c (dn i) j - c (i + 1) j))))
     + 1 / B * (om m i * (om m j * (v i j * (2 * c i j - c i (dn j) - c i (j + 1))))) := by
   intro i _ j hj
   unfold Lp; rw [up_lt (by have := mem_range.1 hj; omega)]; field_simp
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => this i hi j hj]
  simp_rw [sum_add_distrib, ← mul_sum]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
 rw [e v c, e c v]
 have g1 : ∀ j, ∑ i ∈ range (I + 1), om m i * (v i j * (2 * c i j - c (dn i) j - c (i + 1) j))
   = ∑ i ∈ range (I + 1), om m i * (c i j * (2 * v i j - v (dn i) j - v (i + 1) j))
    + (v (I + 1) j * c I j - v I j * c (I + 1) j) := fun j =>
  green1 (fun i => v i j) (fun i => c i j) I hI
 have g2 : ∀ i, ∑ j ∈ range (J + 1), om m j * (v i j * (2 * c i j - c i (dn j) - c i (j + 1)))
   = ∑ j ∈ range (J + 1), om m j * (c i j * (2 * v i j - v i (dn j) - v i (j + 1)))
    + (v i (J + 1) * c i J - v i J * c i (J + 1)) := fun i =>
  green1 (fun j => v i j) (fun j => c i j) J hJ
 simp_rw [g1, g2, mul_add, sum_add_distrib]
 ring
theorem dn_sq (i : ℕ) : ((dn i : ℕ) : ℝ) ^ 2 = ((i : ℝ) - 1) ^ 2 := by
 rcases Nat.eq_zero_or_pos i with h | h
 ·subst h; simp [dn_zero]
 ·unfold dn; rw [if_neg (by omega), Nat.cast_sub h]; simp
section est
variable {m : ℕ} {K B lam : ℝ} {u : ℕ → ℕ → ℝ}
def Dq (m : ℕ) (B e : ℝ) (i j : ℕ) : ℝ := ((i : ℝ) / m) ^ 2 + (B * j / m) ^ 2 + e
def tst (m : ℕ) (B e : ℝ) (i j : ℕ) : ℝ := 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i j))
theorem Dq_pos {e : ℝ} (he : 0 < e) (i j : ℕ) : 0 < Dq m B e i j := by unfold Dq; positivity
theorem Dq_mono (hB : 0 ≤ B) {e : ℝ} {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
  Dq m B e i j ≤ Dq m B e i' j' := by
 unfold Dq
 have h1 : (i : ℝ) ≤ i' := by exact_mod_cast hi
 have h2 : (j : ℝ) ≤ j' := by exact_mod_cast hj
 gcongr
theorem tst_super (hB : 0 < B) {e : ℝ} (he : 9 * ((1 / m : ℝ) ^ 2 + (B / m) ^ 2) ≤ 4 * e) {i j : ℕ}
  (hi : i < m) (hj : j < m) : 0 ≤ Lp m B (tst m B e) i j := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 have h := log_super (x := (i : ℝ) / m) (y := B * j / m) (p := 1 / m) (q := B / m) (e := e)
  (by positivity) (by positivity) he
 have e1 : Dq m B e (dn i) j = ((i : ℝ) / m - 1 / m) ^ 2 + (B * j / m) ^ 2 + e := by
  unfold Dq; rw [div_pow, dn_sq]; ring
 have e2 : Dq m B e (i + 1) j = ((i : ℝ) / m + 1 / m) ^ 2 + (B * j / m) ^ 2 + e := by
  unfold Dq; push_cast; ring
 have e3 : Dq m B e i (dn j) = ((i : ℝ) / m) ^ 2 + (B * j / m - B / m) ^ 2 + e := by
  unfold Dq
  have : (B * ((dn j : ℕ) : ℝ) / m) ^ 2 = B ^ 2 * ((dn j : ℕ) : ℝ) ^ 2 / m ^ 2 := by ring
  rw [this, dn_sq]; ring
 have e4 : Dq m B e i (j + 1) = ((i : ℝ) / m) ^ 2 + (B * j / m + B / m) ^ 2 + e := by
  unfold Dq; push_cast; ring
 have e5 : Dq m B e i j = ((i : ℝ) / m) ^ 2 + (B * j / m) ^ 2 + e := rfl
 rw [← e1, ← e2, ← e3, ← e4, ← e5] at h
 unfold Lp tst
 rw [up_lt hj]
 have f1 : 1 / (1 / (m : ℝ)) ^ 2 = m ^ 2 := by field_simp
 have f2 : 1 / (B / (m : ℝ)) ^ 2 = (m / B) ^ 2 := by field_simp
 rw [f1, f2] at h
 nlinarith
theorem DiscSol.Lp_nonneg (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {i j : ℕ} (hi : i < m)
  (hj : j ≤ m) : 0 ≤ Lp m B u i j := by
 rw [h.Lp_eq hi hj]
 have h1 := mul_nonneg h.lam_pos.le (gK_nonneg hK (h.nonneg i j))
 have := Real.pi_pos
 split_ifs <;> positivity
set_option maxHeartbeats 4000000 in
theorem DiscSol.logbd_core (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) {r : ℝ}
  (hr1 : 100 * B ≤ r * m) (hr2 : r ≤ 1 / 4) (hr0 : 0 < r) :
  ∃ a b : ℕ, a < m ∧ b < m ∧ (a : ℝ) ≤ r * m ∧ B * b ≤ r * m ∧
   u a b ≤ 9 / 10 * Real.log (1 / r) + 70 := by
 have hpi := Real.pi_pos
 have hpi2 := Real.pi_lt_d2
 have hB0 : 0 < B := by linarith
 have hm400 : 400 * B ≤ m := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hmn : 0 < m := by exact_mod_cast hm0
 have hrm : 0 < r * m := by positivity
 obtain ⟨J, hJ1, hJ2, hJ3⟩ : ∃ J : ℕ, B * (J + 1) ≤ m ∧ (m : ℝ) / 4 ≤ B * J ∧ J < m := by
  have h1 : ((⌊(m : ℝ) / B⌋₊ : ℕ) : ℝ) ≤ m / B := Nat.floor_le (by positivity)
  have h2 : (m : ℝ) / B < ⌊(m : ℝ) / B⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : 1 ≤ ⌊(m : ℝ) / B⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hB0]; push_cast; linarith)
  refine ⟨⌊(m : ℝ) / B⌋₊ - 1, ?_, ?_, ?_⟩
  ·rw [Nat.cast_sub h3]; rw [le_div_iff₀ hB0] at h1; push_cast; linarith
  ·rw [Nat.cast_sub h3]; rw [div_lt_iff₀ hB0] at h2; push_cast; linarith
  ·have : ((⌊(m : ℝ) / B⌋₊ : ℕ) : ℝ) ≤ m := by
    rw [le_div_iff₀ hB0] at h1; nlinarith [Nat.cast_nonneg (α := ℝ) ⌊(m : ℝ) / B⌋₊]
   have : ⌊(m : ℝ) / B⌋₊ ≤ m := by exact_mod_cast this
   omega
 obtain ⟨a, ha1, ha2⟩ : ∃ a : ℕ, (a : ℝ) ≤ r * m ∧ r * m < a + 1 :=
  ⟨⌊r * m⌋₊, Nat.floor_le hrm.le, Nat.lt_floor_add_one _⟩
 obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ, B * b ≤ r * m ∧ r * m < B * (b + 1) := by
  refine ⟨⌊r * m / B⌋₊, ?_, ?_⟩
  ·have := Nat.floor_le (a := r * m / B) (by positivity)
   rw [le_div_iff₀ hB0] at this; linarith
  ·have := Nat.lt_floor_add_one (r * m / B)
   rw [div_lt_iff₀ hB0] at this; linarith
 have ham : a < m := by
  have : (a : ℝ) < m := by nlinarith
  exact_mod_cast this
 have hbJ : b ≤ J := by
  have : B * (b : ℝ) ≤ B * J := by nlinarith
  exact_mod_cast le_of_mul_le_mul_left this hB0
 refine ⟨a, b, ham, by omega, ha1, hb1, ?_⟩
 set e : ℝ := r ^ 2 / 10 with he
 have he0 : 0 < e := by positivity
 set c := tst m B e with hc
 have hhx : (1 : ℝ) / m ≤ r / 100 := by rw [div_le_iff₀ hm0]; linarith
 have hhy : B / m ≤ r / 100 := by rw [div_le_iff₀ hm0]; linarith
 have hhx0 : (0 : ℝ) < 1 / m := by positivity
 have hhy0 : 0 < B / m := by positivity
 have hes : 9 * ((1 / m : ℝ) ^ 2 + (B / m) ^ 2) ≤ 4 * e := by
  have h1 := pow_le_pow_left₀ hhx0.le hhx 2
  have h2 := pow_le_pow_left₀ hhy0.le hhy 2
  rw [he]; nlinarith [sq_nonneg r]
 have hDq0 : ∀ i j, 0 < Dq m B e i j := fun i j => Dq_pos he0 i j
 have hDle : ∀ i j, i ≤ m → j ≤ J + 1 → Dq m B e i j ≤ 2 + e := by
  intro i j hi hj
  unfold Dq
  have h1 : (i : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hi
  have h2 : B * j / m ≤ 1 := by
   rw [div_le_one hm0]
   have : (j : ℝ) ≤ J + 1 := by exact_mod_cast hj
   nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  linarith
 have hc0 : ∀ i j, i ≤ m → j ≤ J + 1 → 0 ≤ c i j := by
  intro i j hi hj
  have := Real.log_le_log (hDq0 i j) (hDle i j hi hj)
  show 0 ≤ 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i j))
  linarith
 have hcanti : ∀ i i' j j', i ≤ i' → j ≤ j' → c i' j' ≤ c i j := by
  intro i i' j j' hi hj
  have := Real.log_le_log (hDq0 i j) (Dq_mono (m := m) (e := e) hB0.le hi hj)
  show 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i' j'))
   ≤ 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i j))
  linarith
 have hsup : ∀ i j, i < m → j ≤ J → 0 ≤ Lp m B c i j := fun i j hi hj =>
  tst_super hB0 hes hi (by omega)
 have hcm : c 0 0 ≤ Real.log (1 / r) + 15 := by
  have e1 : Dq m B e 0 0 = e := by unfold Dq; simp
  show 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e 0 0)) ≤ _
  rw [e1]
  have h1 : Real.log (2 + e) ≤ 2 := by
   have := Real.log_le_sub_one_of_pos (x := 2 + e) (by positivity)
   have : e ≤ 1 := by rw [he]; nlinarith
   linarith
  have h2 : Real.log e = 2 * Real.log r - Real.log 10 := by
   rw [he, Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h3 : Real.log 10 ≤ 9 := by
   have := Real.log_le_sub_one_of_pos (x := 10) (by norm_num); linarith
  rw [h2, one_div r, Real.log_inv]; linarith
 have hG := green_box hB0 u c (I := m - 1) (J := J) (by omega) hJ3
 have hm1 : m - 1 + 1 = m := by omega
 rw [hm1] at hG
 have hS1 : ∑ i ∈ range m, ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * (c i j * Lp m B u i j)
   ≤ c 0 0 * (Real.pi / 4) := by
  have h1 := h.box hB0 (I := m - 1) (J := J) (by omega) hJ3.le
  have h2 := h.massb_le hK hB0 (I := m - 1) (J := J) (by omega) hJ3.le
  rw [hm1] at h1
  calc _ ≤ ∑ i ∈ range m, ∑ j ∈ range (J + 1), c 0 0 * (om m i * om m j * (B / m ^ 2) * Lp m B u i j) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        rw [mem_range] at hi hj
        have h3 := h.Lp_nonneg hK hB0 hi (j := j) (by omega)
        have h4 := hcanti 0 i 0 j (by omega) (by omega)
        have h5 := om_pos m i; have h6 := om_pos m j
        have h7 : 0 ≤ om m i * om m j * (B / m ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h3) h7
        linarith
   _ = c 0 0 * (lam * massb m K B u (m - 1) J + Real.pi / 6) := by
     rw [← h1]; simp_rw [mul_sum]
   _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hc0 0 0 (by omega) (by omega))
 have hS2 : ∑ j ∈ range (J + 1), om m j * (u m j * c (m - 1) j - u (m - 1) j * c m j) ≤ 0 := by
  refine sum_nonpos fun j hj => ?_
  rw [mem_range] at hj
  rw [h.zero j]
  have h1 := h.nonneg (m - 1) j
  have h2 := hc0 m j le_rfl (by omega)
  have := mul_nonneg h1 h2; have := om_pos m j
  nlinarith
 have hS3 : 1 / B * ∑ i ∈ range m, om m i * (u i (J + 1) * c i J - u i J * c i (J + 1)) ≤ 51 := by
  have hu : ∀ i, i ≤ m → u i J ≤ Real.pi := by
   intro i hi
   have h1 := h.decayY hK hB0 hJ3.le
   have h2 := h.antiX (Nat.zero_le i) hi J
   by_contra hcon
   push Not at hcon
   have h3 : Real.pi < u 0 J := by linarith
   have h4 : 0 < B * (J : ℝ) := by linarith [div_pos hm0 (by norm_num : (0 : ℝ) < 4)]
   nlinarith
  have hd : ∀ i, c i J - c i (J + 1) ≤ 16 * (B / m) := by
   intro i
   have h1 := log_diff_le (hDq0 i J) (Dq_mono (m := m) (B := B) (e := e) hB0.le (le_refl i) (Nat.le_succ J))
   have h2 : Dq m B e i (J + 1) - Dq m B e i J ≤ 2 * (B / m) := by
    have : Dq m B e i (J + 1) - Dq m B e i J = (B / m) * ((B * (J + 1)) / m + B * J / m) := by
     unfold Dq; push_cast; ring
    rw [this]
    have h3 : B * ((J : ℝ) + 1) / m ≤ 1 := by rw [div_le_one hm0]; exact hJ1
    have h4 : B * (J : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; linarith
    nlinarith
   have h5 : 1 / 16 ≤ Dq m B e i J := by
    have h6 : 1 / 4 ≤ B * (J : ℝ) / m := by rw [le_div_iff₀ hm0]; linarith
    have := pow_le_pow_left₀ (by norm_num) h6 2
    unfold Dq
    nlinarith [sq_nonneg ((i : ℝ) / m)]
   have h7 : (Dq m B e i (J + 1) - Dq m B e i J) / Dq m B e i J ≤ 32 * (B / m) := by
    rw [div_le_iff₀ (hDq0 i J)]; nlinarith
   show 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i J))
    - 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i (J + 1))) ≤ _
   linarith
  have h1 : ∑ i ∈ range m, om m i * (u i (J + 1) * c i J - u i J * c i (J + 1))
    ≤ ∑ i ∈ range m, 16 * Real.pi * (B / m) := by
   refine sum_le_sum fun i hi => ?_
   rw [mem_range] at hi
   have h2 := hu i hi.le
   have h3 := hd i
   have h4 := h.anti_y i J hJ3
   have h5 := hc0 i J hi.le (by omega)
   have h6 := hcanti i i J (J + 1) le_rfl (by omega)
   have h7 := h.nonneg i J
   have h8 : u i (J + 1) * c i J - u i J * c i (J + 1) ≤ Real.pi * (16 * (B / m)) := by
    calc _ ≤ u i J * (c i J - c i (J + 1)) := by nlinarith
     _ ≤ Real.pi * (16 * (B / m)) := mul_le_mul h2 h3 (by linarith) hpi.le
   have h9 := om_le m i; have h10 := om_pos m i
   have h11 : 0 ≤ Real.pi * (16 * (B / m)) := by positivity
   nlinarith
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  have h2 : (m : ℝ) * (16 * Real.pi * (B / m)) = 16 * Real.pi * B := by field_simp
  rw [h2] at h1
  rw [one_div, inv_mul_le_iff₀ hB0]
  nlinarith
 have hup : ∑ i ∈ range m, ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * (u i j * Lp m B c i j)
   ≤ c 0 0 * (Real.pi / 4) + 51 := by
  rw [hG]
  have := mul_nonpos_of_nonneg_of_nonpos hB0.le hS2
  linarith
 have hlow : u a b * (B * ∑ j ∈ range (b + 1), om m j * (c a j - c (a + 1) j)
    + 1 / B * ∑ i ∈ range (a + 1), om m i * (c i b - c i (b + 1)))
   ≤ ∑ i ∈ range m, ∑ j ∈ range (J + 1), om m i * om m j * (B / m ^ 2) * (u i j * Lp m B c i j) := by
  rw [← box_flux hB0 c ham (by omega), mul_sum]
  have hnn : ∀ i ∈ range m, ∀ j ∈ range (J + 1),
    0 ≤ om m i * om m j * (B / m ^ 2) * (u i j * Lp m B c i j) := by
   intro i hi j hj
   rw [mem_range] at hi hj
   have h3 := hsup i j hi (by omega)
   have h5 := om_pos m i; have h6 := om_pos m j; have h7 := h.nonneg i j
   positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : a + 1 ≤ m)) fun i hi _ =>
   sum_nonneg (hnn i hi))
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : b + 1 ≤ J + 1)) fun j hj _ =>
   hnn i (mem_range.2 (by omega)) j hj)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  have h3 := hsup i j (by omega) (by omega)
  have h5 := om_pos m i; have h6 := om_pos m j
  have h7 : u a b ≤ u i j := (h.antiX (by omega : i ≤ a) ham.le b).trans
   (h.antiY (by omega : j ≤ b) (by omega) i)
  have h8 : 0 ≤ om m i * om m j * (B / m ^ 2) * Lp m B c i j := by positivity
  nlinarith
 set X : ℝ := (a : ℝ) / m with hX
 set Y : ℝ := B * b / m with hY
 have hX1 : 99 / 100 * r ≤ X := by
  have : r * m / m ≤ (a + 1) / m := by gcongr
  rw [mul_div_assoc, div_self hm0.ne', mul_one, add_div] at this
  linarith
 have hY1 : 99 / 100 * r ≤ Y := by
  have : r * m / m ≤ (B * (b + 1)) / m := by gcongr
  rw [mul_div_assoc, div_self hm0.ne', mul_one, mul_add, add_div, mul_one] at this
  linarith
 have hX2 : ((a + 1 : ℕ) : ℝ) / m ≤ 101 / 100 * r := by
  push_cast
  have : (a : ℝ) / m ≤ r := by rw [div_le_iff₀ hm0]; exact ha1
  rw [add_div]; linarith
 have hY2 : B * ((b + 1 : ℕ) : ℝ) / m ≤ 101 / 100 * r := by
  push_cast
  have : B * (b : ℝ) / m ≤ r := by rw [div_le_iff₀ hm0]; exact hb1
  rw [mul_add, add_div, mul_one]; linarith
 set M := Dq m B e (a + 1) (b + 1) with hM
 have hM1 : M ≤ 21402 / 10000 * r ^ 2 := by
  have h1 := pow_le_pow_left₀ (by positivity) hX2 2
  have h2 := pow_le_pow_left₀ (by positivity) hY2 2
  rw [hM]; unfold Dq; rw [he]; nlinarith
 have hM0 : 0 < M := hDq0 _ _
 have hfl : 2 * (X * Y) / M ≤ B * ∑ j ∈ range (b + 1), om m j * (c a j - c (a + 1) j)
    + 1 / B * ∑ i ∈ range (a + 1), om m i * (c i b - c i (b + 1)) := by
  have h1 : (b : ℝ) * (a / m ^ 2 / M) ≤ ∑ j ∈ range (b + 1), om m j * (c a j - c (a + 1) j) := by
   calc (b : ℝ) * (a / m ^ 2 / M) ≤ (∑ j ∈ range (b + 1), om m j) * (a / m ^ 2 / M) :=
      mul_le_mul_of_nonneg_right (sum_om_ge b (by omega)) (by positivity)
    _ = ∑ j ∈ range (b + 1), om m j * (a / m ^ 2 / M) := by rw [sum_mul]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (om_pos m j).le
      rw [mem_range] at hj
      have h2 := log_diff_ge (hDq0 a j) (Dq_mono (m := m) (B := B) (e := e) hB0.le (Nat.le_succ a) (le_refl j))
       (Dq_mono (m := m) (B := B) (e := e) hB0.le (le_refl (a + 1)) (by omega : j ≤ b + 1))
      have h3 : 2 * ((a : ℝ) / m ^ 2) ≤ Dq m B e (a + 1) j - Dq m B e a j := by
       have : Dq m B e (a + 1) j - Dq m B e a j = 2 * ((a : ℝ) / m ^ 2) + (1 / m) ^ 2 := by
        unfold Dq; push_cast; field_simp; ring
       rw [this]; nlinarith [sq_nonneg (1 / (m : ℝ))]
      have h4 : 2 * ((a : ℝ) / m ^ 2) / M ≤ (Dq m B e (a + 1) j - Dq m B e a j) / M := by gcongr
      show _ ≤ 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e a j))
       - 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e (a + 1) j))
      rw [mul_div_assoc] at h4
      have h2' : (Dq m B e (a + 1) j - Dq m B e a j) / M ≤ _ := h2
      linarith
  have h1' : (a : ℝ) * (b * (B / m) ^ 2 / M) ≤ ∑ i ∈ range (a + 1), om m i * (c i b - c i (b + 1)) := by
   calc (a : ℝ) * (b * (B / m) ^ 2 / M) ≤ (∑ j ∈ range (a + 1), om m j) * (b * (B / m) ^ 2 / M) :=
      mul_le_mul_of_nonneg_right (sum_om_ge a (by omega)) (by positivity)
    _ = ∑ j ∈ range (a + 1), om m j * (b * (B / m) ^ 2 / M) := by rw [sum_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (om_pos m i).le
      rw [mem_range] at hi
      have h2 := log_diff_ge (hDq0 i b) (Dq_mono (m := m) (B := B) (e := e) hB0.le (le_refl i) (Nat.le_succ b))
       (Dq_mono (m := m) (B := B) (e := e) hB0.le (by omega : i ≤ a + 1) (le_refl (b + 1)))
      have h3 : 2 * ((b : ℝ) * (B / m) ^ 2) ≤ Dq m B e i (b + 1) - Dq m B e i b := by
       have : Dq m B e i (b + 1) - Dq m B e i b = 2 * ((b : ℝ) * (B / m) ^ 2) + (B / m) ^ 2 := by
        unfold Dq; push_cast; field_simp; ring
       rw [this]; nlinarith [sq_nonneg (B / (m : ℝ))]
      have h4 : 2 * ((b : ℝ) * (B / m) ^ 2) / M ≤ (Dq m B e i (b + 1) - Dq m B e i b) / M := by gcongr
      show _ ≤ 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i b))
       - 1 / 2 * (Real.log (2 + e) - Real.log (Dq m B e i (b + 1)))
      rw [mul_div_assoc] at h4
      have h2' : (Dq m B e i (b + 1) - Dq m B e i b) / M ≤ _ := h2
      linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hB0.le
  have h6 := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 1 / B)
  have h7 : 2 * (X * Y) / M = B * ((b : ℝ) * (a / m ^ 2 / M)) + 1 / B * ((a : ℝ) * (b * (B / m) ^ 2 / M)) := by
   rw [hX, hY]; field_simp; ring
  rw [h7]; linarith
 have hratio : 9 / 10 ≤ 2 * (X * Y) / M := by
  rw [le_div_iff₀ hM0]
  have : (99 / 100 * r) * (99 / 100 * r) ≤ X * Y := mul_le_mul hX1 hY1 (by positivity) (by positivity)
  nlinarith
 have hratio2 : 9158 / 10000 ≤ 2 * (X * Y) / M := by
  rw [le_div_iff₀ hM0]
  have : (99 / 100 * r) * (99 / 100 * r) ≤ X * Y := mul_le_mul hX1 hY1 (by positivity) (by positivity)
  nlinarith
 have hfin : u a b * (9158 / 10000) ≤ c 0 0 * (Real.pi / 4) + 51 := by
  have h1 := mul_le_mul_of_nonneg_left (hratio2.trans hfl) (h.nonneg a b)
  linarith
 have hlogr : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
 have hc4 : c 0 0 * (Real.pi / 4) ≤ (Real.log (1 / r) + 15) * (315 / 400) := by
  have h1 := hc0 0 0 (by omega) (by omega)
  exact mul_le_mul hcm (by linarith) (by positivity) (by linarith)
 nlinarith
end est
end
noncomputable section
open Topology Finset
section est
variable {m : ℕ} {K B lam : ℝ} {u : ℕ → ℕ → ℝ}
theorem DiscSol.logbd_mid (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) {i j : ℕ}
  (hi : i ≤ m) (hj : B * j ≤ m) (h1 : 200 * B ≤ max (i : ℝ) (B * j)) (h2 : max (i : ℝ) (B * j) ≤ m / 2) :
  u i j ≤ 9 / 10 * Real.log (m / max (i : ℝ) (B * j)) + 73 := by
 have hpi := Real.pi_pos
 have hpi2 := Real.pi_lt_d2
 have hB0 : 0 < B := by linarith
 set ρ := max (i : ℝ) (B * j) with hρ
 have hρ0 : 0 < ρ := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hjm : j ≤ m := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (j : ℝ) ≤ m := by nlinarith
  exact_mod_cast this
 have hrm : ρ / (2 * m) * m = ρ / 2 := by field_simp
 obtain ⟨a, b, ham, hbm, ha, hb, hu⟩ := h.logbd_core hK hB (r := ρ / (2 * m)) (by rw [hrm]; linarith)
  (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity)
 rw [hrm] at ha hb
 have hlog : Real.log (1 / (ρ / (2 * m))) ≤ Real.log (m / ρ) + 1 := by
  have : 1 / (ρ / (2 * m)) = 2 * (m / ρ) := by field_simp
  rw [this, Real.log_mul (by norm_num) (by positivity)]
  have := Real.log_two_lt_d9; linarith
 have key : u i j ≤ u a b + 2 := by
  rcases le_total (B * (j : ℝ)) i with hc | hc
  ·have hρi : ρ = i := max_eq_left hc
   have hai : a < i := by
    have : (a : ℝ) < i := by rw [hρi] at ha hρ0; linarith
    exact_mod_cast this
   have h3 := h.oscX hK hB0 hai hi hbm.le
   have h4 := h.antiY (Nat.zero_le j) hjm i
   rw [hρi] at ha hb hρ0
   have h5 : (i : ℝ) / 2 ≤ i - a := by linarith
   have h6 : Real.pi / 4 * B * b ≤ ((i : ℝ) - a) * 1 := by nlinarith
   have h7 : ((i : ℝ) - a) * u i 0 ≤ ((i : ℝ) - a) * (u a b + 1) := by linarith
   have h8 := le_of_mul_le_mul_left h7 (by linarith)
   linarith
  ·have hρj : ρ = B * j := max_eq_right hc
   rw [hρj] at ha hb hρ0
   have hbj : b < j := by
    have : B * (b : ℝ) < B * j := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left this hB0.le
   have h3 := h.oscY hK hB0 hbj hjm ham.le
   have h4 := h.antiX (Nat.zero_le i) hi j
   have h5 : B * (j : ℝ) / 2 ≤ B * (j - b) := by linarith
   have h6 : Real.pi / 2 * a ≤ B * (j - b) * 2 := by nlinarith
   have h7 : (B * ((j : ℝ) - b)) * u 0 j ≤ (B * ((j : ℝ) - b)) * (u a b + 2) := by linarith
   have h8 := le_of_mul_le_mul_left h7 (by linarith)
   linarith
 linarith
theorem DiscSol.logbd (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) (hm : 1000 * B ≤ m) {i j : ℕ}
  (hi : i ≤ m) (hj : B * j ≤ m) :
  u i j ≤ 9 / 10 * Real.log (m / max (max (i : ℝ) (B * j)) B) + 400 := by
 have hpi := Real.pi_pos
 have hpi2 := Real.pi_lt_d2
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hjm : j ≤ m := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (j : ℝ) ≤ m := by nlinarith
  exact_mod_cast this
 have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
 set ρ := max (i : ℝ) (B * j) with hρ
 have hρm : ρ ≤ m := max_le hi' hj
 rcases lt_or_ge ρ (200 * B) with h1 | h1
 ·
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 200 * B ≤ N ∧ (N : ℝ) ≤ 201 * B :=
   ⟨⌈200 * B⌉₊, Nat.le_ceil _, by have := Nat.ceil_lt_add_one (a := 200 * B) (by positivity); linarith⟩
  have hNm : N ≤ m := by
   have : (N : ℝ) ≤ m := by linarith
   exact_mod_cast this
  have e : max (N : ℝ) (B * ((0 : ℕ) : ℝ)) = N := by
   rw [Nat.cast_zero, mul_zero]; exact max_eq_left (Nat.cast_nonneg N)
  have h2 := h.logbd_mid hK hB (i := N) (j := 0) hNm (by simp) (by rw [e]; exact hN1)
   (by rw [e]; linarith)
  rw [e] at h2
  have h3 := h.stepX hK hB0 N hNm
  have h4 : u 0 0 - u N 0 ≤ 317 := by
   by_contra hc
   push Not at hc
   nlinarith
  have h5 := (h.antiX (Nat.zero_le i) hi j).trans (h.antiY (Nat.zero_le j) hjm 0)
  have h6 : Real.log (m / N) ≤ Real.log (m / max ρ B) := by
   have h7 : max ρ B ≤ N := max_le (by linarith) (by linarith)
   have h8 : 0 < max ρ B := lt_max_of_lt_right hB0
   exact Real.log_le_log (div_pos hm0 (by linarith)) (div_le_div_of_nonneg_left hm0.le h8 h7)
  linarith
 ·have e : max ρ B = ρ := max_eq_left (by linarith)
  rw [e]
  rcases le_or_gt ρ (m / 2) with h2 | h2
  ·have := h.logbd_mid hK hB hi hj h1 h2
   linarith
  ·have hl : 0 ≤ Real.log (m / ρ) := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
   have h5 : u i j ≤ 5 := by
    rcases le_total (B * (j : ℝ)) i with hc | hc
    ·have hρi : ρ = i := max_eq_left hc
     rw [hρi] at h2
     have h3 := h.decayX hK hB (by linarith) hi
     have h4 := h.antiY (Nat.zero_le j) hjm i
     by_contra hcon
     push Not at hcon
     nlinarith
    ·have hρj : ρ = B * j := max_eq_right hc
     rw [hρj] at h2
     have h3 := h.decayY hK hB0 hjm
     have h4 := h.antiX (Nat.zero_le i) hi j
     by_contra hcon
     push Not at hcon
     nlinarith
   linarith
theorem DiscSol.far (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 0 < B) {i j : ℕ}
  (hi : i ≤ m) (hj : j ≤ m) (hj' : m ≤ B * j) (hm0 : 1 ≤ m) : u i j ≤ 1 := by
 have h3 := h.decayY hK hB hj
 have h4 := h.antiX (Nat.zero_le i) hi j
 have hpi2 := Real.pi_lt_d2
 have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
 by_contra hcon
 push Not at hcon
 nlinarith
theorem DiscSol.le_K (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) (hm : 1000 * B ≤ m) {i j : ℕ}
  (hi : i ≤ m) (hj : j ≤ m) : u i j ≤ 9 / 10 * Real.log m + 400 := by
 have hB0 : 0 < B := by linarith
 have hm0 : (1 : ℝ) ≤ m := by linarith
 have hl := Real.log_nonneg hm0
 rcases le_total (B * (j : ℝ)) m with hc | hc
 ·refine (h.logbd hK hB hm hi hc).trans ?_
  have h8 : 1 ≤ max (max (i : ℝ) (B * j)) B := le_max_of_le_right hB
  have : Real.log (m / max (max (i : ℝ) (B * j)) B) ≤ Real.log m :=
   Real.log_le_log (by positivity) (div_le_self (by linarith) h8)
  linarith
 ·have := h.far hK hB0 hi hj hc (by exact_mod_cast hm0)
  linarith
theorem sinh_le_exp {x : ℝ} : Real.sinh x / 2 ≤ Real.exp x := by
 rw [Real.sinh_eq]
 have := Real.exp_pos x; have := Real.exp_pos (-x)
 linarith
theorem sinh_lin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sinh (2 * x) / 2 ≤ Real.exp 2 * x := by
 rw [Real.sinh_eq]
 have h2 := Real.exp_pos (2 * x)
 have h3 := Real.add_one_le_exp (-(4 * x))
 have h4 : Real.exp (-(2 * x)) = Real.exp (2 * x) * Real.exp (-(4 * x)) := by
  rw [← Real.exp_add]; congr 1; ring
 have h5 : Real.exp (2 * x) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
 rw [h4]
 have h6 : Real.exp (2 * x) * (-(4 * x) + 1) ≤ Real.exp (2 * x) * Real.exp (-(4 * x)) :=
  mul_le_mul_of_nonneg_left h3 h2.le
 nlinarith
theorem sum_pow_le (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-(9 / 10) : ℝ) ≤ 10 * (n : ℝ) ^ (1 / 10 : ℝ) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 10 : ℝ) * (1 - 1 / 10 * (1 / ((n : ℝ) + 1))) := by
   have h2 := rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := 1 / 10)
    (by rw [neg_le_neg_iff, div_le_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (by norm_num)
   have h3 : (n : ℝ) = ((n : ℝ) + 1) * (1 + -(1 / ((n : ℝ) + 1))) := by field_simp; ring
   have h4 : 0 ≤ 1 + -(1 / ((n : ℝ) + 1)) := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
   calc (n : ℝ) ^ (1 / 10 : ℝ) = (((n : ℝ) + 1) * (1 + -(1 / ((n : ℝ) + 1)))) ^ (1 / 10 : ℝ) := by rw [← h3]
    _ = ((n : ℝ) + 1) ^ (1 / 10 : ℝ) * (1 + -(1 / ((n : ℝ) + 1))) ^ (1 / 10 : ℝ) :=
      Real.mul_rpow hn.le h4
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)
  have h5 : ((n : ℝ) + 1) ^ (-(9 / 10) : ℝ) = ((n : ℝ) + 1) ^ (1 / 10 : ℝ) * (1 / ((n : ℝ) + 1)) := by
   rw [one_div ((n : ℝ) + 1), ← Real.rpow_neg_one, ← Real.rpow_add hn]; norm_num
  push_cast
  rw [h5]; nlinarith
theorem DiscSol.gK_le (h : DiscSol m K B lam u) (hK : K = 9 / 10 * Real.log m + 400) (hB : 1 ≤ B)
  (hm : 1000 * B ≤ m) {i j : ℕ} (hi : i ≤ m) (hj : B * j ≤ m) :
  gK K (u i j) ≤ Real.exp 800 * ((2 * m : ℝ) ^ (9 / 10 : ℝ) * ((i : ℝ) + 1) ^ (-(9 / 10) : ℝ)
   * ((2 * m / B : ℝ) ^ (9 / 10 : ℝ) * ((j : ℝ) + 1) ^ (-(9 / 10) : ℝ))) := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hK0 : 0 ≤ K := by rw [hK]; have := Real.log_nonneg (x := m) (by linarith); linarith
 have hjm : j ≤ m := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (j : ℝ) ≤ m := by nlinarith
  exact_mod_cast this
 set ρ := max (max (i : ℝ) (B * j)) B with hρ
 have hρ0 : 0 < ρ := lt_max_of_lt_right hB0
 have h1 := h.logbd hK0 hB hm hi hj
 rw [gK_eq (by rw [hK]; exact h.le_K hK0 hB hm hi hjm)]
 have hq : 0 < (m : ℝ) / ρ := by positivity
 have h2 : Real.sinh (2 * u i j) / 2 ≤ Real.exp 800 * (((m : ℝ) / ρ) ^ (9 / 10 : ℝ) * ((m : ℝ) / ρ) ^ (9 / 10 : ℝ)) := by
  refine sinh_le_exp.trans ?_
  rw [Real.rpow_def_of_pos hq, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)
 refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
 have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
 have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
 have hρB : B ≤ ρ := le_max_right _ _
 have h3 : ((m : ℝ) / ρ) ^ (9 / 10 : ℝ) ≤ (2 * m : ℝ) ^ (9 / 10 : ℝ) * ((i : ℝ) + 1) ^ (-(9 / 10) : ℝ) := by
  rw [Real.rpow_neg hi0.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hi0.le]
  refine Real.rpow_le_rpow hq.le ?_ (by norm_num)
  rw [div_le_div_iff₀ hρ0 hi0]
  have : (i : ℝ) ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  nlinarith
 have h4 : ((m : ℝ) / ρ) ^ (9 / 10 : ℝ) ≤ (2 * m / B : ℝ) ^ (9 / 10 : ℝ) * ((j : ℝ) + 1) ^ (-(9 / 10) : ℝ) := by
  rw [Real.rpow_neg hj0.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hj0.le]
  refine Real.rpow_le_rpow hq.le ?_ (by norm_num)
  rw [div_div, div_le_div_iff₀ hρ0 (by positivity)]
  have : B * (j : ℝ) ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  nlinarith
 exact mul_le_mul h3 h4 (by positivity) (by positivity)
theorem DiscSol.massb_pow (h : DiscSol m K B lam u) (hK : K = 9 / 10 * Real.log m + 400) (hB : 1 ≤ B)
  (hm : 1000 * B ≤ m) {I J : ℕ} (hI : I ≤ m) (hJ : B * J ≤ m) :
  massb m K B u I J ≤ 400 * Real.exp 800 * ((((I : ℝ) + 1) / m) ^ (1 / 10 : ℝ)
   * ((B * ((J : ℝ) + 1)) / m) ^ (1 / 10 : ℝ)) := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hK0 : 0 ≤ K := by rw [hK]; have := Real.log_nonneg (x := m) (by linarith); linarith
 set P := (2 * m : ℝ) ^ (9 / 10 : ℝ) with hP
 set Q := (2 * m / B : ℝ) ^ (9 / 10 : ℝ) with hQ
 have hP0 : 0 ≤ P := by positivity
 have hQ0 : 0 ≤ Q := by positivity
 have h1 : massb m K B u I J ≤ ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1),
   (B / m ^ 2 * Real.exp 800 * P * Q) * (((i : ℝ) + 1) ^ (-(9 / 10) : ℝ) * ((j : ℝ) + 1) ^ (-(9 / 10) : ℝ)) := by
  unfold massb
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [mem_range] at hi hj
  have hj2 : B * (j : ℝ) ≤ m := by
   have : (j : ℝ) ≤ J := by exact_mod_cast (by omega : j ≤ J)
   nlinarith
  have h2 := h.gK_le hK hB hm (by omega : i ≤ m) hj2
  have h3 := gK_nonneg hK0 (h.nonneg i j)
  have h4 : om m i * om m j ≤ 1 := by
   have := om_pos m i; have := om_le m i; have := om_pos m j; have := om_le m j; nlinarith
  have h5 : 0 ≤ om m i * om m j := (mul_pos (om_pos m i) (om_pos m j)).le
  calc om m i * om m j * (B / m ^ 2) * gK K (u i j) ≤ 1 * (B / m ^ 2) * gK K (u i j) := by gcongr
   _ ≤ 1 * (B / m ^ 2) * _ := mul_le_mul_of_nonneg_left h2 (by positivity)
   _ = _ := by ring
 refine h1.trans ?_
 simp_rw [← mul_sum]
 rw [← sum_mul]
 have h2 := sum_pow_le (I + 1)
 have h3 := sum_pow_le (J + 1)
 have h4 : (∑ i ∈ range (I + 1), ((i : ℝ) + 1) ^ (-(9 / 10) : ℝ)) * ∑ j ∈ range (J + 1), ((j : ℝ) + 1) ^ (-(9 / 10) : ℝ)
   ≤ (10 * ((I + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ)) * (10 * ((J + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ)) :=
  mul_le_mul h2 h3 (sum_nonneg fun i _ => by positivity) (by positivity)
 refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
 push_cast
 have hI0 : (0 : ℝ) < (I : ℝ) + 1 := by positivity
 have hJ0 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
 have e1 : ((I : ℝ) + 1) ^ (1 / 10 : ℝ) = (((I : ℝ) + 1) / m) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) := by
  rw [← Real.mul_rpow (by positivity) hm0.le, div_mul_cancel₀ _ hm0.ne']
 have e2 : ((J : ℝ) + 1) ^ (1 / 10 : ℝ) = ((B * ((J : ℝ) + 1)) / m) ^ (1 / 10 : ℝ) * ((m : ℝ) / B) ^ (1 / 10 : ℝ) := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
 have e3 : P * (m : ℝ) ^ (1 / 10 : ℝ) ≤ 2 * m := by
  calc P * (m : ℝ) ^ (1 / 10 : ℝ) ≤ P * (2 * m : ℝ) ^ (1 / 10 : ℝ) :=
     mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0.le (by linarith) (by norm_num)) hP0
   _ = 2 * m := by rw [hP, ← Real.rpow_add (by positivity)]; norm_num
 have e4 : Q * ((m : ℝ) / B) ^ (1 / 10 : ℝ) ≤ 2 * m / B := by
  calc Q * ((m : ℝ) / B) ^ (1 / 10 : ℝ) ≤ Q * (2 * m / B : ℝ) ^ (1 / 10 : ℝ) :=
     mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hB0.le) (by norm_num)) hQ0
   _ = 2 * m / B := by rw [hQ, ← Real.rpow_add (by positivity)]; norm_num
 rw [e1, e2]
 set a := (((I : ℝ) + 1) / m) ^ (1 / 10 : ℝ)
 set b := ((B * ((J : ℝ) + 1)) / m) ^ (1 / 10 : ℝ)
 set p := (m : ℝ) ^ (1 / 10 : ℝ)
 set q := ((m : ℝ) / B) ^ (1 / 10 : ℝ)
 have ha : 0 ≤ a := by positivity
 have hb : 0 ≤ b := by positivity
 have hp : 0 ≤ p := by positivity
 have hq : 0 ≤ q := by positivity
 have h5 : (P * p) * (Q * q) ≤ (2 * m) * (2 * m / B) := mul_le_mul e3 e4 (by positivity) (by positivity)
 calc _ = (B / m ^ 2 * Real.exp 800 * 100 * (a * b)) * ((P * p) * (Q * q)) := by ring
  _ ≤ (B / m ^ 2 * Real.exp 800 * 100 * (a * b)) * ((2 * m) * (2 * m / B)) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  _ = _ := by field_simp; ring
def C0 : ℝ := 800 * Real.exp 800 + Real.exp 2
theorem C0_pos : 0 < C0 := by unfold C0; positivity
theorem DiscSol.mass_le (h : DiscSol m K B lam u) (hK : K = 9 / 10 * Real.log m + 400) (hB : 1 ≤ B)
  (hm : 1000 * B ≤ m) : mass m K B u ≤ C0 := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hmn : 0 < m := by exact_mod_cast hm0
 have hK0 : 0 ≤ K := by rw [hK]; have := Real.log_nonneg (x := m) (by linarith); linarith
 have hpi := Real.pi_pos
 have hpi2 := Real.pi_lt_d2
 set J := ⌊(m : ℝ) / B⌋₊ with hJ
 have h1 : (J : ℝ) ≤ m / B := Nat.floor_le (by positivity)
 have h2 : (m : ℝ) / B < J + 1 := Nat.lt_floor_add_one _
 have h1' : B * (J : ℝ) ≤ m := by rw [le_div_iff₀ hB0] at h1; linarith
 have h2' : (m : ℝ) < B * (J + 1) := by rw [div_lt_iff₀ hB0] at h2; linarith
 have hJm : J ≤ m := by
  have : (J : ℝ) ≤ m := by nlinarith [Nat.cast_nonneg (α := ℝ) J]
  exact_mod_cast this
 have e1 : mass m K B u ≤ massb m K B u (m - 1) J
   + ∑ i ∈ range m, ∑ j ∈ range (m + 1), om m i * om m j * (B / m ^ 2) * (Real.exp 2 * u i j) := by
  unfold mass massb
  rw [Nat.sub_add_cancel hmn, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [← sum_range_add_sum_Ico _ (by omega : J + 1 ≤ m + 1)]
  refine add_le_add le_rfl ?_
  have hnn : ∀ j ∈ range (m + 1), 0 ≤ om m i * om m j * (B / m ^ 2) * (Real.exp 2 * u i j) := by
   intro j _
   have := om_pos m i; have := om_pos m j; have := h.nonneg i j; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico (J + 1) (m + 1)) ?_ fun j hj _ => hnn j hj)
  ·refine sum_le_sum fun j hj => ?_
   rw [mem_Ico] at hj
   have h3 : (m : ℝ) ≤ B * j := by
    have : (J : ℝ) + 1 ≤ j := by exact_mod_cast hj.1
    nlinarith
   have h4 := h.far hK0 hB0 hi.le (by omega : j ≤ m) h3 hmn
   have h5 : gK K (u i j) ≤ Real.exp 2 * u i j := by
    rw [gK_eq (by rw [hK]; have := Real.log_nonneg (x := m) (by linarith); linarith)]
    exact sinh_lin (h.nonneg i j) h4
   have := om_pos m i; have := om_pos m j
   exact mul_le_mul_of_nonneg_left h5 (by positivity)
  ·intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
 have e2 : ∑ i ∈ range m, ∑ j ∈ range (m + 1), om m i * om m j * (B / m ^ 2) * (Real.exp 2 * u i j) ≤ Real.exp 2 := by
  calc _ = ∑ i ∈ range m, (Real.exp 2 / m ^ 2) * (om m i * (B * colS m u i)) := by
        refine sum_congr rfl fun i _ => ?_
        unfold colS; simp_rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
   _ ≤ ∑ i ∈ range m, (Real.exp 2 / m ^ 2) * (om m i * (Real.pi / 4 * (m - i))) := by
     refine sum_le_sum fun i hi => ?_
     have h3 := h.colS_le hK0 hB0 (mem_range.1 hi).le
     have := om_pos m i
     gcongr
   _ = Real.exp 2 * (Real.pi / 8) := by
     have : ∀ i ∈ range m, (Real.exp 2 / m ^ 2) * (om m i * (Real.pi / 4 * (m - i)))
       = Real.exp 2 / m ^ 2 * (Real.pi / 4) * (om m i * ((m : ℝ) - i)) := fun i _ => by ring
     rw [sum_congr rfl this, ← mul_sum, sum_om_lin]; field_simp; ring
   _ ≤ _ := by have := Real.exp_pos 2; nlinarith
 have e3 := h.massb_pow hK hB hm (I := m - 1) (J := J) (by omega) h1'
 have e4 : (((m - 1 : ℕ) : ℝ) + 1) / m = 1 := by
  rw [Nat.cast_sub hmn]; push_cast; field_simp; ring
 have e5 : ((B * ((J : ℝ) + 1)) / m) ^ (1 / 10 : ℝ) ≤ 2 := by
  have h3 : (B * ((J : ℝ) + 1)) / m ≤ 2 := by rw [div_le_iff₀ hm0]; linarith
  calc _ ≤ (2 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
   _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
   _ = 2 := by norm_num
 rw [e4, Real.one_rpow, one_mul] at e3
 have e6 : 400 * Real.exp 800 * ((B * ((J : ℝ) + 1)) / m) ^ (1 / 10 : ℝ) ≤ 400 * Real.exp 800 * 2 :=
  mul_le_mul_of_nonneg_left e5 (by positivity)
 unfold C0
 linarith
theorem DiscSol.lam_ge (h : DiscSol m K B lam u) (hK : K = 9 / 10 * Real.log m + 400) (hB : 1 ≤ B)
  (hm : 1000 * B ≤ m) : Real.pi / 12 / C0 ≤ lam := by
 rw [div_le_iff₀ C0_pos, ← h.mass_eq]
 exact mul_le_mul_of_nonneg_left (h.mass_le hK hB hm) h.lam_pos.le
theorem DiscSol.low0 (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) (hm : 1000 * B ≤ m) :
  Real.exp (-(Real.pi * B)) * (Real.pi / (24 * B)) ≤ u 0 m := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hmn : 0 < m := by exact_mod_cast hm0
 have hpi := Real.pi_pos
 have hpi2 := Real.pi_lt_d2
 set θ : ℝ := Real.pi / (2 * m) with hθ
 set φ : ℕ → ℝ := fun i => Real.cos (θ * i) with hφ
 have hφm : φ m = 0 := by
  show Real.cos (θ * m) = 0
  have : θ * m = Real.pi / 2 := by rw [hθ]; field_simp
  rw [this, Real.cos_pi_div_two]
 have hφ1 : ∀ i, φ i ≤ 1 := fun i => Real.cos_le_one _
 have hφl : ∀ i : ℕ, i ≤ m → 1 - (i : ℝ) / m ≤ φ i := by
  intro i hi
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
  have h1 : θ * i ≤ Real.pi / 2 := by
   rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 := Real.mul_le_sin (x := Real.pi / 2 - θ * i) (by linarith)
   (by have : 0 ≤ θ * i := by positivity
       linarith)
  rw [Real.sin_pi_div_two_sub] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [hθ]; field_simp
 have hφ0 : ∀ i : ℕ, i ≤ m → 0 ≤ φ i := by
  intro i hi
  refine le_trans ?_ (hφl i hi)
  have : (i : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hi
  linarith
 have hφe : ∀ i : ℕ, 2 * φ i - φ (dn i) - φ (i + 1) = 2 * (1 - Real.cos θ) * φ i := by
  intro i
  have h1 : φ (dn i) = Real.cos (θ * i - θ) := by
   rcases Nat.eq_zero_or_pos i with h0 | h0
   ·subst h0; show Real.cos (θ * ((dn 0 : ℕ) : ℝ)) = _
    rw [dn_zero]; simp [Real.cos_neg]
   ·show Real.cos (θ * ((dn i : ℕ) : ℝ)) = _
    unfold dn; rw [if_neg (by omega), Nat.cast_sub h0]; congr 1; push_cast; ring
  have h2 : φ (i + 1) = Real.cos (θ * i + θ) := by
   show Real.cos (θ * ((i + 1 : ℕ) : ℝ)) = _
   congr 1; push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  show 2 * Real.cos (θ * i) - _ - _ = 2 * (1 - Real.cos θ) * Real.cos (θ * i)
  ring
 set Q : ℕ → ℝ := fun j => ∑ i ∈ range m, om m i * (φ i * u i j) with hQ
 have hQ0 : ∀ j, 0 ≤ Q j := fun j => sum_nonneg fun i hi =>
  mul_nonneg (om_pos m i).le (mul_nonneg (hφ0 i (mem_range.1 hi).le) (h.nonneg i j))
 set s : ℝ := Real.pi * B / (2 * m) with hs
 have hs0 : 0 ≤ s := by positivity
 have hs1 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ (by positivity)]; nlinarith
 have hQeq : ∀ j, j ≤ m → Q (dn j) + Q (up m j) ≤ (2 + s ^ 2) * Q j := by
  intro j hj
  have h1 : 0 ≤ ∑ i ∈ range m, om m i * (φ i * Lp m B u i j) := sum_nonneg fun i hi =>
   mul_nonneg (om_pos m i).le (mul_nonneg (hφ0 i (mem_range.1 hi).le)
    (h.Lp_nonneg hK hB0 (mem_range.1 hi) hj))
  have h2 := green1 (m := m) φ (fun i => u i j) (m - 1) (by omega)
  rw [Nat.sub_add_cancel hmn, hφm, h.zero j] at h2
  simp_rw [hφe] at h2
  have h3 : ∑ i ∈ range m, om m i * (φ i * Lp m B u i j)
    = (m : ℝ) ^ 2 * ∑ i ∈ range m, om m i * (φ i * (2 * u i j - u (dn i) j - u (i + 1) j))
     + (m / B) ^ 2 * (2 * Q j - Q (dn j) - Q (up m j)) := by
   rw [hQ]; unfold Lp
   simp only [mul_sum]
   rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
   refine sum_congr rfl fun i _ => by ring
  have h4 : ∑ i ∈ range m, om m i * (u i j * (2 * (1 - Real.cos θ) * φ i)) = 2 * (1 - Real.cos θ) * Q j := by
   rw [hQ]; simp only [mul_sum]; refine sum_congr rfl fun i _ => by ring
  rw [h3, h2, h4] at h1
  have h5 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h6 : (m : ℝ) ^ 2 * (2 * (1 - Real.cos θ) * Q j) ≤ (m : ℝ) ^ 2 * (θ ^ 2 * Q j) := by
   refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (hQ0 j)) (by positivity)
  have h7 : (m : ℝ) ^ 2 * (θ ^ 2 * Q j) = (m / B) ^ 2 * (s ^ 2 * Q j) := by
   rw [hθ, hs]; field_simp
  have h8 : 0 ≤ ((m : ℝ) / B) ^ 2 * (s ^ 2 * Q j + (2 * Q j - Q (dn j) - Q (up m j))) := by
   rw [mul_add, ← h7]; linarith
  have h9 := nonneg_of_mul_nonneg_right h8 (by positivity)
  linarith
 have hstep : ∀ k, k < m → (1 - s) * Q (m - 1 - k) ≤ Q (m - 1 - k + 1) := by
  intro k
  induction k with
  | zero =>
   intro _
   have h1 := hQeq m le_rfl
   have e : dn m = m - 1 := by unfold dn; rw [if_neg (by omega)]
   rw [e, up_self] at h1
   have e2 : m - 1 - 0 = m - 1 := by omega
   have e3 : m - 1 + 1 = m := by omega
   rw [e2, e3]
   have := hQ0 m; have := hQ0 (m - 1)
   have h2 : Q (m - 1) ≤ (1 + s ^ 2 / 2) * Q m := by linarith
   calc (1 - s) * Q (m - 1) ≤ (1 - s) * ((1 + s ^ 2 / 2) * Q m) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = ((1 - s) * (1 + s ^ 2 / 2)) * Q m := by ring
    _ ≤ 1 * Q m := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hs0 hs0, mul_nonneg hs0 (mul_nonneg hs0 hs0)]) (hQ0 m)
    _ = _ := one_mul _
  | succ k ih =>
   intro hk
   have h0 := ih (by omega)
   set j := m - 1 - k with hj
   have e1 : m - 1 - (k + 1) = j - 1 := by omega
   have e2 : j - 1 + 1 = j := by omega
   rw [e1, e2]
   have h1 := hQeq j (by omega)
   have e : dn j = j - 1 := by unfold dn; rw [if_neg (by omega)]
   rw [e, up_lt (by omega)] at h1
   have h2 : Q (j - 1) ≤ (1 + s + s ^ 2) * Q j := by linarith
   calc (1 - s) * Q (j - 1) ≤ (1 - s) * ((1 + s + s ^ 2) * Q j) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = ((1 - s) * (1 + s + s ^ 2)) * Q j := by ring
    _ ≤ 1 * Q j := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hs0 (mul_nonneg hs0 hs0)]) (hQ0 j)
    _ = _ := one_mul _
 have hpow : ∀ j, j ≤ m → (1 - s) ^ j * Q 0 ≤ Q j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
   intro hj
   have h1 := hstep (m - 1 - j) (by omega)
   have e1 : m - 1 - (m - 1 - j) = j := by omega
   rw [e1] at h1
   have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ 1 - s)
   calc (1 - s) ^ (j + 1) * Q 0 = (1 - s) * ((1 - s) ^ j * Q 0) := by ring
    _ ≤ _ := h2.trans h1
 have hexp : Real.exp (-(Real.pi * B)) ≤ (1 - s) ^ m := by
  have h1 : Real.exp (-(2 * s)) ≤ 1 - s := by
   have h2 := Real.add_one_le_exp (2 * s)
   have h3 : 0 < Real.exp (-(2 * s)) := Real.exp_pos _
   have h4 : Real.exp (-(2 * s)) * Real.exp (2 * s) = 1 := by rw [← Real.exp_add]; simp
   have h5 : Real.exp (-(2 * s)) * (2 * s + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 h3.le
    rwa [h4] at this
   have h6 : 1 ≤ (1 - s) * (2 * s + 1) := by nlinarith
   by_contra hc
   push Not at hc
   nlinarith
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 m
  refine le_trans (le_of_eq ?_) h2
  rw [← Real.exp_nat_mul]; congr 1; rw [hs]; field_simp
 have hQlow : Real.pi / (24 * B) * m ≤ Q 0 := by
  have hu0 : ∀ i, i ≤ m → Real.pi / (6 * B) * (1 - (i : ℝ) / m) ≤ u i 0 := by
   intro i hi
   have h1 := h.le_colS hK hB0 hi
   have h2 : colS m u i ≤ m * u i 0 := by
    calc colS m u i ≤ ∑ j ∈ range (m + 1), om m j * u i 0 := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (om_pos m j).le
          exact h.antiY (Nat.zero_le j) (by have := mem_range.1 hj; omega) i
     _ = _ := by rw [← sum_mul, sum_om_full hmn]
   have h3 : Real.pi / 6 * (m - i) ≤ B * (m * u i 0) := h1.trans (mul_le_mul_of_nonneg_left h2 hB0.le)
   have h4 : Real.pi / (6 * B) * (1 - (i : ℝ) / m) = Real.pi / 6 * (m - i) / (B * m) := by field_simp
   rw [h4, div_le_iff₀ (by positivity)]; linarith
  calc Real.pi / (24 * B) * m ≤ ∑ i ∈ range m, om m i * (Real.pi / (6 * B) * ((1 - (i : ℝ) / m) - 1 / 4)) := by
        have : ∀ i ∈ range m, om m i * (Real.pi / (6 * B) * ((1 - (i : ℝ) / m) - 1 / 4))
          = Real.pi / (6 * B) * (1 / m * (om m i * ((m : ℝ) - i)) - 1 / 4 * om m i) := by
         intro i _; field_simp
        rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_om_lin, sum_om_lt hmn]
        have e : Real.pi / (24 * B) * m = Real.pi / (6 * B) * (m / 4) := by field_simp; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 1 / (m : ℝ) * (m ^ 2 / 2) = m / 2 := by field_simp
        rw [this]; linarith
   _ ≤ Q 0 := by
     refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (om_pos m i).le
     have hi' := (mem_range.1 hi).le
     have h1 := hu0 i hi'
     have h2 := hφl i hi'
     have h3 : (0 : ℝ) ≤ 1 - (i : ℝ) / m := by
      have : (i : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hi'
      linarith
     have h4 : 0 ≤ Real.pi / (6 * B) := by positivity
     calc Real.pi / (6 * B) * ((1 - (i : ℝ) / m) - 1 / 4)
       ≤ Real.pi / (6 * B) * ((1 - (i : ℝ) / m) * (1 - (i : ℝ) / m)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((1 - (i : ℝ) / m) - 1 / 2)]) h4
      _ = (1 - (i : ℝ) / m) * (Real.pi / (6 * B) * (1 - (i : ℝ) / m)) := by ring
      _ ≤ φ i * u i 0 := mul_le_mul h2 h1 (by positivity) (h3.trans h2)
 have hQm : Q m ≤ m * u 0 m := by
  calc Q m ≤ ∑ i ∈ range m, u 0 m := by
        refine sum_le_sum fun i hi => ?_
        have hi' := (mem_range.1 hi).le
        have h1 := h.antiX (Nat.zero_le i) hi' m
        have h2 := hφ1 i; have h3 := hφ0 i hi'; have h4 := om_le m i; have h5 := om_pos m i
        have h6 := h.nonneg i m
        have h7 : φ i * u i m ≤ u 0 m := by nlinarith
        have h8 : 0 ≤ φ i * u i m := by positivity
        nlinarith
   _ = _ := by simp
 have h1 := hpow m le_rfl
 have h2 : Real.exp (-(Real.pi * B)) * (Real.pi / (24 * B) * m) ≤ m * u 0 m :=
  (mul_le_mul hexp hQlow (by positivity) (pow_nonneg (by linarith) m)).trans (h1.trans hQm)
 have h3 : (m : ℝ) * (Real.exp (-(Real.pi * B)) * (Real.pi / (24 * B))) ≤ m * u 0 m := by linarith
 exact le_of_mul_le_mul_left h3 hm0
theorem DiscSol.low (h : DiscSol m K B lam u) (hK : 0 ≤ K) (hB : 1 ≤ B) (hm : 1000 * B ≤ m) {i j : ℕ}
  (hi : i ≤ m) (hj : j ≤ m) :
  Real.exp (-(Real.pi * B)) * (Real.pi / (24 * B)) * (1 - (i : ℝ) / m) ≤ u i j := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hmn : 0 < m := by exact_mod_cast hm0
 set a : ℕ → ℝ := fun i => u i m with ha
 have hconc : ∀ i, i + 1 < m → a i + a (i + 2) ≤ 2 * a (i + 1) := by
  intro i hi
  have h1 := h.Lp_nonneg hK hB0 hi (le_refl m)
  unfold Lp at h1
  have e : dn m = m - 1 := by unfold dn; rw [if_neg (by omega)]
  rw [dn_succ, up_self, e] at h1
  have h2 := h.anti_y (i + 1) (m - 1) (by omega)
  rw [Nat.sub_add_cancel hmn] at h2
  have h3 : ((m : ℝ) / B) ^ 2 * (2 * u (i + 1) m - u (i + 1) (m - 1) - u (i + 1) (m - 1)) ≤ 0 :=
   mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h4 : 0 ≤ (m : ℝ) ^ 2 * (2 * u (i + 1) m - u i m - u (i + 1 + 1) m) := by linarith
  have h5 := nonneg_of_mul_nonneg_right h4 (by positivity)
  show u i m + u (i + 2) m ≤ 2 * u (i + 1) m
  linarith
 have hd : ∀ k, k < m → ((k : ℝ) + 1) * (a (m - 1 - k) - a (m - 1 - k + 1)) ≤ a (m - 1 - k) := by
  intro k
  induction k with
  | zero =>
   intro _
   have e3 : m - 1 - 0 + 1 = m := by omega
   rw [e3]; show _ * (_ - u m m) ≤ _
   rw [h.zero m]; simp
  | succ k ih =>
   intro hk
   have h0 := ih (by omega)
   have h1 := hconc (m - 1 - (k + 1)) (by omega)
   have e1 : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
   have e2 : m - 1 - (k + 1) + 2 = m - 1 - k + 1 := by omega
   rw [e2, e1] at h1
   rw [e1]; push_cast
   have h2 : a (m - 1 - (k + 1)) - a (m - 1 - k) ≤ a (m - 1 - k) - a (m - 1 - k + 1) := by linarith
   have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
   linarith
 have hr : ∀ i, i ≤ m → (1 - (i : ℝ) / m) * a 0 ≤ a i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
   intro hi
   have h0 := ih (by omega)
   have h1 := hd (m - 1 - i) (by omega)
   have e1 : m - 1 - (m - 1 - i) = i := by omega
   rw [e1] at h1
   have e2 : ((m - 1 - i : ℕ) : ℝ) + 1 = m - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hmn]; push_cast; ring
   rw [e2] at h1
   have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
   have h2 : ((m : ℝ) - i - 1) * a i ≤ (m - i) * a (i + 1) := by linarith
   have h3 : ((m : ℝ) - i - 1) * ((1 - (i : ℝ) / m) * a 0) ≤ (m - i) * a (i + 1) :=
    (mul_le_mul_of_nonneg_left h0 (by linarith)).trans h2
   have h4 : ((m : ℝ) - i - 1) * ((1 - (i : ℝ) / m) * a 0) = (m - i) * ((1 - ((i + 1 : ℕ) : ℝ) / m) * a 0) := by
    push_cast; field_simp; ring
   rw [h4] at h3
   exact le_of_mul_le_mul_left h3 (by linarith)
 have h1 := hr i hi
 have h2 := h.low0 hK hB hm
 have h3 : (0 : ℝ) ≤ 1 - (i : ℝ) / m := by
  have : (i : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hi
  linarith
 have h4 := mul_le_mul_of_nonneg_left h2 h3
 have h5 := h.antiY hj le_rfl i
 have h6 : (1 - (i : ℝ) / m) * u 0 m ≤ u i m := h1
 linarith
theorem DiscSol.flux_end (h : DiscSol m K B lam u) (hm : 1 ≤ m) (hB : 0 < B) :
  B * ∑ j ∈ range (m + 1), om m j * u (m - 1) j = Real.pi / 4 := by
 have h1 := h.flux_full hB (I := m - 1) (by omega)
 rw [h.massb_full hm, Nat.sub_add_cancel hm] at h1
 have e : ∑ j ∈ range (m + 1), om m j * (u (m - 1) j - u m j) = ∑ j ∈ range (m + 1), om m j * u (m - 1) j :=
  sum_congr rfl fun j _ => by rw [h.zero j, sub_zero]
 rw [e] at h1; linarith
end est
end
noncomputable section
open Topology Finset
def LapR (p q : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
 1 / p ^ 2 * (2 * φ i j - φ (i - 1) j - φ (i + 1) j)
  + 1 / q ^ 2 * (2 * φ i j - φ i (j - 1) - φ i (j + 1))
theorem grad_one {p q M N : ℝ} (hp : 0 < p) (hq : 0 < q) (hN : 0 ≤ N) (hM : 0 ≤ M)
  (φ : ℤ → ℤ → ℝ) (a0 b0 : ℤ) (K L : ℕ) (hd : ((K : ℝ) + 1) * p ≤ L * q)
  (hφ : ∀ i j : ℤ, a0 - K ≤ i → i ≤ a0 + K + 1 → b0 - L ≤ j → j ≤ b0 + L → |φ i j| ≤ M)
  (hL : ∀ i j : ℤ, a0 - K < i → i < a0 + K + 1 → b0 - L < j → j < b0 + L → |LapR p q φ i j| < N) :
  φ (a0 + 1) b0 - φ a0 b0 ≤ p * (4 * M / (((K : ℝ) + 1) * p) + N * (((K : ℝ) + 1) * p)) := by
 set d : ℝ := ((K : ℝ) + 1) * p with hd'
 have hd0 : 0 < d := by positivity
 set ψ : ℤ → ℤ → ℝ := fun a j => (φ (a0 + 1 + a) (b0 + j) - φ (a0 - a) (b0 + j)) / 2 with hψ
 set b : ℤ → ℤ → ℝ := fun a j => M / d ^ 2 * ((j * q) ^ 2 + (((a : ℝ) + 1) * p) * (2 * d - ((a : ℝ) + 1) * p))
  + N / 2 * ((((a : ℝ) + 1) * p) * (d - ((a : ℝ) + 1) * p)) with hb
 have hMd : 0 ≤ M / d ^ 2 := by positivity
 have hψM : ∀ a j : ℤ, 0 ≤ a → a ≤ K → -L ≤ j → j ≤ L → ψ a j ≤ M := by
  intro a j h1 h2 h3 h4
  have e1 := (abs_le.1 (hφ (a0 + 1 + a) (b0 + j) (by omega) (by omega) (by omega) (by omega))).2
  have e2 := (abs_le.1 (hφ (a0 - a) (b0 + j) (by omega) (by omega) (by omega) (by omega))).1
  show (φ (a0 + 1 + a) (b0 + j) - φ (a0 - a) (b0 + j)) / 2 ≤ M
  linarith
 have hs : ∀ a : ℤ, 0 ≤ a → a ≤ K → 0 < ((a : ℝ) + 1) * p ∧ ((a : ℝ) + 1) * p ≤ d := by
  intro a h1 h2
  have h1' : (0 : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) ≤ K := by exact_mod_cast h2
  refine ⟨by positivity, ?_⟩
  rw [hd']; gcongr
 have hb0 : ∀ a j : ℤ, 0 ≤ a → a ≤ K → 0 ≤ b a j := by
  intro a j h1 h2
  obtain ⟨s1, s2⟩ := hs a h1 h2
  show 0 ≤ M / d ^ 2 * _ + N / 2 * _
  have t1 : 0 ≤ (((a : ℝ) + 1) * p) * (2 * d - ((a : ℝ) + 1) * p) := mul_nonneg s1.le (by linarith)
  have t2 : 0 ≤ (((a : ℝ) + 1) * p) * (d - ((a : ℝ) + 1) * p) := mul_nonneg s1.le (by linarith)
  positivity
 have key : ψ 0 0 ≤ b 0 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, j⟩, hmem, hmax⟩ := (Finset.Icc (0 : ℤ) K ×ˢ Finset.Icc (-(L : ℤ)) L).exists_max_image
   (fun z => ψ z.1 z.2 - b z.1 z.2) ⟨(0, 0), by simp⟩
  simp only [Finset.mem_product, Finset.mem_Icc] at hmem hmax
  obtain ⟨⟨ha0, haK⟩, hj1, hj2⟩ := hmem
  have hpos : 0 < ψ a j - b a j := by
   have := hmax (0, 0) (by simp)
   simp only at this; linarith
  obtain ⟨s1, s2⟩ := hs a ha0 haK
  have hψa := hψM a j ha0 haK hj1 hj2
  have haK' : a < K := by
   by_contra hc
   have : a = K := by omega
   have h3 : M ≤ b a j := by
    show M ≤ M / d ^ 2 * _ + N / 2 * _
    have e : ((a : ℝ) + 1) * p = d := by rw [this, hd']; push_cast; ring
    rw [e]
    have : M / d ^ 2 * ((j * q) ^ 2 + d * (2 * d - d)) = M / d ^ 2 * (j * q) ^ 2 + M := by field_simp; ring
    rw [this]
    have : 0 ≤ M / d ^ 2 * (j * q) ^ 2 := by positivity
    linarith [mul_nonneg hN (le_refl (0 : ℝ))]
   linarith
  have hjL : -(L : ℤ) < j ∧ j < L := by
   by_contra hc
   have h4 : j = L ∨ j = -L := by omega
   have h5 : (j : ℝ) ^ 2 = L ^ 2 := by rcases h4 with h | h <;> rw [h] <;> push_cast <;> ring
   have h3 : M ≤ b a j := by
    show M ≤ M / d ^ 2 * _ + N / 2 * _
    have h6 : d ^ 2 ≤ (j * q) ^ 2 := by
     have h6' : ((j : ℝ) * q) ^ 2 = ((L : ℝ) * q) ^ 2 := by rw [mul_pow, h5, mul_pow]
     rw [h6']; exact pow_le_pow_left₀ hd0.le hd 2
    have t1 : 0 ≤ (((a : ℝ) + 1) * p) * (2 * d - ((a : ℝ) + 1) * p) := mul_nonneg s1.le (by linarith)
    have t2 : 0 ≤ (((a : ℝ) + 1) * p) * (d - ((a : ℝ) + 1) * p) := mul_nonneg s1.le (by linarith)
    have h7 : M / d ^ 2 * d ^ 2 ≤ M / d ^ 2 * ((j * q) ^ 2 + (((a : ℝ) + 1) * p) * (2 * d - ((a : ℝ) + 1) * p)) :=
     mul_le_mul_of_nonneg_left (by linarith) hMd
    rw [div_mul_cancel₀ _ (by positivity)] at h7
    have : 0 ≤ N / 2 * ((((a : ℝ) + 1) * p) * (d - ((a : ℝ) + 1) * p)) := by positivity
    linarith
   linarith
  have n1 : ψ (a + 1) j - b (a + 1) j ≤ ψ a j - b a j := by
   have := hmax (a + 1, j) (by simp only; omega); simpa using this
  have n2 : ψ a (j + 1) - b a (j + 1) ≤ ψ a j - b a j := by
   have := hmax (a, j + 1) (by simp only; omega); simpa using this
  have n3 : ψ a (j - 1) - b a (j - 1) ≤ ψ a j - b a j := by
   have := hmax (a, j - 1) (by simp only; omega); simpa using this
  have n4 : ψ (a - 1) j - b (a - 1) j ≤ ψ a j - b a j := by
   rcases lt_or_ge (0 : ℤ) a with h | h
   ·have := hmax (a - 1, j) (by simp only; omega); simpa using this
   ·have ha : a = 0 := by omega
    subst ha
    have e1 : ψ (0 - 1) j = - ψ 0 j := by
     show (φ (a0 + 1 + (0 - 1)) (b0 + j) - φ (a0 - (0 - 1)) (b0 + j)) / 2
      = -((φ (a0 + 1 + 0) (b0 + j) - φ (a0 - 0) (b0 + j)) / 2)
     have x1 : a0 + 1 + (0 - 1) = a0 := by ring
     have x2 : a0 - (0 - 1) = a0 + 1 := by ring
     rw [x1, x2, add_zero, sub_zero]; ring
    have e2 : 0 ≤ b (0 - 1) j := by
     show 0 ≤ M / d ^ 2 * _ + N / 2 * _
     push_cast
     have : ((-1 : ℝ) + 1) = 0 := by ring
     rw [this, zero_mul, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
     positivity
    have e3 := hb0 0 j le_rfl (by omega)
    rw [e1]; linarith
  have hLb : LapR p q b a j = N := by
   unfold LapR
   simp only [hb]
   push_cast
   field_simp
   ring
  have hLψ : LapR p q ψ a j = (LapR p q φ (a0 + 1 + a) (b0 + j) - LapR p q φ (a0 - a) (b0 + j)) / 2 := by
   unfold LapR
   simp only [hψ]
   have x1 : a0 + 1 + (a - 1) = a0 + 1 + a - 1 := by ring
   have x2 : a0 + 1 + (a + 1) = a0 + 1 + a + 1 := by ring
   have x3 : a0 - (a - 1) = a0 - a + 1 := by ring
   have x4 : a0 - (a + 1) = a0 - a - 1 := by ring
   have x5 : b0 + (j - 1) = b0 + j - 1 := by ring
   have x6 : b0 + (j + 1) = b0 + j + 1 := by ring
   rw [x1, x2, x3, x4, x5, x6]; ring
  have h1 := (abs_lt.1 (hL (a0 + 1 + a) (b0 + j) (by omega) (by omega) (by omega) (by omega))).2
  have h2 := (abs_lt.1 (hL (a0 - a) (b0 + j) (by omega) (by omega) (by omega) (by omega))).1
  have h3 : LapR p q ψ a j - LapR p q b a j < 0 := by rw [hLb, hLψ]; linarith
  have h4 : 0 ≤ LapR p q ψ a j - LapR p q b a j := by
   have : LapR p q ψ a j - LapR p q b a j
    = 1 / p ^ 2 * (2 * (ψ a j - b a j) - (ψ (a - 1) j - b (a - 1) j) - (ψ (a + 1) j - b (a + 1) j))
     + 1 / q ^ 2 * (2 * (ψ a j - b a j) - (ψ a (j - 1) - b a (j - 1)) - (ψ a (j + 1) - b a (j + 1))) := by
    unfold LapR; ring
   rw [this]
   have : 0 ≤ 1 / p ^ 2 * (2 * (ψ a j - b a j) - (ψ (a - 1) j - b (a - 1) j) - (ψ (a + 1) j - b (a + 1) j)) :=
    mul_nonneg (by positivity) (by linarith)
   have : 0 ≤ 1 / q ^ 2 * (2 * (ψ a j - b a j) - (ψ a (j - 1) - b a (j - 1)) - (ψ a (j + 1) - b a (j + 1))) :=
    mul_nonneg (by positivity) (by linarith)
   linarith
  linarith
 have e1 : ψ 0 0 = (φ (a0 + 1) b0 - φ a0 b0) / 2 := by simp [hψ]
 have e2 : b 0 0 ≤ p * (2 * M / d + N / 2 * d) := by
  simp only [hb]
  push_cast
  have : M / d ^ 2 * ((0 * q) ^ 2 + (0 + 1) * p * (2 * d - (0 + 1) * p)) + N / 2 * ((0 + 1) * p * (d - (0 + 1) * p))
   = p * (2 * M / d + N / 2 * d) - (M / d ^ 2 * p ^ 2 + N / 2 * p ^ 2) := by field_simp; ring
  rw [this]
  have : 0 ≤ M / d ^ 2 * p ^ 2 + N / 2 * p ^ 2 := by positivity
  linarith
 rw [e1] at key
 have e3 : p * (4 * M / d + N * d) = 2 * (p * (2 * M / d + N / 2 * d)) := by ring
 rw [e3]; linarith
theorem LapR_neg (p q : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) : LapR p q (fun i j => -φ i j) i j = -LapR p q φ i j := by
 unfold LapR; ring
theorem LapR_swap (p q : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) : LapR q p (fun i j => φ j i) i j = LapR p q φ j i := by
 unfold LapR; ring
theorem grad_abs {p q M N : ℝ} (hp : 0 < p) (hq : 0 < q) (hN : 0 ≤ N) (hM : 0 ≤ M)
  (φ : ℤ → ℤ → ℝ) (a0 b0 : ℤ) (K L : ℕ) (hd : ((K : ℝ) + 1) * p ≤ L * q)
  (hφ : ∀ i j : ℤ, a0 - K ≤ i → i ≤ a0 + K + 1 → b0 - L ≤ j → j ≤ b0 + L → |φ i j| ≤ M)
  (hL : ∀ i j : ℤ, a0 - K < i → i < a0 + K + 1 → b0 - L < j → j < b0 + L → |LapR p q φ i j| < N) :
  |φ (a0 + 1) b0 - φ a0 b0| ≤ p * (4 * M / (((K : ℝ) + 1) * p) + N * (((K : ℝ) + 1) * p)) := by
 rw [abs_le]
 have h1 := grad_one hp hq hN hM φ a0 b0 K L hd hφ hL
 have h2 := grad_one hp hq hN hM (fun i j => -φ i j) a0 b0 K L hd
  (fun i j a b c d => by rw [abs_neg]; exact hφ i j a b c d)
  (fun i j a b c d => by rw [LapR_neg, abs_neg]; exact hL i j a b c d)
 constructor <;> linarith
def Rg (B X t : ℝ) (i j : ℤ) : Prop :=
 |(i : ℝ)| ≤ X ∧ |(j : ℝ)| ≤ X ∧ t ≤ max |(i : ℝ)| (B * |(j : ℝ)|)
theorem Rg.shift {B X t s : ℝ} (hB : 1 ≤ B) {i j i' j' : ℤ} (h : Rg B X t i j)
  (h1 : |(i' : ℝ) - i| ≤ s) (h2 : B * |(j' : ℝ) - j| ≤ s) : Rg B (X + s) (t - s) i' j' := by
 have hB0 : 0 < B := by linarith
 have hs : |(j' : ℝ) - j| ≤ s := by nlinarith [abs_nonneg ((j' : ℝ) - j)]
 have a1 : |(i' : ℝ)| ≤ |(i : ℝ)| + s := by
  have := abs_add_le (i : ℝ) (i' - i); rw [add_sub_cancel] at this; linarith
 have a2 : |(j' : ℝ)| ≤ |(j : ℝ)| + s := by
  have := abs_add_le (j : ℝ) (j' - j); rw [add_sub_cancel] at this; linarith
 have a3 : |(i : ℝ)| ≤ |(i' : ℝ)| + s := by
  have := abs_add_le (i' : ℝ) (i - i'); rw [add_sub_cancel, abs_sub_comm] at this; linarith
 have a4 : B * |(j : ℝ)| ≤ B * |(j' : ℝ)| + s := by
  have := abs_add_le (j' : ℝ) (j - j'); rw [add_sub_cancel, abs_sub_comm] at this
  nlinarith
 refine ⟨by linarith [h.1], by linarith [h.2.1], ?_⟩
 rcases le_max_iff.1 h.2.2 with h3 | h3
 ·exact le_max_of_le_left (by linarith)
 ·exact le_max_of_le_right (by linarith)
theorem Rg.mono {B X t X' t' : ℝ} {i j : ℤ} (h : Rg B X t i j) (hX : X ≤ X') (ht : t' ≤ t) :
  Rg B X' t' i j := ⟨h.1.trans hX, h.2.1.trans hX, ht.trans h.2.2⟩
theorem grad_region {m : ℕ} {B r t X M N : ℝ} (hB : 1 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
  (hm : 1000 * B ≤ r * m) (hM : 0 ≤ M) (hN : 0 ≤ N) (φ : ℤ → ℤ → ℝ)
  (hφ : ∀ i j, Rg B X t i j → |φ i j| ≤ M)
  (hL : ∀ i j, Rg B X t i j → |LapR (1 / m) (B / m) φ i j| < N) {i j : ℤ}
  (hij : Rg B (X - r * m) (t + r * m) i j) :
  |m * (φ (i + 1) j - φ i j)| ≤ 16 * M / r + N ∧ |m / B * (φ i (j + 1) - φ i j)| ≤ 16 * M / r + N := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by
  by_contra h
  push Not at h
  have : r * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le h
  linarith
 have hbox : ∀ i' j' : ℤ, |(i' : ℝ) - i| ≤ r * m → B * |(j' : ℝ) - j| ≤ r * m → Rg B X t i' j' := by
  intro i' j' h1 h2
  exact (hij.shift hB h1 h2).mono (by linarith) (by linarith)
 have hfin : ∀ d : ℝ, r / 4 ≤ d → d ≤ 1 → 4 * M / d + N * d ≤ 16 * M / r + N := by
  intro d h1 h2
  have hd : 0 < d := by linarith
  have h3 : 4 * M / d ≤ 16 * M / r := by
   rw [div_le_div_iff₀ hd hr]; nlinarith
  nlinarith
 constructor
 ·obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, (K : ℝ) + 1 ≤ r * m / 2 ∧ r * m / 4 ≤ (K : ℝ) + 1 := by
   have h1 : ((⌊r * m / 2⌋₊ : ℕ) : ℝ) ≤ r * m / 2 := Nat.floor_le (by positivity)
   have h2 : r * m / 2 < ⌊r * m / 2⌋₊ + 1 := Nat.lt_floor_add_one _
   have h3 : 1 ≤ ⌊r * m / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
   refine ⟨⌊r * m / 2⌋₊ - 1, ?_, ?_⟩ <;> rw [Nat.cast_sub h3] <;> push_cast <;> linarith
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℕ, ((K : ℝ) + 1) ≤ L * B ∧ (L : ℝ) * B ≤ K + 1 + B := by
   refine ⟨⌈((K : ℝ) + 1) / B⌉₊, ?_, ?_⟩
   ·have := Nat.le_ceil (((K : ℝ) + 1) / B); rwa [div_le_iff₀ hB0] at this
   ·have := (Nat.ceil_lt_add_one (a := ((K : ℝ) + 1) / B) (by positivity)).le
    have h2 := mul_le_mul_of_nonneg_right this hB0.le
    rw [add_mul, div_mul_cancel₀ _ hB0.ne', one_mul] at h2; exact h2
  have hin : ∀ i' j' : ℤ, i - K ≤ i' → i' ≤ i + K + 1 → j - L ≤ j' → j' ≤ j + L → Rg B X t i' j' := by
   intro i' j' h1 h2 h3 h4
   have h1' : (i : ℝ) - K ≤ i' := by exact_mod_cast h1
   have h2' : (i' : ℝ) ≤ i + K + 1 := by exact_mod_cast h2
   have h3' : (j : ℝ) - L ≤ j' := by exact_mod_cast h3
   have h4' : (j' : ℝ) ≤ j + L := by exact_mod_cast h4
   refine hbox i' j' ?_ ?_
   ·rw [abs_le]; constructor <;> linarith
   ·have : |(j' : ℝ) - j| ≤ L := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have h1 := grad_abs (p := 1 / m) (q := B / m) (by positivity) (by positivity) hN hM φ i j K L
   (by rw [mul_one_div, ← mul_div_assoc]; gcongr)
   (fun i' j' a b c d => hφ i' j' (hin i' j' a b c d))
   (fun i' j' a b c d => hL i' j' (hin i' j' a.le b.le c.le d.le))
  rw [abs_mul, abs_of_pos hm0]
  have h2 := mul_le_mul_of_nonneg_left h1 hm0.le
  rw [← mul_assoc, mul_one_div, div_self hm0.ne', one_mul] at h2
  refine h2.trans (hfin _ ?_ ?_)
  ·rw [mul_one_div, le_div_iff₀ hm0]; linarith
  ·rw [mul_one_div, div_le_iff₀ hm0]; nlinarith
 ·obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, ((K : ℝ) + 1) * B ≤ r * m / 2 ∧ r * m / 4 ≤ ((K : ℝ) + 1) * B := by
   have h1 : ((⌊r * m / 2 / B⌋₊ : ℕ) : ℝ) ≤ r * m / 2 / B := Nat.floor_le (by positivity)
   have h2 : r * m / 2 / B < ⌊r * m / 2 / B⌋₊ + 1 := Nat.lt_floor_add_one _
   have h3 : 1 ≤ ⌊r * m / 2 / B⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hB0]; push_cast; linarith)
   rw [le_div_iff₀ hB0] at h1
   rw [div_lt_iff₀ hB0] at h2
   refine ⟨⌊r * m / 2 / B⌋₊ - 1, ?_, ?_⟩ <;> rw [Nat.cast_sub h3] <;> push_cast <;> linarith
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℕ, ((K : ℝ) + 1) * B ≤ L ∧ (L : ℝ) ≤ (K + 1) * B + 1 :=
   ⟨⌈((K : ℝ) + 1) * B⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hin : ∀ j' i' : ℤ, j - K ≤ j' → j' ≤ j + K + 1 → i - L ≤ i' → i' ≤ i + L → Rg B X t i' j' := by
   intro j' i' h1 h2 h3 h4
   have h1' : (j : ℝ) - K ≤ j' := by exact_mod_cast h1
   have h2' : (j' : ℝ) ≤ j + K + 1 := by exact_mod_cast h2
   have h3' : (i : ℝ) - L ≤ i' := by exact_mod_cast h3
   have h4' : (i' : ℝ) ≤ i + L := by exact_mod_cast h4
   refine hbox i' j' ?_ ?_
   ·rw [abs_le]; constructor <;> linarith
   ·have : |(j' : ℝ) - j| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have h1 := grad_abs (p := B / m) (q := 1 / m) (by positivity) (by positivity) hN hM
   (fun j i => φ i j) j i K L
   (by rw [mul_one_div, ← mul_div_assoc]; gcongr)
   (fun j' i' a b c d => hφ i' j' (hin j' i' a b c d))
   (fun j' i' a b c d => by
    rw [LapR_swap (1 / m) (B / m) φ j' i']
    exact hL i' j' (hin j' i' a.le b.le c.le d.le))
  rw [abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) / B)]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m : ℝ) / B)
  have e : (m : ℝ) / B * (B / m) = 1 := by field_simp
  rw [← mul_assoc, e, one_mul] at h2
  refine h2.trans (hfin _ ?_ ?_)
  ·rw [← mul_div_assoc, le_div_iff₀ hm0]; linarith
  ·rw [← mul_div_assoc, div_le_iff₀ hm0]; nlinarith
end
noncomputable section
open Topology Finset
def fo (m : ℕ) (j : ℤ) : ℕ := min j.natAbs (2 * m - j.natAbs)
def Ue (m : ℕ) (u : ℕ → ℕ → ℝ) (i j : ℤ) : ℝ :=
 if i.natAbs ≤ m then u i.natAbs (fo m j) else -u (2 * m - i.natAbs) (fo m j)
theorem fo_le {m : ℕ} (j : ℤ) : fo m j ≤ m := by unfold fo; omega
theorem fo_neg {m : ℕ} (j : ℤ) : fo m (-j) = fo m j := by unfold fo; rw [Int.natAbs_neg]
theorem fo_refl {m : ℕ} {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ 2 * m) : fo m (2 * m - j) = fo m j := by
 unfold fo; omega
theorem fo_nat {m j : ℕ} (h : j ≤ m) : fo m (j : ℤ) = j := by unfold fo; omega
theorem fo_step {m : ℕ} (hm : 2 ≤ m) {j : ℤ} (hj : j.natAbs < 2 * m) :
  (fo m (j - 1) = dn (fo m j) ∧ fo m (j + 1) = up m (fo m j)) ∨
   (fo m (j - 1) = up m (fo m j) ∧ fo m (j + 1) = dn (fo m j)) := by
 unfold fo dn up
 split_ifs <;> omega
section
variable {m : ℕ} {K B lam : ℝ} {u : ℕ → ℕ → ℝ}
theorem Ue_nat {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : Ue m u i j = u i j := by
 unfold Ue; rw [fo_nat hj, Int.natAbs_natCast, if_pos hi]
theorem Ue_neg_x (i j : ℤ) : Ue m u (-i) j = Ue m u i j := by unfold Ue; rw [Int.natAbs_neg]
theorem Ue_neg_y (i j : ℤ) : Ue m u i (-j) = Ue m u i j := by unfold Ue; rw [fo_neg]
theorem Ue_refl_y (i : ℤ) {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ 2 * m) : Ue m u i (2 * m - j) = Ue m u i j := by
 unfold Ue; rw [fo_refl h0 h1]
theorem Ue_out (hz : ∀ j, u m j = 0) {i : ℤ} (j : ℤ) (h : m ≤ i.natAbs) :
  Ue m u i j = -u (2 * m - i.natAbs) (fo m j) := by
 unfold Ue
 split_ifs with h1
 ·have e : i.natAbs = m := by omega
  have e2 : 2 * m - m = m := by omega
  rw [e, e2, hz]; simp
 ·rfl
theorem Ue_side (hz : ∀ j, u m j = 0) (j : ℤ) : Ue m u m j = 0 := by
 unfold Ue; rw [Int.natAbs_natCast, if_pos le_rfl, hz]
theorem DiscSol.Ue_eq (h : DiscSol m K B lam u) (hm : 2 ≤ m) (hK : ∀ i j, i ≤ m → j ≤ m → u i j ≤ K)
  {i j : ℤ} (hi : i.natAbs < 2 * m) (hj : j.natAbs < 2 * m) (h0 : ¬ (i = 0 ∧ j = 0)) :
  LapR (1 / m) (B / m) (Ue m u) i j = lam * (Real.sinh (2 * Ue m u i j) / 2) := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 have f1 : 1 / (1 / (m : ℝ)) ^ 2 = m ^ 2 := by field_simp
 have f2 : 1 / (B / (m : ℝ)) ^ 2 = (m / B) ^ 2 := by rw [div_pow, div_pow, one_div_div]
 unfold LapR
 rw [f1, f2]
 have hfj : fo m j = 0 → j = 0 := by unfold fo; omega
 have ysum : ∀ i0 : ℕ, u i0 (fo m (j - 1)) + u i0 (fo m (j + 1)) = u i0 (dn (fo m j)) + u i0 (up m (fo m j)) := by
  intro i0
  rcases fo_step hm hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  ring
 rcases lt_trichotomy i.natAbs m with hlt | heq | hgt
 ·have e0 : ∀ j', Ue m u i j' = u i.natAbs (fo m j') := by intro j'; unfold Ue; rw [if_pos hlt.le]
  have e1 : Ue m u (i - 1) j + Ue m u (i + 1) j = u (dn i.natAbs) (fo m j) + u (i.natAbs + 1) (fo m j) := by
   have h1 : (i - 1).natAbs ≤ m := by omega
   have h2 : (i + 1).natAbs ≤ m := by omega
   unfold Ue; rw [if_pos h1, if_pos h2]
   have : ((i - 1).natAbs = dn i.natAbs ∧ (i + 1).natAbs = i.natAbs + 1) ∨
     ((i - 1).natAbs = i.natAbs + 1 ∧ (i + 1).natAbs = dn i.natAbs) := by
    unfold dn; split_ifs <;> omega
   rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
   ring
  have h1 := h.eq i.natAbs (fo m j) hlt (fo_le j)
  rw [if_neg (by rintro ⟨a, b⟩; exact h0 ⟨by omega, hfj b⟩), add_zero,
   gK_eq (hK _ _ hlt.le (fo_le j))] at h1
  rw [e0 j, e0 (j - 1), e0 (j + 1)]
  have h2 := ysum i.natAbs
  have a1 : 2 * u i.natAbs (fo m j) - Ue m u (i - 1) j - Ue m u (i + 1) j
   = 2 * u i.natAbs (fo m j) - u (dn i.natAbs) (fo m j) - u (i.natAbs + 1) (fo m j) := by linarith
  have a2 : 2 * u i.natAbs (fo m j) - u i.natAbs (fo m (j - 1)) - u i.natAbs (fo m (j + 1))
   = 2 * u i.natAbs (fo m j) - u i.natAbs (dn (fo m j)) - u i.natAbs (up m (fo m j)) := by linarith
  rw [a1, a2, h1]
 ·have e0 : ∀ j', Ue m u i j' = 0 := by intro j'; unfold Ue; rw [if_pos heq.le, heq, h.zero]
  have e1 : Ue m u (i - 1) j + Ue m u (i + 1) j = 0 := by
   rcases le_or_gt 0 i with hi0 | hi0
   ·have h1 : (i - 1).natAbs ≤ m := by omega
    have h2 : m ≤ (i + 1).natAbs := by omega
    rw [Ue_out h.zero j h2]
    unfold Ue; rw [if_pos h1]
    have : 2 * m - (i + 1).natAbs = (i - 1).natAbs := by omega
    rw [this]; ring
   ·have h1 : (i + 1).natAbs ≤ m := by omega
    have h2 : m ≤ (i - 1).natAbs := by omega
    rw [Ue_out h.zero j h2]
    unfold Ue; rw [if_pos h1]
    have : 2 * m - (i - 1).natAbs = (i + 1).natAbs := by omega
    rw [this]; ring
  rw [e0, e0, e0]
  have a1 : 2 * (0 : ℝ) - Ue m u (i - 1) j - Ue m u (i + 1) j = 0 := by linarith
  rw [a1]; simp
 ·set i0 := 2 * m - i.natAbs with hi0
  have hi1 : 0 < i0 := by omega
  have hi2 : i0 < m := by omega
  have e0 : ∀ j', Ue m u i j' = -u i0 (fo m j') := by intro j'; rw [Ue_out h.zero j' hgt.le]
  have e1 : Ue m u (i - 1) j + Ue m u (i + 1) j = -(u (dn i0) (fo m j) + u (i0 + 1) (fo m j)) := by
   rw [Ue_out h.zero j (by omega : m ≤ (i - 1).natAbs), Ue_out h.zero j (by omega : m ≤ (i + 1).natAbs)]
   have : (2 * m - (i - 1).natAbs = dn i0 ∧ 2 * m - (i + 1).natAbs = i0 + 1) ∨
     (2 * m - (i - 1).natAbs = i0 + 1 ∧ 2 * m - (i + 1).natAbs = dn i0) := by
    unfold dn; split_ifs <;> omega
   rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> ring
  have h1 := h.eq i0 (fo m j) hi2 (fo_le j)
  rw [if_neg (by rintro ⟨a, b⟩; omega), add_zero, gK_eq (hK _ _ hi2.le (fo_le j))] at h1
  rw [e0 j, e0 (j - 1), e0 (j + 1)]
  have h2 := ysum i0
  have a1 : 2 * -u i0 (fo m j) - Ue m u (i - 1) j - Ue m u (i + 1) j
   = -(2 * u i0 (fo m j) - u (dn i0) (fo m j) - u (i0 + 1) (fo m j)) := by linarith
  have a2 : 2 * -u i0 (fo m j) - -u i0 (fo m (j - 1)) - -u i0 (fo m (j + 1))
   = -(2 * u i0 (fo m j) - u i0 (dn (fo m j)) - u i0 (up m (fo m j))) := by linarith
  have a3 : 2 * -u i0 (fo m j) = -(2 * u i0 (fo m j)) := by ring
  rw [a1, a2]
  rw [show Real.sinh (2 * -u i0 (fo m j)) = -Real.sinh (2 * u i0 (fo m j)) by rw [a3, Real.sinh_neg]]
  linarith
theorem Rg.nat {t : ℝ} (ht : 0 < t) {i j : ℤ} (h : Rg B (3 / 2 * m) t i j) (hm : 1 ≤ m) :
  i.natAbs < 2 * m ∧ j.natAbs < 2 * m ∧ ¬ (i = 0 ∧ j = 0) := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have e : ∀ k : ℤ, |(k : ℝ)| ≤ 3 / 2 * m → k.natAbs < 2 * m := by
  intro k hk
  have : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs]; simp
  have h2 : ((k.natAbs : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by rw [this]; push_cast; linarith
  exact_mod_cast h2
 refine ⟨e i h.1, e j h.2.1, ?_⟩
 rintro ⟨a, b⟩
 have h3 := h.2.2
 rw [a, b] at h3; simp at h3; linarith
theorem DiscSol.Ue_bd (h : DiscSol m K B lam u) (hK : K = 9 / 10 * Real.log m + 400) (hB : 1 ≤ B)
  (hm : 1000 * B ≤ m) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) {i j : ℤ} (hij : Rg B (3 / 2 * m) (r * m) i j) :
  |Ue m u i j| ≤ 9 / 10 * Real.log (1 / r) + 400 := by
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by linarith
 have hmn : 1 ≤ m := by exact_mod_cast hm0
 have hK0 : 0 ≤ K := by rw [hK]; have := Real.log_nonneg (x := m) (by linarith); linarith
 obtain ⟨hi, hj, -⟩ := hij.nat (by positivity) hmn
 have hc : ∀ k : ℤ, ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by intro k; rw [Nat.cast_natAbs]; simp
 have hj0 : |(j : ℝ)| = fo m j ∨ (m : ℝ) / 2 ≤ fo m j := by
  unfold fo
  rcases le_or_gt j.natAbs m with h1 | h1
  ·left; rw [min_eq_left (by omega), hc]
  ·right; rw [min_eq_right (by omega), Nat.cast_sub (by omega), hc]; push_cast; linarith [hij.2.1]
 have hlog : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
 have main : ∀ i0 : ℕ, i0 ≤ m → (|(i : ℝ)| = i0 ∨ (m : ℝ) / 2 ≤ i0) →
   u i0 (fo m j) ≤ 9 / 10 * Real.log (1 / r) + 400 := by
  intro i0 h1 h2
  rcases le_total (B * (fo m j : ℝ)) m with h3 | h3
  ·refine (h.logbd hK0 hB hm h1 h3).trans ?_
   have h4 : r * m ≤ max (max (i0 : ℝ) (B * (fo m j : ℝ))) B := by
    refine le_max_of_le_left ?_
    rcases le_max_iff.1 hij.2.2 with h5 | h5
    ·refine le_max_of_le_left ?_
     rcases h2 with h2 | h2
     ·rwa [h2] at h5
     ·nlinarith
    ·refine le_max_of_le_right ?_
     rcases hj0 with h2 | h2
     ·rwa [h2] at h5
     ·nlinarith
   have h5 : Real.log (m / max (max (i0 : ℝ) (B * (fo m j : ℝ))) B) ≤ Real.log (1 / r) := by
    have h6 : 0 < max (max (i0 : ℝ) (B * (fo m j : ℝ))) B := lt_max_of_lt_right hB0
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ h6 hr]; linarith
   linarith
  ·have := h.far hK0 hB0 h1 (fo_le j) h3 hmn
   linarith
 unfold Ue
 split_ifs with h1
 ·rw [abs_of_nonneg (h.nonneg _ _)]
  exact main _ h1 (Or.inl (hc i).symm)
 ·rw [abs_neg, abs_of_nonneg (h.nonneg _ _)]
  refine main _ (by omega) (Or.inr ?_)
  rw [Nat.cast_sub (by omega), hc]; push_cast; linarith [hij.1]
def FP (m : ℕ) (U : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := m * (U (i + 1) j - U i j)
def FQ (m : ℕ) (B : ℝ) (U : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := m / B * (U i (j + 1) - U i j)
theorem sinh_lip {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
  |Real.sinh (2 * x) / 2 - Real.sinh (2 * y) / 2| ≤ Real.cosh (2 * M) * |x - y| := by
 have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun x => Real.sinh (2 * x) / 2)
  (f' := fun x => Real.cosh (2 * x)) (s := Set.Icc (-M) M) (C := Real.cosh (2 * M)) (x := y) (y := x)
  (fun z _ => by
   have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
   have := ((Real.hasDerivAt_sinh (2 * z)).comp z h1).div_const 2
   refine (this.congr_deriv ?_).hasDerivWithinAt
   ring)
  (fun z hz => by
   rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh]
   rw [abs_mul, abs_mul]
   have : |z| ≤ M := abs_le.2 hz
   have h3 : M ≤ |M| := le_abs_self M
   have : |(2 : ℝ)| = 2 := abs_two
   rw [this]; linarith)
  (convex_Icc _ _) (abs_le.1 hy) (abs_le.1 hx)
 simpa [Real.norm_eq_abs] using h
structure Bd (m : ℕ) (B t C : ℝ) (U : ℤ → ℤ → ℝ) (i j : ℤ) : Prop where
 b0 : |U i j| ≤ C
 p0 : |FP m U i j| ≤ C
 q0 : |FQ m B U i j| ≤ C
 px : |FP m U (i + 1) j - FP m U i j| ≤ C / m
 py : |FP m U i (j + 1) - FP m U i j| ≤ C / m
 qx : |FQ m B U (i + 1) j - FQ m B U i j| ≤ C / m
 qy : |FQ m B U i (j + 1) - FQ m B U i j| ≤ C / m
theorem LapR_comb (p q c : ℝ) (U : ℤ → ℤ → ℝ) (i j k l : ℤ) :
  LapR p q (fun i j => c * (U (i + k) (j + l) - U i j)) i j
   = c * (LapR p q U (i + k) (j + l) - LapR p q U i j) := by
 unfold LapR
 have x1 : i - 1 + k = i + k - 1 := by ring
 have x2 : i + 1 + k = i + k + 1 := by ring
 have x3 : j - 1 + l = j + l - 1 := by ring
 have x4 : j + 1 + l = j + l + 1 := by ring
 simp only [x1, x2, x3, x4]; ring
theorem ext_bounds {r B2 : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 8) (hB2 : 1 ≤ B2) :
  ∃ C, 0 < C ∧ ∀ (m : ℕ) (K B lam : ℝ) (u : ℕ → ℕ → ℝ), K = 9 / 10 * Real.log m + 400 →
   1 ≤ B → B ≤ B2 → 1000 * B ≤ r * m → DiscSol m K B lam u →
   ∀ i j, Rg B (5 / 4 * m) (3 * r * m) i j → Bd m B (3 * r * m) C (Ue m u) i j := by
 have hlog : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
 set M1 := 9 / 10 * Real.log (1 / r) + 400 with hM1
 have hM10 : 0 < M1 := by positivity
 set N1 := Real.exp (2 * M1) with hN1
 have hN10 : 0 < N1 := Real.exp_pos _
 set D1 := 16 * M1 / r + N1 with hD1
 have hD10 : 0 < D1 := by positivity
 set N2 := Real.cosh (2 * M1) * D1 + 1 with hN2
 have hN20 : 0 < N2 := by have := Real.cosh_pos (2 * M1); positivity
 set D2 := 16 * D1 / r + N2 with hD2
 have hD20 : 0 < D2 := by positivity
 refine ⟨M1 + D1 + D2 * B2, by positivity, ?_⟩
 intro m K B lam u hK hB hBB hm h i j hij
 have hB0 : 0 < B := by linarith
 have hm0 : (0 : ℝ) < m := by
  by_contra h
  push Not at h
  have : r * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le h
  linarith
 have hm1000 : 1000 * B ≤ m := by nlinarith
 have hmn : 2 ≤ m := by
  have : (2 : ℝ) ≤ m := by linarith
  exact_mod_cast this
 have hK0 : 0 ≤ K := by rw [hK]; have := Real.log_nonneg (x := m) (by linarith); linarith
 have hlam := h.lam_le_one (by omega) hK0 hB0
 have hlam0 := h.lam_pos
 have huK : ∀ i j, i ≤ m → j ≤ m → u i j ≤ K := fun i j hi hj => by
  rw [hK]; exact h.le_K hK0 hB hm1000 hi hj
 set U := Ue m u with hU
 have hrm : 0 < r * m := by positivity
 have b1 : ∀ i j, Rg B (3 / 2 * m) (r * m) i j → |U i j| ≤ M1 := fun i j hij =>
  h.Ue_bd hK hB hm1000 hr (by linarith) hij
 have eqU : ∀ i j, Rg B (3 / 2 * m) (r * m) i j →
   LapR (1 / m) (B / m) U i j = lam * (Real.sinh (2 * U i j) / 2) := by
  intro i j hij
  obtain ⟨h1, h2, h3⟩ := hij.nat hrm (by omega)
  exact h.Ue_eq hmn huK h1 h2 h3
 have b2 : ∀ i j, Rg B (3 / 2 * m) (r * m) i j → |LapR (1 / m) (B / m) U i j| < N1 := by
  intro i j hij
  rw [eqU i j hij, abs_mul, abs_of_pos hlam0]
  have h1 := abs_le.1 (b1 i j hij)
  have h2 : |Real.sinh (2 * U i j) / 2| < N1 := by
   rw [Real.sinh_eq, abs_lt]
   have a1 := Real.exp_pos (2 * U i j)
   have a2 := Real.exp_pos (-(2 * U i j))
   have a3 : Real.exp (2 * U i j) ≤ N1 := Real.exp_le_exp.2 (by linarith)
   have a4 : Real.exp (-(2 * U i j)) ≤ N1 := Real.exp_le_exp.2 (by linarith)
   constructor <;> linarith
  have h3 := abs_nonneg (Real.sinh (2 * U i j) / 2)
  nlinarith
 have g1 : ∀ i j, Rg B (3 / 2 * m - r * m) (r * m + r * m) i j → |FP m U i j| ≤ D1 ∧ |FQ m B U i j| ≤ D1 :=
  fun i j hij => grad_region hB hr (by linarith) hm hM10.le hN10.le U b1 b2 hij
 have hshift : ∀ (i j k l : ℤ), Rg B (3 / 2 * m - r * m) (r * m + r * m) i j → (k = 0 ∨ k = 1) → (l = 0 ∨ l = 1) →
   Rg B (3 / 2 * m) (r * m) (i + k) (j + l) := by
  intro i j k l hij hk hl
  refine (hij.shift hB (s := r * m) ?_ ?_).mono (by linarith) (by linarith)
  ·have : |((i + k : ℤ) : ℝ) - i| ≤ 1 := by rcases hk with rfl | rfl <;> push_cast <;> simp
   linarith
  ·have : |((j + l : ℤ) : ℝ) - j| ≤ 1 := by rcases hl with rfl | rfl <;> push_cast <;> simp
   nlinarith
 have lapbd : ∀ (c : ℝ) (k l : ℤ), 0 ≤ c → (k = 0 ∨ k = 1) → (l = 0 ∨ l = 1) →
   (∀ i j, Rg B (3 / 2 * m - r * m) (r * m + r * m) i j → |c * (U (i + k) (j + l) - U i j)| ≤ D1) →
   ∀ i j, Rg B (3 / 2 * m - r * m) (r * m + r * m) i j →
   |LapR (1 / m) (B / m) (fun i j => c * (U (i + k) (j + l) - U i j)) i j| < N2 := by
  intro c k l hc hk hl hb i j hij
  have h1 := hshift i j k l hij hk hl
  have h2 := hshift i j 0 0 hij (Or.inl rfl) (Or.inl rfl)
  rw [add_zero, add_zero] at h2
  rw [LapR_comb, eqU _ _ h1, eqU _ _ h2]
  have h3 := sinh_lip (b1 _ _ h1) (b1 _ _ h2)
  have h4 := hb i j hij
  rw [abs_mul, abs_of_nonneg hc] at h4
  have e : c * (lam * (Real.sinh (2 * U (i + k) (j + l)) / 2) - lam * (Real.sinh (2 * U i j) / 2))
   = lam * (c * (Real.sinh (2 * U (i + k) (j + l)) / 2 - Real.sinh (2 * U i j) / 2)) := by ring
  rw [e, abs_mul, abs_mul, abs_of_pos hlam0, abs_of_nonneg hc]
  have h5 := mul_le_mul_of_nonneg_left h3 hc
  have h6 : c * (Real.cosh (2 * M1) * |U (i + k) (j + l) - U i j|) ≤ Real.cosh (2 * M1) * D1 := by
   have := mul_le_mul_of_nonneg_left h4 (Real.cosh_pos (2 * M1)).le; linarith
  have h7 : 0 ≤ c * |Real.sinh (2 * U (i + k) (j + l)) / 2 - Real.sinh (2 * U i j) / 2| := by positivity
  have h8 : lam * (c * |Real.sinh (2 * U (i + k) (j + l)) / 2 - Real.sinh (2 * U i j) / 2|)
   ≤ 1 * (c * |Real.sinh (2 * U (i + k) (j + l)) / 2 - Real.sinh (2 * U i j) / 2|) :=
   mul_le_mul_of_nonneg_right hlam h7
  rw [hN2]; linarith
 have lp : ∀ i j, Rg B (3 / 2 * m - r * m) (r * m + r * m) i j → |LapR (1 / m) (B / m) (FP m U) i j| < N2 := by
  intro i j hij
  have := lapbd m 1 0 hm0.le (Or.inr rfl) (Or.inl rfl)
   (fun i j hij => by have := (g1 i j hij).1; unfold FP at this; simpa using this) i j hij
  have e : FP m U = fun i j => (m : ℝ) * (U (i + 1) j - U i j) := rfl
  rw [e]; simpa using this
 have lq : ∀ i j, Rg B (3 / 2 * m - r * m) (r * m + r * m) i j → |LapR (1 / m) (B / m) (FQ m B U) i j| < N2 := by
  intro i j hij
  have := lapbd (m / B) 0 1 (by positivity) (Or.inl rfl) (Or.inr rfl)
   (fun i j hij => by have := (g1 i j hij).2; unfold FQ at this; simpa using this) i j hij
  have e : FQ m B U = fun i j => (m : ℝ) / B * (U i (j + 1) - U i j) := rfl
  rw [e]; simpa using this
 have hr3 : r * m ≤ 1 / 8 * m := by gcongr
 have hij2 : Rg B (3 / 2 * m - r * m - r * m) (r * m + r * m + r * m) i j := hij.mono (by linarith) (by linarith)
 have g2 := grad_region hB hr (by linarith) hm hD10.le hN20.le (FP m U) (fun i j h => (g1 i j h).1) lp hij2
 have g3 := grad_region hB hr (by linarith) hm hD10.le hN20.le (FQ m B U) (fun i j h => (g1 i j h).2) lq hij2
 have hij1 : Rg B (3 / 2 * m - r * m) (r * m + r * m) i j := hij.mono (by linarith) (by linarith)
 have hDB : D2 ≤ D2 * B2 := by nlinarith
 have hfx : ∀ z : ℝ, |m * z| ≤ D2 → |z| ≤ (M1 + D1 + D2 * B2) / m := by
  intro z hz
  rw [abs_mul, abs_of_pos hm0] at hz
  rw [le_div_iff₀ hm0]; linarith
 have hfy : ∀ z : ℝ, |m / B * z| ≤ D2 → |z| ≤ (M1 + D1 + D2 * B2) / m := by
  intro z hz
  rw [abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) / B), div_mul_eq_mul_div, div_le_iff₀ hB0] at hz
  rw [le_div_iff₀ hm0]
  have : D2 * B ≤ D2 * B2 := by gcongr
  linarith
 have hDB0 : 0 < D2 * B2 := by positivity
 exact ⟨(b1 i j (hij1.mono (by linarith) (by linarith))).trans (by linarith),
  (g1 i j hij1).1.trans (by linarith), (g1 i j hij1).2.trans (by linarith),
  hfx _ g2.1, hfy _ g2.2, hfx _ g3.1, hfy _ g3.2⟩
end
end
noncomputable section
open Topology Finset
def UU : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)
instance : UU.NeBot := by unfold UU; infer_instance
lemma UU_le : UU ≤ Filter.atTop := Nat.hyperfilter_le_atTop
lemma UU_ge (N : ℕ) : ∀ᶠ m in UU, N ≤ m := UU_le (Filter.eventually_ge_atTop N)
lemma UU_geR (N : ℝ) : ∀ᶠ m : ℕ in UU, N ≤ m :=
 UU_le (tendsto_natCast_atTop_atTop.eventually_ge_atTop N)
lemma UU_or {P Q : ℕ → Prop} (h : ∀ᶠ m in UU, P m ∨ Q m) :
  (∀ᶠ m in UU, P m) ∨ (∀ᶠ m in UU, Q m) := by
 unfold UU at *
 exact Ultrafilter.eventually_or.mp h
def UL (g : ℕ → ℝ) : ℝ := UU.limUnder g
lemma UL_tendsto {g : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ m in UU, |g m| ≤ C) :
  Filter.Tendsto g UU (𝓝 (UL g)) := by
 have hK : IsCompact (Set.Icc (-C) C) := isCompact_Icc
 have hle : ((Filter.hyperfilter ℕ).map g : Filter ℝ) ≤ Filter.principal (Set.Icc (-C) C) := by
  rw [Filter.le_principal_iff]
  exact h.mono (fun m hm => ⟨(abs_le.mp hm).1, (abs_le.mp hm).2⟩)
 obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds ((Filter.hyperfilter ℕ).map g) hle
 exact tendsto_nhds_limUnder ⟨x, hx⟩
lemma UL_eq {g : ℕ → ℝ} {x : ℝ} (h : Filter.Tendsto g UU (𝓝 x)) : UL g = x := h.limUnder_eq
def RI (r : ℝ) (m i t : ℕ) : Prop := i ≤ m ∧ t ≤ m ∧ r * m ≤ max (i : ℝ) ((m : ℝ) - t)
lemma RI.left {r : ℝ} {m i t : ℕ} (h : RI r m i (t+1)) : RI r m i t := by
 refine ⟨h.1, by have := h.2.1; omega, h.2.2.trans ?_⟩
 apply max_le_max le_rfl
 push_cast; linarith
lemma RI.right {r : ℝ} {m i t : ℕ} (h : RI r m i t) (hi : i + 1 ≤ m) : RI r m (i+1) t := by
 refine ⟨hi, h.2.1, h.2.2.trans ?_⟩
 apply max_le_max _ le_rfl
 push_cast; linarith
lemma RI.down {r : ℝ} {m i t s : ℕ} (h : RI r m i t) (hs : s ≤ t) : RI r m i s := by
 refine ⟨h.1, hs.trans h.2.1, h.2.2.trans ?_⟩
 apply max_le_max le_rfl
 have : (s : ℝ) ≤ t := by exact_mod_cast hs
 linarith
lemma RI.mid {r : ℝ} {m i i' t k : ℕ} (h : RI r m i t) (h' : RI r m i' t) (h1 : i ≤ k) (h2 : k ≤ i') :
  RI r m k t := by
 refine ⟨h2.trans h'.1, h.2.1, h.2.2.trans ?_⟩
 apply max_le_max _ le_rfl
 exact_mod_cast h1
def Gd (φ : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in UU,
 (∀ i t, RI r m i t → |φ m i t| ≤ C) ∧
 (∀ i t, RI r m i t → i + 1 ≤ m → |φ m (i+1) t - φ m i t| ≤ C / m) ∧
 (∀ i t, RI r m i (t+1) → |φ m i (t+1) - φ m i t| ≤ C / m)
def Dv (φ ψ χ : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in UU,
 (∀ i t, RI r m i t → i + 1 ≤ m → |φ m (i+1) t - φ m i t - ψ m i t / m| ≤ C / (m:ℝ)^2) ∧
 (∀ i t, RI r m i (t+1) → |φ m i (t+1) - φ m i t - χ m i t / m| ≤ C / (m:ℝ)^2)
lemma Gd.const {β : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ m in UU, |β m| ≤ C) : Gd (fun m _ _ => β m) := by
 intro r hr
 refine ⟨|C| + 1, by positivity, ?_⟩
 filter_upwards [h] with m hm
 refine ⟨fun i t _ => by linarith [le_abs_self C], fun i t _ _ => ?_, fun i t _ => ?_⟩ <;>
 ·simp only [sub_self, abs_zero]; positivity
lemma Gd.add {φ ψ : ℕ → ℕ → ℕ → ℝ} (h1 : Gd φ) (h2 : Gd ψ) : Gd (fun m i t => φ m i t + ψ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 obtain ⟨D, hD, h2⟩ := h2 r hr
 refine ⟨C + D, by positivity, ?_⟩
 filter_upwards [h1, h2] with m h1 h2
 refine ⟨fun i t h => (abs_add_le _ _).trans (add_le_add (h1.1 i t h) (h2.1 i t h)), fun i t h hi => ?_, fun i t h => ?_⟩
 ·rw [add_div, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h1.2.1 i t h hi) (h2.2.1 i t h hi))
 ·rw [add_div, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h1.2.2 i t h) (h2.2.2 i t h))
lemma mul_diff {a a' b b' C D m : ℝ} (hm : 0 ≤ m) (h1 : |a'| ≤ C) (h2 : |b| ≤ D)
  (h3 : |a' - a| ≤ C / m) (h4 : |b' - b| ≤ D / m) : |a' * b' - a * b| ≤ 2 * C * D / m := by
 have e : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
 have hC : 0 ≤ C := (abs_nonneg _).trans h1
 have hD : 0 ≤ D := (abs_nonneg _).trans h2
 rw [e]
 calc |a' * (b' - b) + (a' - a) * b| ≤ |a'| * |b' - b| + |a' - a| * |b| := by
       rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  _ ≤ C * (D / m) + (C / m) * D := by gcongr
  _ = _ := by ring
lemma Gd.mul {φ ψ : ℕ → ℕ → ℕ → ℝ} (h1 : Gd φ) (h2 : Gd ψ) : Gd (fun m i t => φ m i t * ψ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 obtain ⟨D, hD, h2⟩ := h2 r hr
 refine ⟨2 * C * D, by positivity, ?_⟩
 filter_upwards [h1, h2] with m h1 h2
 refine ⟨fun i t h => ?_, fun i t h hi => ?_, fun i t h => ?_⟩
 ·rw [abs_mul]
  calc _ ≤ C * D := mul_le_mul (h1.1 i t h) (h2.1 i t h) (abs_nonneg _) hC.le
   _ ≤ _ := by nlinarith [mul_pos hC hD]
 ·exact mul_diff (Nat.cast_nonneg _) (h1.1 _ _ (h.right hi)) (h2.1 _ _ h) (h1.2.1 i t h hi) (h2.2.1 i t h hi)
 ·exact mul_diff (Nat.cast_nonneg _) (h1.1 _ _ h) (h2.1 _ _ h.left) (h1.2.2 i t h) (h2.2.2 i t h)
lemma Gd.neg {φ : ℕ → ℕ → ℕ → ℝ} (h1 : Gd φ) : Gd (fun m i t => - φ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 refine ⟨C, hC, h1.mono fun m h => ⟨fun i t hi => ?_, fun i t hi h2 => ?_, fun i t hi => ?_⟩⟩
 ·rw [abs_neg]; exact h.1 i t hi
 ·rw [← neg_sub', abs_neg]; exact h.2.1 i t hi h2
 ·rw [← neg_sub', abs_neg]; exact h.2.2 i t hi
lemma Gd.sub {φ ψ : ℕ → ℕ → ℕ → ℝ} (h1 : Gd φ) (h2 : Gd ψ) : Gd (fun m i t => φ m i t - ψ m i t) := by
 simpa only [sub_eq_add_neg] using h1.add h2.neg
lemma Dv.add {φ ψ χ φ' ψ' χ' : ℕ → ℕ → ℕ → ℝ} (h1 : Dv φ ψ χ) (h2 : Dv φ' ψ' χ') :
  Dv (fun m i t => φ m i t + φ' m i t) (fun m i t => ψ m i t + ψ' m i t) (fun m i t => χ m i t + χ' m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 obtain ⟨D, hD, h2⟩ := h2 r hr
 refine ⟨C + D, by positivity, ?_⟩
 filter_upwards [h1, h2] with m h1 h2
 refine ⟨fun i t h hi => ?_, fun i t h => ?_⟩
 ·have := (abs_add_le _ _).trans (add_le_add (h1.1 i t h hi) (h2.1 i t h hi))
  rw [← add_div] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring
 ·have := (abs_add_le _ _).trans (add_le_add (h1.2 i t h) (h2.2 i t h))
  rw [← add_div] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring
lemma Dv.smul {φ ψ χ : ℕ → ℕ → ℕ → ℝ} (h1 : Dv φ ψ χ) {β : ℕ → ℝ} {D : ℝ} (hβ : ∀ᶠ m in UU, |β m| ≤ D) :
  Dv (fun m i t => β m * φ m i t) (fun m i t => β m * ψ m i t) (fun m i t => β m * χ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 refine ⟨(|D| + 1) * C, by positivity, ?_⟩
 filter_upwards [h1, hβ] with m h1 h2
 have h2' : |β m| ≤ |D| + 1 := by linarith [le_abs_self D]
 refine ⟨fun i t h hi => ?_, fun i t h => ?_⟩
 ·have e : β m * φ m (i+1) t - β m * φ m i t - β m * ψ m i t / m
    = β m * (φ m (i+1) t - φ m i t - ψ m i t / m) := by ring
  rw [e, abs_mul, mul_div_assoc]
  exact mul_le_mul h2' (h1.1 i t h hi) (abs_nonneg _) (by positivity)
 ·have e : β m * φ m i (t+1) - β m * φ m i t - β m * χ m i t / m
    = β m * (φ m i (t+1) - φ m i t - χ m i t / m) := by ring
  rw [e, abs_mul, mul_div_assoc]
  exact mul_le_mul h2' (h1.2 i t h) (abs_nonneg _) (by positivity)
lemma exp_taylor {x d e C D M : ℝ} (hx : |x| ≤ C) (hd : |d| ≤ C / M) (hM : 1 ≤ M) (hCM : C ≤ M)
  (he : |d - e / M| ≤ D / M^2) :
  |Real.exp (x + d) - Real.exp x - Real.exp x * e / M| ≤ Real.exp C * (C^2 + D) / M^2 := by
 have hM0 : 0 < M := by linarith
 have hC : 0 ≤ C := (abs_nonneg _).trans hx
 have hd1 : |d| ≤ 1 := hd.trans (by rw [div_le_one hM0]; exact hCM)
 have h1 := Real.abs_exp_sub_one_sub_id_le hd1
 have hxC : Real.exp x ≤ Real.exp C := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
 have e1 : Real.exp (x + d) - Real.exp x - Real.exp x * e / M
   = Real.exp x * ((Real.exp d - 1 - d) + (d - e / M)) := by rw [Real.exp_add]; ring
 rw [e1, abs_mul, abs_of_pos (Real.exp_pos x), mul_div_assoc, add_div]
 have h2 : d^2 ≤ C^2 / M^2 := by
  rw [← div_pow, ← sq_abs d]; gcongr
 apply mul_le_mul hxC _ (abs_nonneg _) (Real.exp_pos _).le
 exact (abs_add_le _ _).trans (add_le_add (h1.trans h2) he)
lemma Dv.exp {φ ψ χ : ℕ → ℕ → ℕ → ℝ} (h1 : Dv φ ψ χ) (hg : Gd φ) :
  Dv (fun m i t => Real.exp (φ m i t)) (fun m i t => Real.exp (φ m i t) * ψ m i t)
   (fun m i t => Real.exp (φ m i t) * χ m i t) := by
 intro r hr
 obtain ⟨D, hD, h1⟩ := h1 r hr
 obtain ⟨C, hC, h2⟩ := hg r hr
 refine ⟨Real.exp C * (C^2 + D), by positivity, ?_⟩
 filter_upwards [h1, h2, UU_geR 1, UU_geR C] with m h1 h2 h3 h4
 refine ⟨fun i t h hi => ?_, fun i t h => ?_⟩
 ·have := exp_taylor (h2.1 i t h) (h2.2.1 i t h hi) h3 h4 (h1.1 i t h hi)
  rwa [add_sub_cancel] at this
 ·have := exp_taylor (h2.1 i t h.left) (h2.2.2 i t h) h3 h4 (h1.2 i t h)
  rwa [add_sub_cancel] at this
lemma Gd.exp {φ : ℕ → ℕ → ℕ → ℝ} (hg : Gd φ) : Gd (fun m i t => Real.exp (φ m i t)) := by
 intro r hr
 obtain ⟨C, hC, h2⟩ := hg r hr
 refine ⟨Real.exp C * (2 * C + 1), by positivity, ?_⟩
 have key : ∀ x y M : ℝ, 1 ≤ M → C ≤ M → |x| ≤ C → |y - x| ≤ C / M →
   |Real.exp y - Real.exp x| ≤ Real.exp C * (2 * C + 1) / M := by
  intro x y M hM hCM hx hd
  have hM0 : 0 < M := by linarith
  have hd1 : |y - x| ≤ 1 := hd.trans (by rw [div_le_one hM0]; exact hCM)
  have h1 := Real.abs_exp_sub_one_le hd1
  have hxC : Real.exp x ≤ Real.exp C := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have e1 : Real.exp y - Real.exp x = Real.exp x * (Real.exp (y - x) - 1) := by
   rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e1, abs_mul, abs_of_pos (Real.exp_pos x), mul_div_assoc]
  apply mul_le_mul hxC _ (abs_nonneg _) (Real.exp_pos _).le
  calc _ ≤ 2 * |y - x| := h1
   _ ≤ 2 * (C / M) := by gcongr
   _ = 2 * C / M := by ring
   _ ≤ _ := by gcongr; linarith
 filter_upwards [h2, UU_geR 1, UU_geR C] with m h2 h3 h4
 refine ⟨fun i t h => ?_, fun i t h hi => ?_, fun i t h => ?_⟩
 ·rw [abs_of_pos (Real.exp_pos _)]
  have := Real.exp_le_exp.mpr ((le_abs_self _).trans (h2.1 i t h))
  nlinarith [Real.exp_pos C]
 ·exact key _ _ _ h3 h4 (h2.1 i t h) (h2.2.1 i t h hi)
 ·exact key _ _ _ h3 h4 (h2.1 i t h.left) (h2.2.2 i t h)
lemma taylor_fwd {f g : ℕ → ℝ} {C M : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (a n : ℕ)
  (h1 : ∀ k, a ≤ k → k < a + n → |f (k+1) - f k - g k / M| ≤ C / M^2)
  (h2 : ∀ k, a ≤ k → k < a + n → |g (k+1) - g k| ≤ C / M) :
  |g (a+n) - g a| ≤ C * (n / M) ∧ |f (a+n) - f a - (n / M) * g a| ≤ C * (n / M)^2 := by
 induction n with
 | zero => simp
 | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih (fun k h h' => h1 k h (by omega)) (fun k h h' => h2 k h (by omega))
  have e1 := h1 (a+n) (by omega) (by omega)
  have e2 := h2 (a+n) (by omega) (by omega)
  rw [← add_assoc]
  push_cast
  constructor
  ·have : g (a+n+1) - g a = (g (a+n+1) - g (a+n)) + (g (a+n) - g a) := by ring
   rw [this]
   refine (abs_add_le _ _).trans ((add_le_add e2 ih1).trans (le_of_eq (by ring)))
  ·have : f (a+n+1) - f a - ((n:ℝ)+1) / M * g a = (f (a+n+1) - f (a+n) - g (a+n) / M)
     + ((f (a+n) - f a - (n / M) * g a) + (1/M) * (g (a+n) - g a)) := by ring
   rw [this]
   have h3 : |(1/M) * (g (a+n) - g a)| ≤ (1/M) * (C * (n / M)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1/M)]; gcongr
   refine (abs_add_le _ _).trans ((add_le_add e1 ((abs_add_le _ _).trans (add_le_add ih2 h3))).trans ?_)
   have : C * (((n:ℝ)+1) / M)^2 - (C / M^2 + (C * (n / M)^2 + 1/M * (C * (n / M)))) = C * n / M^2 := by
    field_simp; ring
   have h4 : 0 ≤ C * n / M^2 := by positivity
   linarith
lemma taylor_1d {f g : ℕ → ℝ} {C M : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (a b : ℕ)
  (h1 : ∀ k, min a b ≤ k → k < max a b → |f (k+1) - f k - g k / M| ≤ C / M^2)
  (h2 : ∀ k, min a b ≤ k → k < max a b → |g (k+1) - g k| ≤ C / M) :
  |g b - g a| ≤ C * |(b - a : ℝ) / M| ∧
  |f b - f a - ((b - a : ℝ) / M) * g a| ≤ 2 * C * |(b - a : ℝ) / M|^2 := by
 rcases le_total a b with h | h
 ·obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [min_eq_left h, max_eq_right h] at h1 h2
  obtain ⟨k1, k2⟩ := taylor_fwd hM hC a n h1 h2
  have e : ((a + n : ℕ) - a : ℝ) / M = n / M := by push_cast; ring
  rw [e, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) / M)]
  refine ⟨k1, k2.trans ?_⟩
  have : 0 ≤ C * ((n:ℝ) / M)^2 := by positivity
  linarith
 ·obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [min_eq_right h, max_eq_left h] at h1 h2
  obtain ⟨k1, k2⟩ := taylor_fwd hM hC b n h1 h2
  have e : ((b : ℝ) - (b + n : ℕ)) / M = - (n / M) := by push_cast; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) / M)]
  refine ⟨by rw [abs_sub_comm]; exact k1, ?_⟩
  have e2 : f b - f (b+n) - -((n:ℝ) / M) * g (b+n)
    = -(f (b+n) - f b - (n / M) * g b) + (n / M) * (g (b+n) - g b) := by ring
  rw [e2]
  have h3 : |((n:ℝ)/M) * (g (b+n) - g b)| ≤ ((n:ℝ)/M) * (C * (n / M)) := by
   rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/M)]; gcongr
  have k3 : |-(f (b+n) - f b - (n / M) * g b)| ≤ C * (n / M)^2 := by rw [abs_neg]; exact k2
  exact (abs_add_le _ _).trans ((add_le_add k3 h3).trans (le_of_eq (by ring)))
end
noncomputable section
open Topology Finset
def Reg (r x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ r ≤ max x (1 - y)
lemma Reg.mono {r r' x y : ℝ} (h : Reg r x y) (hr : r' ≤ r) : Reg r' x y :=
 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hr.trans h.2.2.2.2⟩
def LL (φ : ℕ → ℕ → ℕ → ℝ) (x y : ℝ) : ℝ := UL (fun m => φ m ⌊x * m⌋₊ ⌊y * m⌋₊)
def T1 (f fx fy : ℝ → ℝ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' : ℝ,
 Reg r x y → Reg r x' y' →
  |f x' y' - f x y - (x' - x) * fx x y - (y' - y) * fy x y| ≤ C * (|x' - x| + |y' - y|)^2
def Lpz (f : ℝ → ℝ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' : ℝ,
 Reg r x y → Reg r x' y' →
  |f x y| ≤ C ∧ |f x' y' - f x y| ≤ C * (|x' - x| + |y' - y|)
lemma hor {φ ψ : ℕ → ℕ → ℝ} {r C : ℝ} {m : ℕ} (hm : 0 < m) (hC : 0 ≤ C) {i i' t : ℕ}
  (h : RI r m i t) (h' : RI r m i' t)
  (h1 : ∀ i t, RI r m i t → i + 1 ≤ m → |φ (i+1) t - φ i t - ψ i t / m| ≤ C / (m:ℝ)^2)
  (h2 : ∀ i t, RI r m i t → i + 1 ≤ m → |ψ (i+1) t - ψ i t| ≤ C / m) :
  |ψ i' t - ψ i t| ≤ C * |((i':ℝ) - i) / m| ∧
  |φ i' t - φ i t - (((i':ℝ) - i) / m) * ψ i t| ≤ 2 * C * |((i':ℝ) - i) / m|^2 := by
 have hk : ∀ k, min i i' ≤ k → k < max i i' → RI r m k t ∧ k + 1 ≤ m := by
  intro k hk1 hk2
  have hmx : max i i' ≤ m := max_le h.1 h'.1
  refine ⟨?_, by omega⟩
  rcases le_total i i' with hh | hh
  ·exact h.mid h' (by rw [min_eq_left hh] at hk1; exact hk1) (by rw [max_eq_right hh] at hk2; exact hk2.le)
  ·exact h'.mid h (by rw [min_eq_right hh] at hk1; exact hk1) (by rw [max_eq_left hh] at hk2; exact hk2.le)
 exact taylor_1d (f := fun k => φ k t) (g := fun k => ψ k t) (Nat.cast_pos.mpr hm) hC i i'
  (fun k hk1 hk2 => h1 k t (hk k hk1 hk2).1 (hk k hk1 hk2).2)
  (fun k hk1 hk2 => h2 k t (hk k hk1 hk2).1 (hk k hk1 hk2).2)
lemma ver {φ χ : ℕ → ℕ → ℝ} {r C : ℝ} {m : ℕ} (hm : 0 < m) (hC : 0 ≤ C) {i t t' : ℕ}
  (h : RI r m i t) (h' : RI r m i t')
  (h1 : ∀ i t, RI r m i (t+1) → |φ i (t+1) - φ i t - χ i t / m| ≤ C / (m:ℝ)^2)
  (h2 : ∀ i t, RI r m i (t+1) → |χ i (t+1) - χ i t| ≤ C / m) :
  |χ i t' - χ i t| ≤ C * |((t':ℝ) - t) / m| ∧
  |φ i t' - φ i t - (((t':ℝ) - t) / m) * χ i t| ≤ 2 * C * |((t':ℝ) - t) / m|^2 := by
 have hk : ∀ k, min t t' ≤ k → k < max t t' → RI r m i (k+1) := by
  intro k hk1 hk2
  rcases le_total t t' with hh | hh
  ·rw [max_eq_right hh] at hk2; exact h'.down hk2
  ·rw [max_eq_left hh] at hk2; exact h.down hk2
 exact taylor_1d (f := fun k => φ i k) (g := fun k => χ i k) (Nat.cast_pos.mpr hm) hC t t'
  (fun k hk1 hk2 => h1 i k (hk k hk1 hk2)) (fun k hk1 hk2 => h2 i k (hk k hk1 hk2))
lemma corner {r : ℝ} {m i t i' t' : ℕ} (h : RI r m i t) (h' : RI r m i' t') :
  RI r m i' t ∨ RI r m i t' := by
 unfold RI at *
 obtain ⟨a1, a2, a3⟩ := h
 obtain ⟨b1, b2, b3⟩ := h'
 rcases le_max_iff.mp a3 with h | h
 ·right; exact ⟨a1, b2, h.trans (le_max_left _ _)⟩
 ·left; exact ⟨b1, a2, h.trans (le_max_right _ _)⟩
lemma two_step {A0 A1 A2 a b0 b1 dx dy C : ℝ} (hC : 0 ≤ C)
  (h1 : |A1 - A0 - dx * a| ≤ 2 * C * |dx|^2) (h2 : |A2 - A1 - dy * b1| ≤ 2 * C * |dy|^2)
  (h3 : |b1 - b0| ≤ C * |dx|) : |A2 - A0 - dx * a - dy * b0| ≤ 2 * C * (|dx| + |dy|)^2 := by
 have e : A2 - A0 - dx * a - dy * b0 = (A1 - A0 - dx * a) + ((A2 - A1 - dy * b1) + dy * (b1 - b0)) := by ring
 rw [e]
 have h4 : |dy * (b1 - b0)| ≤ |dy| * (C * |dx|) := by rw [abs_mul]; gcongr
 refine (abs_add_le _ _).trans ((add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h4))).trans ?_)
 have : 0 ≤ C * (|dx| * |dy|) := by positivity
 nlinarith
lemma Gd.lip {φ : ℕ → ℕ → ℕ → ℝ} (hg : Gd φ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in UU,
  ∀ i t i' t', RI r m i t → RI r m i' t' →
   |φ m i' t' - φ m i t| ≤ C * (|((i':ℝ) - i) / m| + |((t':ℝ) - t) / m|) := by
 obtain ⟨C, hC, h⟩ := hg r hr
 refine ⟨C, hC, ?_⟩
 filter_upwards [h, UU_ge 1] with m h hm
 intro i t i' t' h1 h2
 have H : ∀ i i' t, RI r m i t → RI r m i' t → |φ m i' t - φ m i t| ≤ C * |((i':ℝ) - i) / m| := by
  intro i i' t k1 k2
  refine (hor (φ := fun i t => ∑ k ∈ range i, φ m k t / m) (ψ := φ m) hm hC.le k1 k2 ?_ h.2.1).1
  intro i t _ _
  rw [sum_range_succ, add_sub_cancel_left, sub_self, abs_zero]; positivity
 have V : ∀ i t t', RI r m i t → RI r m i t' → |φ m i t' - φ m i t| ≤ C * |((t':ℝ) - t) / m| := by
  intro i t t' k1 k2
  refine (ver (φ := fun i t => ∑ k ∈ range t, φ m i k / m) (χ := φ m) hm hC.le k1 k2 ?_ h.2.2).1
  intro i t _
  rw [sum_range_succ, add_sub_cancel_left, sub_self, abs_zero]; positivity
 rcases corner h1 h2 with hc | hc
 ·have e1 := H i i' t h1 hc
  have e2 := V i' t t' hc h2
  have := abs_sub_le (φ m i' t') (φ m i' t) (φ m i t)
  linarith
 ·have e1 := V i t t' h1 hc
  have e2 := H i i' t' hc h2
  have := abs_sub_le (φ m i' t') (φ m i t') (φ m i t)
  linarith
lemma Dv.taylor {φ ψ χ : ℕ → ℕ → ℕ → ℝ} (hd : Dv φ ψ χ) (hψ : Gd ψ) (hχ : Gd χ) {r : ℝ} (hr : 0 < r) :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in UU, ∀ i t i' t', RI r m i t → RI r m i' t' →
   |φ m i' t' - φ m i t - (((i':ℝ) - i) / m) * ψ m i t - (((t':ℝ) - t) / m) * χ m i t|
    ≤ C * (|((i':ℝ) - i) / m| + |((t':ℝ) - t) / m|)^2 := by
 obtain ⟨C1, hC1, h1⟩ := hd r hr
 obtain ⟨C2, hC2, h2⟩ := hψ r hr
 obtain ⟨C3, hC3, h3⟩ := hχ r hr
 set C := C1 + C2 + C3 with hCdef
 have hC : 0 < C := by positivity
 refine ⟨2 * C, by positivity, ?_⟩
 filter_upwards [h1, h2, h3, UU_ge 1] with m h1 h2 h3 hm
 have hm' : (0:ℝ) < m := by exact_mod_cast hm
 have L1 : ∀ {z : ℝ}, z ≤ C1 / (m:ℝ)^2 → z ≤ C / (m:ℝ)^2 := fun h => h.trans (by gcongr; linarith)
 have L2 : ∀ {z : ℝ}, z ≤ C2 / m → z ≤ C / m := fun h => h.trans (by gcongr; linarith)
 have L3 : ∀ {z : ℝ}, z ≤ C3 / m → z ≤ C / m := fun h => h.trans (by gcongr; linarith)
 intro i t i' t' k1 k2
 rcases corner k1 k2 with hc | hc
 ·have a1 := hor (φ := φ m) (ψ := ψ m) hm hC.le k1 hc (fun i t a b => L1 (h1.1 i t a b)) (fun i t a b => L2 (h2.2.1 i t a b))
  have a2 := ver (φ := φ m) (χ := χ m) hm hC.le hc k2 (fun i t a => L1 (h1.2 i t a)) (fun i t a => L3 (h3.2.2 i t a))
  have a3 := (hor (φ := fun i t => ∑ k ∈ range i, χ m k t / m) (ψ := χ m) hm hC.le k1 hc (by
   intro i t _ _
   rw [sum_range_succ, add_sub_cancel_left, sub_self, abs_zero]; positivity) (fun i t a b => L3 (h3.2.1 i t a b))).1
  exact two_step hC.le a1.2 a2.2 a3
 ·have a1 := ver (φ := φ m) (χ := χ m) hm hC.le k1 hc (fun i t a => L1 (h1.2 i t a)) (fun i t a => L3 (h3.2.2 i t a))
  have a2 := hor (φ := φ m) (ψ := ψ m) hm hC.le hc k2 (fun i t a b => L1 (h1.1 i t a b)) (fun i t a b => L2 (h2.2.1 i t a b))
  have a3 := (ver (φ := fun i t => ∑ k ∈ range t, ψ m i k / m) (χ := ψ m) hm hC.le k1 hc (by
   intro i t _
   rw [sum_range_succ, add_sub_cancel_left, sub_self, abs_zero]; positivity) (fun i t a => L2 (h2.2.2 i t a))).1
  have := two_step hC.le a1.2 a2.2 a3
  rw [add_comm (|((t':ℝ) - t) / m|)] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring
lemma floor_ratio {x : ℝ} (hx : 0 ≤ x) : Filter.Tendsto (fun m : ℕ => ((⌊x * m⌋₊ : ℕ) : ℝ) / m) UU (𝓝 x) :=
 ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).mono_left UU_le
lemma Reg.ri {r x y : ℝ} (hr : 0 < r) (h : Reg r x y) : ∀ᶠ m : ℕ in UU, RI (r/2) m ⌊x * m⌋₊ ⌊y * m⌋₊ := by
 obtain ⟨a1, a2, a3, a4, a5⟩ := h
 filter_upwards [UU_geR (2 / r), UU_ge 1] with m hm hm1
 have hm' : (0:ℝ) < m := by exact_mod_cast hm1
 rw [div_le_iff₀ hr] at hm
 have b1 : (⌊x * m⌋₊ : ℝ) ≤ x * m := Nat.floor_le (by positivity)
 have b2 : (⌊y * m⌋₊ : ℝ) ≤ y * m := Nat.floor_le (by positivity)
 have b3 : x * m < ⌊x * m⌋₊ + 1 := Nat.lt_floor_add_one _
 refine ⟨?_, ?_, ?_⟩
 ·have : (⌊x * m⌋₊ : ℝ) ≤ m := b1.trans (by nlinarith)
  exact_mod_cast this
 ·have : (⌊y * m⌋₊ : ℝ) ≤ m := b2.trans (by nlinarith)
  exact_mod_cast this
 ·rcases le_max_iff.mp a5 with h | h
  ·refine le_max_of_le_left ?_
   nlinarith
  ·refine le_max_of_le_right ?_
   nlinarith
lemma Gd.tendsto {φ : ℕ → ℕ → ℕ → ℝ} (hg : Gd φ) {r x y : ℝ} (hr : 0 < r) (h : Reg r x y) :
  Filter.Tendsto (fun m => φ m ⌊x * m⌋₊ ⌊y * m⌋₊) UU (𝓝 (LL φ x y)) := by
 obtain ⟨C, hC, hb⟩ := hg (r/2) (by positivity)
 apply UL_tendsto (C := C)
 filter_upwards [hb, h.ri hr] with m h1 h2
 exact h1.1 _ _ h2
lemma Gd.tendsto' {φ : ℕ → ℕ → ℕ → ℝ} (hg : Gd φ) {r x y : ℝ} (hr : 0 < r) (h : Reg r x y) {I T : ℕ → ℕ}
  (hI : Filter.Tendsto (fun m : ℕ => (I m : ℝ) / m) UU (𝓝 x))
  (hT : Filter.Tendsto (fun m : ℕ => (T m : ℝ) / m) UU (𝓝 y))
  (hR : ∀ᶠ m in UU, RI (r/2) m (I m) (T m)) :
  Filter.Tendsto (fun m => φ m (I m) (T m)) UU (𝓝 (LL φ x y)) := by
 obtain ⟨C, hC, hb⟩ := hg.lip (r := r/2) (by positivity)
 have h0 := hg.tendsto hr h
 have h1 : Filter.Tendsto (fun m => φ m (I m) (T m) - φ m ⌊x * m⌋₊ ⌊y * m⌋₊) UU (𝓝 0) := by
  have h2 : Filter.Tendsto (fun m : ℕ => C * (|(I m : ℝ) / m - (⌊x * m⌋₊ : ℝ) / m| + |(T m : ℝ) / m - (⌊y * m⌋₊ : ℝ) / m|)) UU (𝓝 0) := by
   have := (((hI.sub (floor_ratio h.1)).abs).add ((hT.sub (floor_ratio h.2.2.1)).abs)).const_mul C
   simpa using this
  apply squeeze_zero_norm' _ h2
  filter_upwards [hb, h.ri hr, hR] with m k1 k2 k3
  rw [Real.norm_eq_abs, ← sub_div, ← sub_div]
  exact k1 _ _ _ _ k2 k3
 have := h1.add h0
 simpa using this
lemma Dv.T1 {φ ψ χ : ℕ → ℕ → ℕ → ℝ} (hd : Dv φ ψ χ) (hφ : Gd φ) (hψ : Gd ψ) (hχ : Gd χ) :
  T1 (LL φ) (LL ψ) (LL χ) := by
 intro r hr
 obtain ⟨C, hC, h⟩ := hd.taylor hψ hχ (r := r/2) (by positivity)
 refine ⟨C, hC, fun x y x' y' h1 h2 => ?_⟩
 have fx := (floor_ratio h2.1).sub (floor_ratio h1.1)
 have fy := (floor_ratio h2.2.2.1).sub (floor_ratio h1.2.2.1)
 have l := ((((hφ.tendsto hr h2).sub (hφ.tendsto hr h1)).sub (fx.mul (hψ.tendsto hr h1))).sub (fy.mul (hχ.tendsto hr h1))).abs
 have rr := ((fx.abs.add fy.abs).pow 2).const_mul C
 refine le_of_tendsto_of_tendsto l rr ?_
 filter_upwards [h, h1.ri hr, h2.ri hr] with m k1 k2 k3
 have := k1 _ _ _ _ k2 k3
 simpa only [sub_div] using this
lemma Gd.Lpz {φ : ℕ → ℕ → ℕ → ℝ} (hφ : Gd φ) : Lpz (LL φ) := by
 intro r hr
 obtain ⟨C, hC, h⟩ := hφ.lip (r := r/2) (by positivity)
 obtain ⟨D, hD, h'⟩ := hφ (r/2) (by positivity)
 refine ⟨C + D, by positivity, fun x y x' y' h1 h2 => ⟨?_, ?_⟩⟩
 ·refine le_of_tendsto (hφ.tendsto hr h1).abs ?_
  filter_upwards [h', h1.ri hr] with m k1 k2
  linarith [k1.1 _ _ k2]
 ·have fx := (floor_ratio h2.1).sub (floor_ratio h1.1)
  have fy := (floor_ratio h2.2.2.1).sub (floor_ratio h1.2.2.1)
  have l := ((hφ.tendsto hr h2).sub (hφ.tendsto hr h1)).abs
  have rr := (fx.abs.add fy.abs).const_mul (C + D)
  refine le_of_tendsto_of_tendsto l rr ?_
  filter_upwards [h, h1.ri hr, h2.ri hr] with m k1 k2 k3
  have := k1 _ _ _ _ k2 k3
  simp only [sub_div] at this
  refine this.trans ?_
  gcongr; linarith
lemma LL_eq {φ : ℕ → ℕ → ℕ → ℝ} {x y z : ℝ}
  (h : Filter.Tendsto (fun m => φ m ⌊x * m⌋₊ ⌊y * m⌋₊) UU (𝓝 z)) : LL φ x y = z := UL_eq h
lemma floor_one (m : ℕ) : ⌊(1:ℝ) * m⌋₊ = m := by simp
lemma floor_zero' (m : ℕ) : ⌊(0:ℝ) * m⌋₊ = 0 := by simp
lemma reg_of {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) (h : 0 < x ∨ y < 1) :
  Reg (max x (1 - y)) x y ∧ 0 < max x (1 - y) :=
 ⟨⟨h0, h1, h2, h3, le_rfl⟩, by rcases h with h | h; exacts [lt_max_of_lt_left h, lt_max_of_lt_right (by linarith)]⟩
end
noncomputable section
open Topology Finset
def vE (m : ℕ) (u : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ := Ue m u (i : ℤ) ((m : ℤ) - t)
def pE (m : ℕ) (u : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ := FP m (Ue m u) ((i : ℤ) - 1) ((m : ℤ) - t)
def qE (m : ℕ) (B : ℝ) (u : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ := -FQ m B (Ue m u) (i : ℤ) ((m : ℤ) - t)
def cE (m : ℕ) (lam : ℝ) (u : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ := √lam * Real.cosh (vE m u i t)
def sE (m : ℕ) (lam : ℝ) (u : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ := √lam * Real.sinh (vE m u i t)
lemma vE_x {m : ℕ} (hm : 0 < m) (u : ℕ → ℕ → ℝ) (i t : ℕ) :
  vE m u (i+1) t - vE m u i t = pE m u (i+1) t / m := by
 have hm' : (m : ℝ) ≠ 0 := by positivity
 unfold vE pE FP
 push_cast
 rw [add_sub_cancel_right]
 field_simp
lemma vE_y {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 < B) (u : ℕ → ℕ → ℝ) (i t : ℕ) :
  vE m u i (t+1) - vE m u i t = B * qE m B u i (t+1) / m := by
 have hm' : (m : ℝ) ≠ 0 := by positivity
 unfold vE qE FQ
 push_cast
 rw [show (m : ℤ) - (t + 1) + 1 = m - t by ring]
 field_simp
 ring
lemma vE_eq {m i t : ℕ} {K B lam : ℝ} {u : ℕ → ℕ → ℝ} (h : DiscSol m K B lam u) (hm : 2 ≤ m) (hB : 0 < B)
  (hK : ∀ i j, i ≤ m → j ≤ m → u i j ≤ K) (hi : i ≤ m) (ht : t ≤ m) (h0 : 0 < i ∨ t < m) :
  B * (pE m u (i+1) t - pE m u i t) + (qE m B u i (t+1) - qE m B u i t)
   = -(B / m * (cE m lam u i t * sE m lam u i t)) := by
 have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 have e := h.Ue_eq hm hK (i := (i : ℤ)) (j := (m : ℤ) - t) (by omega) (by omega) (by omega)
 have hl : √lam * √lam = lam := Real.mul_self_sqrt h.lam_pos.le
 have e2 : cE m lam u i t * sE m lam u i t = lam * (Real.sinh (2 * vE m u i t) / 2) := by
  unfold cE sE
  rw [Real.sinh_two_mul]
  calc _ = (√lam * √lam) * (Real.sinh (vE m u i t) * Real.cosh (vE m u i t)) := by ring
   _ = _ := by rw [hl]; ring
 rw [e2]
 unfold vE
 rw [← e]
 unfold LapR pE qE FP FQ
 push_cast
 rw [show (i : ℤ) + 1 - 1 = i by ring, show (i : ℤ) - 1 + 1 = i by ring, show (m : ℤ) - (t + 1) + 1 = m - t by ring,
  show (m : ℤ) - (t + 1) = m - t - 1 by ring]
 field_simp
 ring
structure Sq (B2 : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (B lam : ℕ → ℝ) : Prop where
 hB2 : 1 ≤ B2
 sol : ∀ᶠ m in UU, 1000 * B m ≤ m ∧ 1 ≤ B m ∧ B m ≤ B2 ∧ DiscSol m (9 / 10 * Real.log m + 400) (B m) (lam m) (u m)
section
variable {B2 : ℝ} {u : ℕ → ℕ → ℕ → ℝ} {B lam : ℕ → ℝ}
lemma Sq.Bbd (h : Sq B2 u B lam) : ∀ᶠ m in UU, |B m| ≤ B2 := by
 filter_upwards [h.sol] with m hm
 rw [abs_of_pos (by linarith [hm.2.1])]; exact hm.2.2.1
lemma Sq.K0 {m : ℕ} (hm : 1 ≤ m) : 0 ≤ 9 / 10 * Real.log m + 400 := by
 have := Real.log_nonneg (x := m) (by exact_mod_cast hm); positivity
lemma Sq.lam1 (h : Sq B2 u B lam) : ∀ᶠ m in UU, lam m ≤ 1 := by
 filter_upwards [h.sol, UU_ge 1] with m hm h1
 exact hm.2.2.2.lam_le_one h1 (Sq.K0 h1) (by linarith [hm.2.1])
lemma Sq.lambd (h : Sq B2 u B lam) : ∀ᶠ m in UU, |√(lam m)| ≤ 1 := by
 filter_upwards [h.lam1] with m hm
 rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]; simpa using hm
lemma Sq.bd (h : Sq B2 u B lam) {r : ℝ} (hr : 0 < r) : ∃ C r' : ℝ, 0 < C ∧ ∀ᶠ m in UU, ∀ i t : ℕ, RI r m i t →
  Bd m (B m) (3 * r' * m) C (Ue m (u m)) (i : ℤ) ((m : ℤ) - t) ∧
  Bd m (B m) (3 * r' * m) C (Ue m (u m)) ((i : ℤ) - 1) ((m : ℤ) - t) := by
 set r' := min (r / 6) (1 / 8) with hr'
 have hr0 : 0 < r' := lt_min (by positivity) (by norm_num)
 obtain ⟨C, hC, H⟩ := ext_bounds hr0 (min_le_right _ _) h.hB2
 refine ⟨C, r', hC, ?_⟩
 filter_upwards [h.sol, UU_geR (1000 * B2 / r'), UU_geR (2 / r), UU_ge 1] with m hm h1 h2 h3
 rw [div_le_iff₀ hr0] at h1
 rw [div_le_iff₀ hr] at h2
 obtain ⟨a1, a2, a3, a4⟩ := hm
 have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast h3
 have h3r : 3 * r' * m ≤ r * m / 2 := by
  have : r' ≤ r / 6 := min_le_left _ _
  nlinarith
 intro i t hit
 obtain ⟨b1, b2, b3⟩ := hit
 have b1' : (i : ℝ) ≤ m := by exact_mod_cast b1
 have b2' : (t : ℝ) ≤ m := by exact_mod_cast b2
 have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
 have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
 have key := H m _ (B m) (lam m) (u m) rfl a2 a3 (by nlinarith) a4
 have hj : |(((m : ℤ) - t : ℤ) : ℝ)| = m - t := by push_cast; rw [abs_of_nonneg (by linarith)]
 have hB : (m : ℝ) - t ≤ B m * (m - t) := by nlinarith
 constructor
 ·apply key
  refine ⟨?_, by rw [hj]; linarith, ?_⟩
  ·rw [Int.cast_natCast, abs_of_nonneg hi0]; linarith
  ·rw [hj, Int.cast_natCast, abs_of_nonneg hi0]
   rcases le_max_iff.1 b3 with h | h
   ·exact le_max_of_le_left (by nlinarith)
   ·exact le_max_of_le_right (by nlinarith)
 ·apply key
  have hc : (((i : ℤ) - 1 : ℤ) : ℝ) = i - 1 := by push_cast; ring
  refine ⟨?_, by rw [hj]; linarith, ?_⟩
  ·rw [hc, abs_le]; constructor <;> linarith
  ·rw [hj, hc]
   rcases le_max_iff.1 b3 with h | h
   ·exact le_max_of_le_left (le_trans (by nlinarith) (le_abs_self _))
   ·exact le_max_of_le_right (by nlinarith)
lemma Sq.gv (h : Sq B2 u B lam) : Gd (fun m => vE m (u m)) := by
 intro r hr
 obtain ⟨C, r', hC, H⟩ := h.bd hr
 refine ⟨C * (B2 + 1), by have := h.hB2; positivity, ?_⟩
 filter_upwards [H, h.sol, UU_ge 1] with m H hs hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have hB := hs.2.1
 have hBB := hs.2.2.1
 refine ⟨fun i t hi => ?_, fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·have := (H i t hi).1.b0
  unfold vE; nlinarith [h.hB2]
 ·rw [vE_x hm, abs_div, abs_of_pos hm0]
  have := (H i t hi).1.p0
  have e : pE m (u m) (i+1) t = FP m (Ue m (u m)) i ((m : ℤ) - t) := by
   unfold pE; push_cast; rw [add_sub_cancel_right]
  rw [e]; gcongr; nlinarith [h.hB2]
 ·rw [vE_y hm (by linarith : 0 < B m), abs_div, abs_of_pos hm0, abs_mul, abs_of_pos (by linarith : 0 < B m)]
  have := (H i (t+1) hi).1.q0
  have e : |qE m (B m) (u m) i (t+1)| = |FQ m (B m) (Ue m (u m)) i ((m : ℤ) - ((t+1 : ℕ) : ℤ))| := by
   unfold qE; rw [abs_neg]
  rw [e]
  apply div_le_div_of_nonneg_right _ hm0.le
  calc _ ≤ B2 * C := mul_le_mul hBB this (abs_nonneg _) (by linarith [h.hB2])
   _ ≤ _ := by nlinarith
lemma Sq.gp (h : Sq B2 u B lam) : Gd (fun m => pE m (u m)) := by
 intro r hr
 obtain ⟨C, r', hC, H⟩ := h.bd hr
 refine ⟨C, hC, ?_⟩
 filter_upwards [H] with m H
 refine ⟨fun i t hi => (H i t hi).2.p0, fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·have := (H i t hi).2.px
  unfold pE; push_cast
  rwa [show (i : ℤ) + 1 - 1 = i - 1 + 1 by ring]
 ·have := (H i (t+1) hi).2.py
  unfold pE
  rw [abs_sub_comm]
  push_cast at this ⊢
  rwa [show (m : ℤ) - (t + 1) + 1 = m - t by ring] at this
lemma Sq.gq (h : Sq B2 u B lam) : Gd (fun m => qE m (B m) (u m)) := by
 intro r hr
 obtain ⟨C, r', hC, H⟩ := h.bd hr
 refine ⟨C, hC, ?_⟩
 filter_upwards [H] with m H
 refine ⟨fun i t hi => ?_, fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·unfold qE; rw [abs_neg]; exact (H i t hi).1.q0
 ·have := (H i t hi).1.qx
  unfold qE; push_cast
  rwa [neg_sub_neg, abs_sub_comm]
 ·have := (H i (t+1) hi).1.qy
  unfold qE
  push_cast at this ⊢
  rw [show (m : ℤ) - (t + 1) + 1 = m - t by ring] at this
  rwa [neg_sub_neg]
lemma Sq.dv (h : Sq B2 u B lam) : Dv (fun m => vE m (u m)) (fun m => pE m (u m))
  (fun m i t => B m * qE m (B m) (u m) i t) := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h.gp r hr
 obtain ⟨D, hD, H'⟩ := h.gq r hr
 have hB2 := h.hB2
 refine ⟨C + B2 * D, by positivity, ?_⟩
 filter_upwards [H, H', h.sol, UU_ge 1] with m H H' hs hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have hB : 0 < B m := by linarith [hs.2.1]
 refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·rw [vE_x hm, ← sub_div, abs_div, abs_of_pos hm0, sq, ← div_div]
  gcongr
  refine (H.2.1 i t hi hi').trans ?_
  gcongr; nlinarith
 ·rw [vE_y hm hB, ← sub_div, ← mul_sub, abs_div, abs_of_pos hm0, sq, ← div_div, abs_mul, abs_of_pos hB]
  gcongr
  have := H'.2.2 i t hi
  calc _ ≤ B2 * (D / m) := by gcongr; exact hs.2.2.1
   _ = (B2 * D) / m := by ring
   _ ≤ _ := by gcongr; linarith
lemma Dv.congr {φ ψ χ φ' ψ' χ' : ℕ → ℕ → ℕ → ℝ} (h : Dv φ ψ χ) (h1 : ∀ m i t, φ' m i t = φ m i t)
  (h2 : ∀ m i t, ψ' m i t = ψ m i t) (h3 : ∀ m i t, χ' m i t = χ m i t) : Dv φ' ψ' χ' := by
 have e1 : φ' = φ := by funext m i t; exact h1 m i t
 have e2 : ψ' = ψ := by funext m i t; exact h2 m i t
 have e3 : χ' = χ := by funext m i t; exact h3 m i t
 rw [e1, e2, e3]; exact h
lemma Gd.congr {φ φ' : ℕ → ℕ → ℕ → ℝ} (h : Gd φ) (h1 : ∀ m i t, φ' m i t = φ m i t) : Gd φ' := by
 have e1 : φ' = φ := by funext m i t; exact h1 m i t
 rw [e1]; exact h
lemma Sq.gB (h : Sq B2 u B lam) : Gd (fun m _ _ => B m) := Gd.const h.Bbd
lemma Sq.gl (h : Sq B2 u B lam) : Gd (fun m _ _ => √(lam m)) := Gd.const h.lambd
lemma Gd.smul {φ : ℕ → ℕ → ℕ → ℝ} (h : Gd φ) (c : ℝ) : Gd (fun m i t => c * φ m i t) :=
 (Gd.const (β := fun _ => c) (C := |c|) (Filter.Eventually.of_forall fun _ => le_rfl)).mul h
lemma Sq.gc (h : Sq B2 u B lam) : Gd (fun m => cE m (lam m) (u m)) := by
 refine ((h.gl.mul ((h.gv.exp.add h.gv.neg.exp).smul (1/2)))).congr fun m i t => ?_
 unfold cE; rw [Real.cosh_eq]; ring
lemma Sq.gs (h : Sq B2 u B lam) : Gd (fun m => sE m (lam m) (u m)) := by
 refine ((h.gl.mul ((h.gv.exp.sub h.gv.neg.exp).smul (1/2)))).congr fun m i t => ?_
 unfold sE; rw [Real.sinh_eq]; ring
lemma Sq.dexp (h : Sq B2 u B lam) (k : ℝ) : Dv (fun m i t => Real.exp (k * vE m (u m) i t))
  (fun m i t => Real.exp (k * vE m (u m) i t) * (k * pE m (u m) i t))
  (fun m i t => Real.exp (k * vE m (u m) i t) * (k * (B m * qE m (B m) (u m) i t))) :=
 (h.dv.smul (β := fun _ => k) (D := |k|) (Filter.Eventually.of_forall fun _ => le_rfl)).exp (h.gv.smul k)
lemma Sq.dsh (h : Sq B2 u B lam) (a b k : ℝ) {β : ℕ → ℝ} {D : ℝ} (hβ : ∀ᶠ m in UU, |β m| ≤ D) :
  Dv (fun m i t => β m * (a * Real.exp (k * vE m (u m) i t) + b * Real.exp (-k * vE m (u m) i t)))
  (fun m i t => β m * (a * Real.exp (k * vE m (u m) i t) - b * Real.exp (-k * vE m (u m) i t)) * (k * pE m (u m) i t))
  (fun m i t => β m * (a * Real.exp (k * vE m (u m) i t) - b * Real.exp (-k * vE m (u m) i t)) * (k * (B m * qE m (B m) (u m) i t))) := by
 have h1 := (h.dexp k).smul (β := fun _ => a) (D := |a|) (Filter.Eventually.of_forall fun _ => le_rfl)
 have h2 := (h.dexp (-k)).smul (β := fun _ => b) (D := |b|) (Filter.Eventually.of_forall fun _ => le_rfl)
 exact ((h1.add h2).smul hβ).congr (fun _ _ _ => rfl) (fun _ _ _ => by ring) (fun _ _ _ => by ring)
lemma Sq.dc (h : Sq B2 u B lam) : Dv (fun m => cE m (lam m) (u m)) (fun m i t => sE m (lam m) (u m) i t * pE m (u m) i t)
  (fun m i t => B m * (sE m (lam m) (u m) i t * qE m (B m) (u m) i t)) := by
 refine (h.dsh (1/2) (1/2) 1 h.lambd).congr (fun m i t => ?_) (fun m i t => ?_) (fun m i t => ?_)
 ·unfold cE; rw [Real.cosh_eq]; ring_nf
 ·unfold sE; rw [Real.sinh_eq]; ring_nf
 ·unfold sE; rw [Real.sinh_eq]; ring_nf
lemma Sq.ds (h : Sq B2 u B lam) : Dv (fun m => sE m (lam m) (u m)) (fun m i t => cE m (lam m) (u m) i t * pE m (u m) i t)
  (fun m i t => B m * (cE m (lam m) (u m) i t * qE m (B m) (u m) i t)) := by
 refine (h.dsh (1/2) (-1/2) 1 h.lambd).congr (fun m i t => ?_) (fun m i t => ?_) (fun m i t => ?_)
 ·unfold sE; rw [Real.sinh_eq]; ring_nf
 ·unfold cE; rw [Real.cosh_eq]; ring_nf
 ·unfold cE; rw [Real.cosh_eq]; ring_nf
end
end
noncomputable section
open Topology Finset
abbrev St := ℝ × ℝ × ℝ × ℝ
def stX (h c1 c2 q : ℝ) (F : St) : St :=
 (F.1 + h * (-q * F.2.1 - c1 * F.2.2.1), F.2.1 + h * (q * F.1), F.2.2.1 + h * (c1 * F.1), F.2.2.2 + h * (c2 * F.1))
def stY (h B c1 c2 p : ℝ) (F : St) : St :=
 (F.1 + h * (B * (p * F.2.1)), F.2.1 + h * (B * (-p * F.1 - c2 * F.2.2.1)), F.2.2.1 + h * (B * (c2 * F.2.1)),
  F.2.2.2 + h * (B * (c1 * F.2.1)))
def nr (F : St) : ℝ := |F.1| + |F.2.1| + |F.2.2.1| + |F.2.2.2|
lemma nr_nonneg (F : St) : 0 ≤ nr F := by unfold nr; positivity
lemma nr_add (F G : St) : nr (F + G) ≤ nr F + nr G := by
 unfold nr
 have := abs_add_le F.1 G.1
 have := abs_add_le F.2.1 G.2.1
 have := abs_add_le F.2.2.1 G.2.2.1
 have := abs_add_le F.2.2.2 G.2.2.2
 simp only [Prod.fst_add, Prod.snd_add]
 linarith
def rowF (h : ℝ) (c1 c2 q : ℕ → ℕ → ℝ) (F0 : St) : ℕ → St
 | 0 => F0
 | i + 1 => stX h (c1 i 0) (c2 i 0) (q i 0) (rowF h c1 c2 q F0 i)
def fr (h B : ℝ) (c1 c2 p q : ℕ → ℕ → ℝ) (F0 : St) (i : ℕ) : ℕ → St
 | 0 => rowF h c1 c2 q F0 i
 | t + 1 => stY h B (c1 i t) (c2 i t) (p i t) (fr h B c1 c2 p q F0 i t)
lemma abs_tri {a b c : ℝ} : |a + b + c| ≤ |a| + |b| + |c| :=
 (abs_add_le _ _).trans (by linarith [abs_add_le a b])
lemma nr_stX {h c1 c2 q C : ℝ} (hh : 0 ≤ h) (h1 : |c1| ≤ C) (h2 : |c2| ≤ C) (hq : |q| ≤ C) (F : St) :
  nr (stX h c1 c2 q F) ≤ (1 + 3 * C * h) * nr F := by
 obtain ⟨a, b, d, g⟩ := F
 unfold nr stX
 dsimp only
 have hC : 0 ≤ C := (abs_nonneg _).trans h1
 have e1 : |a + h * (-q * b - c1 * d)| ≤ |a| + h * (C * |b| + C * |d|) := by
  have : a + h * (-q * b - c1 * d) = a + h * (-q * b) + h * (-c1 * d) := by ring
  rw [this]
  refine abs_tri.trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg hh]
  have : h * (|q| * |b|) ≤ h * (C * |b|) := by gcongr
  have : h * (|c1| * |d|) ≤ h * (C * |d|) := by gcongr
  linarith
 have e : ∀ x c : ℝ, |c| ≤ C → |x + h * (c * a)| ≤ |x| + h * (C * |a|) := by
  intro x c hc
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hh]
  gcongr
 have e2 := e b q hq
 have e3 := e d c1 h1
 have e4 := e g c2 h2
 have : 0 ≤ h * C * |b| := by positivity
 have : 0 ≤ h * C * |d| := by positivity
 have : 0 ≤ h * C * |g| := by positivity
 nlinarith
lemma nr_stY {h B B2 c1 c2 p C : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hB2 : B ≤ B2) (h1 : |c1| ≤ C) (h2 : |c2| ≤ C) (hp : |p| ≤ C) (F : St) :
  nr (stY h B c1 c2 p F) ≤ (1 + 3 * (B2 * C) * h) * nr F := by
 obtain ⟨a, b, d, g⟩ := F
 unfold nr stY
 dsimp only
 have hC : 0 ≤ C := (abs_nonneg _).trans h1
 have hB0 : 0 ≤ B2 := hB.trans hB2
 have e : ∀ x c y : ℝ, |c| ≤ C → |x + h * (B * (c * y))| ≤ |x| + h * (B2 * C * |y|) := by
  intro x c y hc
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hB, mul_assoc B2]
  gcongr
 have e2 : |b + h * (B * (-p * a - c2 * d))| ≤ |b| + h * (B2 * C * |a|) + h * (B2 * C * |d|) := by
  have : b + h * (B * (-p * a - c2 * d)) = (b + h * (B * (-p * a))) + h * (B * (-c2 * d)) := by ring
  rw [this]
  refine (e _ _ _ (by rwa [abs_neg])).trans ?_
  linarith [e b (-p) a (by rwa [abs_neg])]
 have e1 := e a p b hp
 have e3 := e d c2 b h2
 have e4 := e g c1 b h1
 have hBC : 0 ≤ B2 * C := by positivity
 have : 0 ≤ h * (B2 * C) * |a| := by positivity
 have : 0 ≤ h * (B2 * C) * |b| := by positivity
 have : 0 ≤ h * (B2 * C) * |d| := by positivity
 have : 0 ≤ h * (B2 * C) * |g| := by positivity
 nlinarith
set_option maxHeartbeats 4000000 in
lemma comm_bd {h B B2 C c1 c2 p q c1x c2x px c1y c2y qy : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hB : 0 < B) (hBB : B ≤ B2)
  (hB1 : 1 ≤ B2)
  (e : B * (px - p) + (qy - q) = -(B * h * (c1 * c2)))
  (b1 : |c1| ≤ C) (b2 : |c2| ≤ C) (bp : |p| ≤ C) (bq : |q| ≤ C)
  (dpx : |px - p| ≤ C * h) (dqy : |qy - q| ≤ C * h)
  (d2x : |c2x - c2| ≤ C * h) (d1x : |c1x - c1| ≤ C * h) (d1y : |c1y - c1| ≤ C * h) (d2y : |c2y - c2| ≤ C * h)
  (t1x : |c1x - c1 - c2 * p * h| ≤ C * h^2) (t2x : |c2x - c2 - c1 * p * h| ≤ C * h^2)
  (t1y : |c1y - c1 - B * (c2 * q) * h| ≤ C * h^2) (t2y : |c2y - c2 - B * (c1 * q) * h| ≤ C * h^2) (F : St) :
  nr (stY h B c1x c2x px (stX h c1 c2 q F) - stX h c1y c2y qy (stY h B c1 c2 p F))
   ≤ 4 * (B2 * (C + 2 * C^2)) * h^3 * nr F := by
 obtain ⟨a, b, d, g⟩ := F
 have hC : 0 ≤ C := (abs_nonneg _).trans b1
 set κ := B2 * (C + 2 * C^2) with hκ
 have hκ0 : 0 ≤ κ := by positivity
 have pr : ∀ x y : ℝ, |x| ≤ C → |y| ≤ C * h → |x * y| ≤ C^2 * h := by
  intro x y hx hy
  rw [abs_mul]
  calc _ ≤ C * (C * h) := by gcongr
   _ = _ := by ring
 have hC2 : 0 ≤ C^2 := by positivity
 have fin : ∀ z w : ℝ, |z| ≤ B2 * h^2 → |w| ≤ (C + 2 * C^2) * h → |z * w| ≤ κ * h^3 := by
  intro z w hz hw
  rw [abs_mul]
  calc _ ≤ (B2 * h^2) * ((C + 2 * C^2) * h) := by gcongr
   _ = _ := by ring
 have fin2 : ∀ z w : ℝ, |z| ≤ B2 * h → |w| ≤ (C + 2 * C^2) * h^2 → |z * w| ≤ κ * h^3 := by
  intro z w hz hw
  rw [abs_mul]
  calc _ ≤ (B2 * h) * ((C + 2 * C^2) * h^2) := by gcongr
   _ = _ := by ring
 have hBh2 : |B * h^2| ≤ B2 * h^2 := by rw [abs_of_pos (by positivity)]; gcongr
 have hBh : |B * h| ≤ B2 * h := by rw [abs_of_pos (by positivity)]; gcongr
 have hh2 : |h| ≤ B2 * h := by rw [abs_of_pos hh]; nlinarith
 have k3 : |B * h^2 * (px * q - qy * p)| ≤ κ * h^3 := by
  apply fin _ _ hBh2
  have : px * q - qy * p = q * (px - p) + (-p) * (qy - q) := by ring
  rw [this]
  have := (abs_add_le _ _).trans (add_le_add (pr _ _ bq dpx) (pr (-p) _ (by rwa [abs_neg]) dqy))
  nlinarith
 have small : ∀ x y : ℝ, |x| ≤ C → |y| ≤ C * h → |B * h^2 * (x * y)| ≤ κ * h^3 := by
  intro x y hx hy
  apply fin _ _ hBh2
  have := pr x y hx hy
  nlinarith [mul_nonneg hC hh.le, mul_nonneg hC2 hh.le]
 have big : ∀ x T y w : ℝ, |x| ≤ B2 * h → |T| ≤ C * h^2 → |y| ≤ C → |w| ≤ C * h → |x * (T - h * (y * w))| ≤ κ * h^3 := by
  intro x T y w hx hT hy hw
  apply fin2 _ _ hx
  have e1 : |h * (y * w)| ≤ h * (C^2 * h) := by rw [abs_mul, abs_of_pos hh]; gcongr; exact pr _ _ hy hw
  have : |T - h * (y * w)| ≤ |T| + |h * (y * w)| := abs_sub _ _
  nlinarith [mul_nonneg hC2 (sq_nonneg h)]
 have big' : ∀ x T y w : ℝ, |x| ≤ B2 * h → |T| ≤ C * h^2 → |y| ≤ C → |w| ≤ C * h → |h * (T - B * h * (y * w))| ≤ κ * h^3 := by
  intro x T y w hx hT hy hw
  have hh3 : |h| ≤ h := (abs_of_pos hh).le
  rw [abs_mul]
  have e1 : |B * h * (y * w)| ≤ B2 * h * (C^2 * h) := by rw [abs_mul]; gcongr; exact pr _ _ hy hw
  have : |T - B * h * (y * w)| ≤ |T| + |B * h * (y * w)| := abs_sub _ _
  calc _ ≤ h * (C * h^2 + B2 * h * (C^2 * h)) := by gcongr; linarith
   _ = (C + B2 * C^2) * h^3 := by ring
   _ ≤ _ := by
    rw [hκ]; gcongr
    nlinarith
 have k1 := small c2 (c1y - c1) b2 d1y
 have k2 := big' (B*h) _ c2 (qy - q) hBh t1y b2 dqy
 have k4 := small (-c1) (c2x - c2) (by rwa [abs_neg]) d2x
 have k5 := big (-(B*h)) _ c1 (px - p) (by rwa [abs_neg]) t2x b1 dpx
 have k6 := big (B*h) _ p (c1y - c1) hBh t2x bp d1y
 have k7 := big' (B*h) _ q (c2x - c2) hBh t1y bq d2x
 have k8 := big (B*h) _ p (c2y - c2) hBh t1x bp d2y
 have k9 := big' (B*h) _ q (c1x - c1) hBh t2y bq d1x
 have tri : ∀ x y z X Y Z : ℝ, |x| ≤ κ * h^3 → |y| ≤ κ * h^3 → |z| ≤ κ * h^3 →
   |x * X + y * Y + z * Z| ≤ κ * h^3 * (|X| + |Y| + |Z|) := by
  intro x y z X Y Z hx hy hz
  refine abs_tri.trans ?_
  rw [abs_mul, abs_mul, abs_mul, mul_add, mul_add]
  gcongr
 have r1 := tri _ _ _ b d a k1 k2 k3
 have r2 := tri _ _ _ a d b k4 k5 k3
 have r3 := tri _ _ _ b (-a) 0 k6 k7 k3
 have r4 := tri _ _ _ b (-a) 0 k8 k9 k3
 rw [abs_neg, abs_zero] at r3 r4
 unfold nr stX stY
 simp only [Prod.fst_sub, Prod.snd_sub]
 have E1 : (a + h * (-q * b - c1 * d) + h * (B * (px * (b + h * (q * a)))) -
   (a + h * (B * (p * b)) + h * (-qy * (b + h * (B * (-p * a - c2 * d))) - c1y * (d + h * (B * (c2 * b))))))
   = B * h^2 * (c2 * (c1y - c1)) * b + h * (c1y - c1 - B * (c2 * q) * h - B * h * (c2 * (qy - q))) * d + B * h^2 * (px * q - qy * p) * a := by
  linear_combination (h * b) * e
 have E2 : (b + h * (q * a) + h * (B * (-px * (a + h * (-q * b - c1 * d)) - c2x * (d + h * (c1 * a)))) -
   (b + h * (B * (-p * a - c2 * d)) + h * (qy * (a + h * (B * (p * b))))))
   = B * h^2 * (-c1 * (c2x - c2)) * a + -(B * h) * (c2x - c2 - c1 * p * h - h * (c1 * (px - p))) * d + B * h^2 * (px * q - qy * p) * b := by
  linear_combination (-h * a) * e
 have E3 : (d + h * (c1 * a) + h * (B * (c2x * (b + h * (q * a)))) -
   (d + h * (B * (c2 * b)) + h * (c1y * (a + h * (B * (p * b))))))
   = B * h * (c2x - c2 - c1 * p * h - h * (p * (c1y - c1))) * b + h * (c1y - c1 - B * (c2 * q) * h - B * h * (q * (c2x - c2))) * (-a) + B * h^2 * (px * q - qy * p) * 0 := by
  ring
 have E4 : (g + h * (c2 * a) + h * (B * (c1x * (b + h * (q * a)))) -
   (g + h * (B * (c1 * b)) + h * (c2y * (a + h * (B * (p * b))))))
   = B * h * (c1x - c1 - c2 * p * h - h * (p * (c2y - c2))) * b + h * (c2y - c2 - B * (c1 * q) * h - B * h * (q * (c1x - c1))) * (-a) + B * h^2 * (px * q - qy * p) * 0 := by
  ring
 rw [E1, E2, E3, E4]
 have hs : 0 ≤ κ * h^3 := by positivity
 have : 0 ≤ κ * h^3 * |g| := by positivity
 have : 0 ≤ κ * h^3 * |a| := by positivity
 have : 0 ≤ κ * h^3 * |b| := by positivity
 have : 0 ≤ κ * h^3 * |d| := by positivity
 nlinarith
end
noncomputable section
open Topology Finset
lemma gron {x : ℕ → ℝ} {D S x0 h : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (hh : 0 ≤ h) (hx0 : 0 ≤ x0) (h0 : x 0 ≤ x0) (n : ℕ)
  (hn : n * h ≤ 1) (step : ∀ k < n, x (k+1) ≤ (1 + D * h) * x k + S) : x n ≤ Real.exp D * (x0 + n * S) := by
 have hq : 1 ≤ 1 + D * h := by nlinarith [mul_nonneg hD hh]
 have key : ∀ k ≤ n, x k ≤ (1 + D * h)^k * (x0 + k * S) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
   intro hk
   have h1 := step k (by omega)
   have h2 := ih (by omega)
   have h3 : 1 ≤ (1 + D * h)^(k+1) := one_le_pow₀ hq
   calc _ ≤ (1 + D * h) * x k + S := h1
    _ ≤ (1 + D * h) * ((1 + D * h)^k * (x0 + k * S)) + (1 + D * h)^(k+1) * S := by gcongr; nlinarith
    _ = _ := by push_cast; ring
 refine (key n le_rfl).trans ?_
 gcongr
 calc (1 + D * h)^n ≤ (Real.exp (D * h))^n := by gcongr; linarith [Real.add_one_le_exp (D * h)]
  _ = Real.exp (n * (D * h)) := (Real.exp_nat_mul _ _).symm
  _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
structure Cf (B2 : ℝ) (B : ℕ → ℝ) (c1 c2 p q : ℕ → ℕ → ℕ → ℝ) : Prop where
 hB2 : 1 ≤ B2
 hB : ∀ᶠ m in UU, 0 < B m ∧ B m ≤ B2
 g1 : Gd c1
 g2 : Gd c2
 gp : Gd p
 gq : Gd q
 d1 : Dv c1 (fun m i t => c2 m i t * p m i t) (fun m i t => B m * (c2 m i t * q m i t))
 d2 : Dv c2 (fun m i t => c1 m i t * p m i t) (fun m i t => B m * (c1 m i t * q m i t))
 eq : ∀ᶠ m in UU, ∀ i t, i ≤ m → t ≤ m → (0 < i ∨ t < m) →
  B m * (p m (i+1) t - p m i t) + (q m i (t+1) - q m i t) = -(B m / m * (c1 m i t * c2 m i t))
lemma stY_add (h B c1 c2 p : ℝ) (F G : St) : stY h B c1 c2 p (F + G) = stY h B c1 c2 p F + stY h B c1 c2 p G := by
 unfold stY
 ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
section
variable {B2 : ℝ} {B : ℕ → ℝ} {c1 c2 p q : ℕ → ℕ → ℕ → ℝ}
def FA (B : ℕ → ℝ) (c1 c2 p q : ℕ → ℕ → ℕ → ℝ) (F0 : St) (m i t : ℕ) : St :=
 fr (1 / m) (B m) (c1 m) (c2 m) (p m) (q m) F0 i t
lemma FA_zero (F0 : St) (m : ℕ) : FA B c1 c2 p q F0 m 0 0 = F0 := rfl
lemma FA_x0 (F0 : St) (m i : ℕ) : FA B c1 c2 p q F0 m (i+1) 0
  = stX (1/m) (c1 m i 0) (c2 m i 0) (q m i 0) (FA B c1 c2 p q F0 m i 0) := rfl
lemma FA_y (F0 : St) (m i t : ℕ) : FA B c1 c2 p q F0 m i (t+1)
  = stY (1/m) (B m) (c1 m i t) (c2 m i t) (p m i t) (FA B c1 c2 p q F0 m i t) := rfl
lemma RI.row {r : ℝ} {m i t k : ℕ} (h : RI r m i t) (hk : k ≤ m) : RI r m k 0 := by
 refine ⟨hk, Nat.zero_le _, h.2.2.trans ?_⟩
 refine le_max_of_le_right ?_
 have h1 : (i:ℝ) ≤ m := by exact_mod_cast h.1
 have h2 : (0:ℝ) ≤ t := Nat.cast_nonneg _
 push_cast
 exact max_le (by linarith) (by linarith)
lemma Cf.all (h : Cf B2 B c1 c2 p q) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in UU, 1 ≤ m ∧
  (∀ i t, RI r m i t → |c1 m i t| ≤ C ∧ |c2 m i t| ≤ C ∧ |p m i t| ≤ C ∧ |q m i t| ≤ C) := by
 obtain ⟨C1, hC1, H1⟩ := h.g1 r hr
 obtain ⟨C2, hC2, H2⟩ := h.g2 r hr
 obtain ⟨C3, hC3, H3⟩ := h.gp r hr
 obtain ⟨C4, hC4, H4⟩ := h.gq r hr
 refine ⟨C1 + C2 + C3 + C4, by positivity, ?_⟩
 filter_upwards [H1, H2, H3, H4, UU_ge 1] with m H1 H2 H3 H4 hm
 refine ⟨hm, fun i t hi => ⟨?_, ?_, ?_, ?_⟩⟩
 ·linarith [H1.1 i t hi]
 ·linarith [H2.1 i t hi]
 ·linarith [H3.1 i t hi]
 ·linarith [H4.1 i t hi]
lemma Cf.bdd (h : Cf B2 B c1 c2 p q) (F0 : St) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in UU,
  ∀ i t, RI r m i t → nr (FA B c1 c2 p q F0 m i t) ≤ C := by
 obtain ⟨C, hC, H⟩ := h.all hr
 have hB2 := h.hB2
 refine ⟨Real.exp (3 * (B2 * C)) * (Real.exp (3 * C) * (nr F0 + 1)), by have := nr_nonneg F0; positivity, ?_⟩
 filter_upwards [H, h.hB] with m H hB i t hi
 have hm0 : (0 : ℝ) < m := by exact_mod_cast H.1
 have hh : 0 ≤ (1 : ℝ) / m := by positivity
 have hnh : ∀ k ≤ m, (k : ℝ) * (1 / m) ≤ 1 := by
  intro k hk
  rw [mul_one_div, div_le_one hm0]; exact_mod_cast hk
 have e1 : nr (FA B c1 c2 p q F0 m i 0) ≤ Real.exp (3 * C) * (nr F0 + 1) := by
  have := gron (x := fun k => nr (FA B c1 c2 p q F0 m k 0)) (D := 3 * C) (S := 0) (x0 := nr F0 + 1) (by positivity) le_rfl hh
   (by have := nr_nonneg F0; positivity) (by rw [FA_zero]; linarith) i (hnh i hi.1) (fun k hk => by
    have hk' := H.2 k 0 (hi.row (by have := hi.1; omega))
    rw [FA_x0, add_zero]
    exact nr_stX hh hk'.1 hk'.2.1 hk'.2.2.2 _)
  simpa using this
 have := gron (x := fun k => nr (FA B c1 c2 p q F0 m i k)) (D := 3 * (B2 * C)) (S := 0) (x0 := Real.exp (3 * C) * (nr F0 + 1))
  (by positivity) le_rfl hh (by have := nr_nonneg F0; positivity) e1 t (hnh t hi.2.1) (fun k hk => by
   have hk' := H.2 i k (hi.down hk.le)
   rw [FA_y, add_zero]
   exact nr_stY hh hB.1.le hB.2 hk'.1 hk'.2.1 hk'.2.2.1 _)
 simpa using this
lemma Cf.defect (h : Cf B2 B c1 c2 p q) (F0 : St) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in UU,
  ∀ i t, RI r m i t → i + 1 ≤ m → nr (FA B c1 c2 p q F0 m (i+1) t
   - stX (1/m) (c1 m i t) (c2 m i t) (q m i t) (FA B c1 c2 p q F0 m i t)) ≤ C / (m:ℝ)^2 := by
 obtain ⟨C0, hC0, H0⟩ := h.all hr
 obtain ⟨M, hM, HM⟩ := h.bdd F0 hr
 obtain ⟨C1, hC1, H1⟩ := h.g1 r hr
 obtain ⟨C2, hC2, H2⟩ := h.g2 r hr
 obtain ⟨C3, hC3, H3⟩ := h.gp r hr
 obtain ⟨C4, hC4, H4⟩ := h.gq r hr
 obtain ⟨C5, hC5, H5⟩ := h.d1 r hr
 obtain ⟨C6, hC6, H6⟩ := h.d2 r hr
 have hB2 := h.hB2
 set C := C0 + C1 + C2 + C3 + C4 + C5 + C6 with hCd
 have hC : 0 < C := by positivity
 set κ := 4 * (B2 * (C + 2 * C^2)) * M with hκ
 have hκ0 : 0 < κ := by positivity
 refine ⟨Real.exp (3 * (B2 * C)) * κ, by positivity, ?_⟩
 filter_upwards [H0, HM, H1, H2, H3, H4, H5, H6, h.hB, h.eq] with m H0 HM H1 H2 H3 H4 H5 H6 hB heq i t hi hi'
 have hm0 : (0 : ℝ) < m := by exact_mod_cast H0.1
 have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast H0.1
 have hh : 0 < (1 : ℝ) / m := by positivity
 have hnh : ∀ k ≤ m, (k : ℝ) * (1 / m) ≤ 1 := by
  intro k hk
  rw [mul_one_div, div_le_one hm0]; exact_mod_cast hk
 have up : ∀ {z D : ℝ}, z ≤ D → D ≤ C → z ≤ C := fun a b => a.trans b
 have up1 : ∀ {z D : ℝ}, z ≤ D / m → D ≤ C → z ≤ C * (1 / m) := fun a b => a.trans (by
  rw [mul_one_div]; gcongr)
 have up2 : ∀ {x D : ℝ} {y : ℝ}, |x - y / m| ≤ D / (m:ℝ)^2 → D ≤ C → |x - y * (1/m)| ≤ C * (1 / (m:ℝ))^2 := fun a b => by
  rw [mul_one_div]
  refine a.trans ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv]; gcongr
 have key := gron (x := fun k => nr (FA B c1 c2 p q F0 m (i+1) k
   - stX (1/m) (c1 m i k) (c2 m i k) (q m i k) (FA B c1 c2 p q F0 m i k))) (D := 3 * (B2 * C)) (S := κ * (1/m)^3) (x0 := 0)
  (h := 1 / m) (by positivity) (by positivity) hh.le le_rfl (by rw [FA_x0, sub_self]; simp [nr]) t (hnh t hi.2.1) (fun k hk => by
   have ik : RI r m i k := hi.down hk.le
   have ik1 : RI r m i (k+1) := hi.down hk
   have ixk : RI r m (i+1) k := ik.right hi'
   have a0 := H0.2 i k ik
   have a1 := H0.2 (i+1) k ixk
   have htm := hi.2.1
   have e := heq i k hi.1 ik.2.1 (Or.inr (by omega))
   have cb := comm_bd (h := 1/m) (B := B m) (B2 := B2) (C := C) (c1 := c1 m i k) (c2 := c2 m i k) (p := p m i k) (q := q m i k)
    (c1x := c1 m (i+1) k) (c2x := c2 m (i+1) k) (px := p m (i+1) k) (c1y := c1 m i (k+1)) (c2y := c2 m i (k+1)) (qy := q m i (k+1))
    hh (by rw [div_le_one hm0]; exact hm1) hB.1 hB.2 hB2 (by rw [mul_one_div]; exact e)
    (up a0.1 (by linarith)) (up a0.2.1 (by linarith)) (up a0.2.2.1 (by linarith)) (up a0.2.2.2 (by linarith))
    (up1 (H3.2.1 i k ik hi') (by linarith)) (up1 (H4.2.2 i k ik1) (by linarith))
    (up1 (H2.2.1 i k ik hi') (by linarith)) (up1 (H1.2.1 i k ik hi') (by linarith))
    (up1 (H1.2.2 i k ik1) (by linarith)) (up1 (H2.2.2 i k ik1) (by linarith))
    (up2 (H5.1 i k ik hi') (by linarith)) (up2 (H6.1 i k ik hi') (by linarith))
    (up2 (H5.2 i k ik1) (by linarith)) (up2 (H6.2 i k ik1) (by linarith))
    (FA B c1 c2 p q F0 m i k)
   have cb2 := nr_stY (h := 1/m) (B := B m) (B2 := B2) (C := C) (c1 := c1 m (i+1) k) (c2 := c2 m (i+1) k) (p := p m (i+1) k)
    hh.le hB.1.le hB.2 (up a1.1 (by linarith)) (up a1.2.1 (by linarith)) (up a1.2.2.1 (by linarith))
    (FA B c1 c2 p q F0 m (i+1) k - stX (1/m) (c1 m i k) (c2 m i k) (q m i k) (FA B c1 c2 p q F0 m i k))
   have hMk := HM i k ik
   have dec : FA B c1 c2 p q F0 m (i+1) (k+1) - stX (1/m) (c1 m i (k+1)) (c2 m i (k+1)) (q m i (k+1)) (FA B c1 c2 p q F0 m i (k+1))
     = stY (1/m) (B m) (c1 m (i+1) k) (c2 m (i+1) k) (p m (i+1) k)
       (FA B c1 c2 p q F0 m (i+1) k - stX (1/m) (c1 m i k) (c2 m i k) (q m i k) (FA B c1 c2 p q F0 m i k))
      + (stY (1/m) (B m) (c1 m (i+1) k) (c2 m (i+1) k) (p m (i+1) k) (stX (1/m) (c1 m i k) (c2 m i k) (q m i k) (FA B c1 c2 p q F0 m i k))
       - stX (1/m) (c1 m i (k+1)) (c2 m i (k+1)) (q m i (k+1)) (stY (1/m) (B m) (c1 m i k) (c2 m i k) (p m i k) (FA B c1 c2 p q F0 m i k))) := by
    rw [FA_y, FA_y, ← add_sub_assoc, ← stY_add, sub_add_cancel]
   rw [dec]
   refine (nr_add _ _).trans (add_le_add cb2 (cb.trans ?_))
   rw [hκ]
   calc _ ≤ 4 * (B2 * (C + 2 * C^2)) * (1/m)^3 * M := by gcongr
    _ = _ := by ring)
 refine key.trans ?_
 rw [zero_add]
 have h3 := hnh t hi.2.1
 calc _ = Real.exp (3 * (B2 * C)) * κ * (1/m)^2 * (t * (1/m)) := by ring
  _ ≤ Real.exp (3 * (B2 * C)) * κ * (1/m)^2 * 1 := by gcongr
  _ = _ := by rw [mul_one, one_div, inv_pow, ← div_eq_mul_inv]
def Bdd (φ : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in UU,
 ∀ i t, RI r m i t → |φ m i t| ≤ C
lemma Gd.bdd {φ : ℕ → ℕ → ℕ → ℝ} (h : Gd φ) : Bdd φ := fun r hr => by
 obtain ⟨C, hC, H⟩ := h r hr
 exact ⟨C, hC, H.mono fun m hm => hm.1⟩
lemma Bdd.add {φ ψ : ℕ → ℕ → ℕ → ℝ} (h1 : Bdd φ) (h2 : Bdd ψ) : Bdd (fun m i t => φ m i t + ψ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 obtain ⟨D, hD, h2⟩ := h2 r hr
 refine ⟨C + D, by positivity, ?_⟩
 filter_upwards [h1, h2] with m h1 h2 i t h
 exact (abs_add_le _ _).trans (add_le_add (h1 i t h) (h2 i t h))
lemma Bdd.mul {φ ψ : ℕ → ℕ → ℕ → ℝ} (h1 : Bdd φ) (h2 : Bdd ψ) : Bdd (fun m i t => φ m i t * ψ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 obtain ⟨D, hD, h2⟩ := h2 r hr
 refine ⟨C * D, by positivity, ?_⟩
 filter_upwards [h1, h2] with m h1 h2 i t h
 rw [abs_mul]
 exact mul_le_mul (h1 i t h) (h2 i t h) (abs_nonneg _) hC.le
lemma Bdd.neg {φ : ℕ → ℕ → ℕ → ℝ} (h1 : Bdd φ) : Bdd (fun m i t => -φ m i t) := by
 intro r hr
 obtain ⟨C, hC, h1⟩ := h1 r hr
 refine ⟨C, hC, h1.mono fun m h i t hi => ?_⟩
 rw [abs_neg]; exact h i t hi
lemma Bdd.sub {φ ψ : ℕ → ℕ → ℕ → ℝ} (h1 : Bdd φ) (h2 : Bdd ψ) : Bdd (fun m i t => φ m i t - ψ m i t) := by
 simpa only [sub_eq_add_neg] using h1.add h2.neg
lemma Gd.of_Dv {φ ψ χ : ℕ → ℕ → ℕ → ℝ} (h : Dv φ ψ χ) (h0 : Bdd φ) (h1 : Bdd ψ) (h2 : Bdd χ) : Gd φ := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h r hr
 obtain ⟨C0, hC0, H0⟩ := h0 r hr
 obtain ⟨C1, hC1, H1⟩ := h1 r hr
 obtain ⟨C2, hC2, H2⟩ := h2 r hr
 refine ⟨C + C0 + C1 + C2, by positivity, ?_⟩
 filter_upwards [H, H0, H1, H2, UU_ge 1] with m H H0 H1 H2 hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
 have key : ∀ {x y D : ℝ}, |x - y / m| ≤ C / (m:ℝ)^2 → |y| ≤ D → |x| ≤ (C + D) / m := by
  intro x y D a b
  have e : x = (x - y / m) + y / m := by ring
  rw [e, add_div]
  refine (abs_add_le _ _).trans (add_le_add (a.trans ?_) ?_)
  ·apply div_le_div_of_nonneg_left hC.le hm0
   nlinarith
  ·rw [abs_div, abs_of_pos hm0]; gcongr
 refine ⟨fun i t hi => by linarith [H0 i t hi], fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·exact (key (H.1 i t hi hi') (H1 i t hi)).trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
 ·exact (key (H.2 i t hi) (H2 i t hi.left)).trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
theorem Cf.frame (h : Cf B2 B c1 c2 p q) (F0 : St) :
  Gd (fun m i t => (FA B c1 c2 p q F0 m i t).1) ∧ Gd (fun m i t => (FA B c1 c2 p q F0 m i t).2.1) ∧
  Gd (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.1) ∧ Gd (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.2) ∧
  Dv (fun m i t => (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => -q m i t * (FA B c1 c2 p q F0 m i t).2.1 - c1 m i t * (FA B c1 c2 p q F0 m i t).2.2.1)
   (fun m i t => B m * (p m i t * (FA B c1 c2 p q F0 m i t).2.1)) ∧
  Dv (fun m i t => (FA B c1 c2 p q F0 m i t).2.1)
   (fun m i t => q m i t * (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => B m * (-p m i t * (FA B c1 c2 p q F0 m i t).1 - c2 m i t * (FA B c1 c2 p q F0 m i t).2.2.1)) ∧
  Dv (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.1)
   (fun m i t => c1 m i t * (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => B m * (c2 m i t * (FA B c1 c2 p q F0 m i t).2.1)) ∧
  Dv (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.2)
   (fun m i t => c2 m i t * (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => B m * (c1 m i t * (FA B c1 c2 p q F0 m i t).2.1)) := by
 have bd : ∀ f : St → ℝ, (∀ F, |f F| ≤ nr F) → Bdd (fun m i t => f (FA B c1 c2 p q F0 m i t)) := by
  intro f hf r hr
  obtain ⟨C, hC, H⟩ := h.bdd F0 hr
  exact ⟨C, hC, H.mono fun m hm i t hi => (hf _).trans (hm i t hi)⟩
 have f1 : ∀ F : St, |F.1| ≤ nr F := fun F => by
  unfold nr; linarith [abs_nonneg F.2.1, abs_nonneg F.2.2.1, abs_nonneg F.2.2.2]
 have f2 : ∀ F : St, |F.2.1| ≤ nr F := fun F => by
  unfold nr; linarith [abs_nonneg F.1, abs_nonneg F.2.2.1, abs_nonneg F.2.2.2]
 have f3 : ∀ F : St, |F.2.2.1| ≤ nr F := fun F => by
  unfold nr; linarith [abs_nonneg F.1, abs_nonneg F.2.1, abs_nonneg F.2.2.2]
 have f4 : ∀ F : St, |F.2.2.2| ≤ nr F := fun F => by
  unfold nr; linarith [abs_nonneg F.1, abs_nonneg F.2.1, abs_nonneg F.2.2.1]
 have ba := bd _ f1
 have bb := bd _ f2
 have bdd := bd _ f3
 have bg := bd _ f4
 have bB : Bdd (fun m _ _ => B m) := (Gd.const (C := B2) (h.hB.mono fun m hm => by rw [abs_of_pos hm.1]; exact hm.2)).bdd
 have da : Dv (fun m i t => (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => -q m i t * (FA B c1 c2 p q F0 m i t).2.1 - c1 m i t * (FA B c1 c2 p q F0 m i t).2.2.1)
   (fun m i t => B m * (p m i t * (FA B c1 c2 p q F0 m i t).2.1)) := by
  intro r hr
  obtain ⟨C, hC, H⟩ := h.defect F0 hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with m H
  refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
  ·refine le_trans (le_of_eq ?_) ((f1 _).trans (H i t hi hi'))
   congr 1; simp only [Prod.fst_sub, stX]; ring
  ·rw [FA_y]; simp only [stY]
   refine le_trans (le_of_eq (?_ : _ = |(0:ℝ)|)) (by rw [abs_zero]; positivity)
   congr 1; ring
 have db : Dv (fun m i t => (FA B c1 c2 p q F0 m i t).2.1)
   (fun m i t => q m i t * (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => B m * (-p m i t * (FA B c1 c2 p q F0 m i t).1 - c2 m i t * (FA B c1 c2 p q F0 m i t).2.2.1)) := by
  intro r hr
  obtain ⟨C, hC, H⟩ := h.defect F0 hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with m H
  refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
  ·refine le_trans (le_of_eq ?_) ((f2 _).trans (H i t hi hi'))
   congr 1; simp only [Prod.fst_sub, Prod.snd_sub, stX]; ring
  ·rw [FA_y]; simp only [stY]
   refine le_trans (le_of_eq (?_ : _ = |(0:ℝ)|)) (by rw [abs_zero]; positivity)
   congr 1; ring
 have dd : Dv (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.1)
   (fun m i t => c1 m i t * (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => B m * (c2 m i t * (FA B c1 c2 p q F0 m i t).2.1)) := by
  intro r hr
  obtain ⟨C, hC, H⟩ := h.defect F0 hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with m H
  refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
  ·refine le_trans (le_of_eq ?_) ((f3 _).trans (H i t hi hi'))
   congr 1; simp only [Prod.fst_sub, Prod.snd_sub, stX]; ring
  ·rw [FA_y]; simp only [stY]
   refine le_trans (le_of_eq (?_ : _ = |(0:ℝ)|)) (by rw [abs_zero]; positivity)
   congr 1; ring
 have dg : Dv (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.2)
   (fun m i t => c2 m i t * (FA B c1 c2 p q F0 m i t).1)
   (fun m i t => B m * (c1 m i t * (FA B c1 c2 p q F0 m i t).2.1)) := by
  intro r hr
  obtain ⟨C, hC, H⟩ := h.defect F0 hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with m H
  refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
  ·refine le_trans (le_of_eq ?_) ((f4 _).trans (H i t hi hi'))
   congr 1; simp only [Prod.snd_sub, stX]; ring
  ·rw [FA_y]; simp only [stY]
   refine le_trans (le_of_eq (?_ : _ = |(0:ℝ)|)) (by rw [abs_zero]; positivity)
   congr 1; ring
 have b1 := h.g1.bdd
 have b2 := h.g2.bdd
 have b3 := h.gp.bdd
 have b4 := h.gq.bdd
 exact ⟨Gd.of_Dv da ba ((b4.neg.mul bb).sub (b1.mul bdd)) (bB.mul (b3.mul bb)),
  Gd.of_Dv db bb (b4.mul ba) (bB.mul ((b3.neg.mul ba).sub (b2.mul bdd))),
  Gd.of_Dv dd bdd (b1.mul ba) (bB.mul (b2.mul bb)),
  Gd.of_Dv dg bg (b2.mul ba) (bB.mul (b1.mul bb)), da, db, dd, dg⟩
end
end
noncomputable section
open Topology Finset
def Sm (φ : ℕ → ℕ → ℕ → ℝ) (m i t : ℕ) : ℝ := 1 / m * ∑ s ∈ range t, φ m i s
lemma sum_bd {f : ℕ → ℝ} {t m : ℕ} {C : ℝ} (hC : 0 ≤ C) (hm : 0 < m) (ht : t ≤ m) (h : ∀ s < t, |f s| ≤ C) :
  |1 / (m:ℝ) * ∑ s ∈ range t, f s| ≤ C := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have h1 : |∑ s ∈ range t, f s| ≤ t * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ s ∈ range t, C := sum_le_sum fun s hs => h s (mem_range.1 hs)
   _ = _ := by simp
 have h2 : (t : ℝ) ≤ m := by exact_mod_cast ht
 rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hm0]
 exact h1.trans (by gcongr)
lemma Gd.Sm {φ : ℕ → ℕ → ℕ → ℝ} (h : Gd φ) : Gd (Sm φ) := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h r hr
 refine ⟨C, hC, ?_⟩
 filter_upwards [H, UU_ge 1] with m H hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 refine ⟨fun i t hi => ?_, fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·exact sum_bd hC.le hm hi.2.1 fun s hs => H.1 i s (hi.down hs.le)
 ·unfold SG.Sm
  rw [← mul_sub, ← sum_sub_distrib]
  exact sum_bd (by positivity) hm hi.2.1 fun s hs => H.2.1 i s (hi.down hs.le) hi'
 ·unfold SG.Sm
  rw [← mul_sub, sum_range_succ, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
  gcongr
  exact H.1 i t hi.left
lemma Dv.Sm {φ ψ χ : ℕ → ℕ → ℕ → ℝ} (h : Dv φ ψ χ) : Dv (Sm φ) (Sm ψ) φ := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h r hr
 refine ⟨C, hC, ?_⟩
 filter_upwards [H, UU_ge 1] with m H hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·have e : SG.Sm φ m (i+1) t - SG.Sm φ m i t - SG.Sm ψ m i t / m
    = 1 / m * ∑ s ∈ range t, (φ m (i+1) s - φ m i s - ψ m i s / m) := by
   unfold SG.Sm
   rw [sum_sub_distrib, sum_sub_distrib, ← sum_div]; ring
  rw [e]
  exact sum_bd (by positivity) hm hi.2.1 fun s hs => H.1 i s (hi.down hs.le) hi'
 ·have e : SG.Sm φ m i (t+1) - SG.Sm φ m i t - φ m i t / m = 0 := by
   unfold SG.Sm
   rw [sum_range_succ]; ring
  rw [e, abs_zero]; positivity
lemma Dv.mul {φ ψ φ1 φ2 ψ1 ψ2 : ℕ → ℕ → ℕ → ℝ} (h1 : Dv φ φ1 φ2) (h2 : Dv ψ ψ1 ψ2) (g1 : Gd φ) (g2 : Gd ψ)
  (b1 : Bdd ψ1) (b2 : Bdd ψ2) :
  Dv (fun m i t => φ m i t * ψ m i t) (fun m i t => φ1 m i t * ψ m i t + φ m i t * ψ1 m i t)
   (fun m i t => φ2 m i t * ψ m i t + φ m i t * ψ2 m i t) := by
 intro r hr
 obtain ⟨C1, hC1, H1⟩ := h1 r hr
 obtain ⟨C2, hC2, H2⟩ := h2 r hr
 obtain ⟨C3, hC3, H3⟩ := g1 r hr
 obtain ⟨C4, hC4, H4⟩ := g2 r hr
 obtain ⟨C5, hC5, H5⟩ := b1 r hr
 obtain ⟨C6, hC6, H6⟩ := b2 r hr
 refine ⟨C3 * C2 + C3 * (C5 + C6) + C4 * C1, by positivity, ?_⟩
 filter_upwards [H1, H2, H3, H4, H5, H6, UU_ge 1] with m H1 H2 H3 H4 H5 H6 hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have key : ∀ {x x' x1 y y' y1 D : ℝ}, |x'| ≤ C3 → |y' - y - y1 / m| ≤ C2 / (m:ℝ)^2 → |x' - x| ≤ C3 / m → |y1| ≤ D → D ≤ C5 + C6 →
   |y| ≤ C4 → |x' - x - x1 / m| ≤ C1 / (m:ℝ)^2 →
   |x' * y' - x * y - (x1 * y + x * y1) / m| ≤ (C3 * C2 + C3 * (C5 + C6) + C4 * C1) / (m:ℝ)^2 := by
  intro x x' x1 y y' y1 D a1 a2 a3 a4 a5 a6 a7
  have e : x' * y' - x * y - (x1 * y + x * y1) / m
    = x' * (y' - y - y1 / m) + (x' - x) * (y1 / m) + y * (x' - x - x1 / m) := by ring
  rw [e]
  refine abs_tri.trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hm0]
  calc _ ≤ C3 * (C2 / (m:ℝ)^2) + C3 / m * ((C5 + C6) / m) + C4 * (C1 / (m:ℝ)^2) := by gcongr; linarith
   _ = _ := by ring
 refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·exact key (H3.1 _ _ (hi.right hi')) (H2.1 i t hi hi') (H3.2.1 i t hi hi') (H5 i t hi) (by linarith) (H4.1 i t hi) (H1.1 i t hi hi')
 ·exact key (H3.1 _ _ hi) (H2.2 i t hi) (H3.2.2 i t hi) (H6 i t hi.left) (by linarith) (H4.1 i t hi.left) (H1.2 i t hi)
lemma RI.anti {r r' : ℝ} {m i t : ℕ} (h : RI r m i t) (hr : r' ≤ r) : RI r' m i t :=
 ⟨h.1, h.2.1, le_trans (by gcongr) h.2.2⟩
section
variable {B2 : ℝ} {u : ℕ → ℕ → ℕ → ℝ} {B lam : ℕ → ℝ}
lemma qE_top {m : ℕ} (hm : 1 ≤ m) (B : ℝ) (u : ℕ → ℕ → ℝ) (i : ℕ) : qE m B u i 1 = - qE m B u i 0 := by
 unfold qE FQ
 have := Ue_refl_y (m := m) (u := u) (i : ℤ) (j := (m : ℤ) - 1) (by omega) (by omega)
 push_cast
 rw [show (m : ℤ) - 1 + 1 = m by ring, show (m : ℤ) - 0 = m by ring, ← this,
  show 2 * (m : ℤ) - (m - 1) = m + 1 by ring]
 ring
lemma pE_left {m : ℕ} (u : ℕ → ℕ → ℝ) (t : ℕ) : pE m u 1 t = - pE m u 0 t := by
 unfold pE FP
 have := Ue_neg_x (m := m) (u := u) (1 : ℤ) ((m : ℤ) - t)
 push_cast
 rw [this]
 ring
lemma qE_bot {m : ℕ} (hm : 1 ≤ m) (B : ℝ) (u : ℕ → ℕ → ℝ) (i : ℕ) : qE m B u i (m+1) = - qE m B u i m := by
 unfold qE FQ
 have := Ue_neg_y (m := m) (u := u) (i : ℤ) (1 : ℤ)
 push_cast
 rw [show (m : ℤ) - (m + 1) + 1 = 0 by ring, show (m : ℤ) - (m + 1) = -1 by ring, show (m : ℤ) - m = 0 by ring,
  show (0 : ℤ) + 1 = 1 by ring, this]
 ring
lemma Sq.q0 (h : Sq B2 u B lam) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in UU, ∀ i ≤ m,
  |qE m (B m) (u m) i 0| ≤ C / m ∧ |qE m (B m) (u m) i 1| ≤ C / m := by
 obtain ⟨C, hC, H⟩ := h.gq (1/2) (by norm_num)
 refine ⟨C, hC, ?_⟩
 filter_upwards [H, UU_ge 2] with m H hm i hi
 have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
 have h1 := H.2.2 i 0 ⟨hi, by omega, le_max_of_le_right (by push_cast; linarith)⟩
 have h2 := qE_top (by omega : 1 ≤ m) (B m) (u m) i
 rw [zero_add, h2] at h1
 have e : -qE m (B m) (u m) i 0 - qE m (B m) (u m) i 0 = -2 * qE m (B m) (u m) i 0 := by ring
 rw [e, abs_mul, abs_neg, abs_two] at h1
 rw [h2, abs_neg]
 have := abs_nonneg (qE m (B m) (u m) i 0)
 constructor <;> linarith
lemma Sq.p0 (h : Sq B2 u B lam) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in UU, ∀ t, RI r m 0 t →
  |pE m (u m) 0 t| ≤ C / m := by
 obtain ⟨C, hC, H⟩ := h.gp r hr
 refine ⟨C, hC, ?_⟩
 filter_upwards [H, UU_ge 2] with m H hm t ht
 have h1 := H.2.1 0 t ht (by omega)
 rw [zero_add, pE_left] at h1
 have e : -pE m (u m) 0 t - pE m (u m) 0 t = -2 * pE m (u m) 0 t := by ring
 rw [e, abs_mul, abs_neg, abs_two] at h1
 have := abs_nonneg (pE m (u m) 0 t)
 linarith
lemma Sq.Kle (h : Sq B2 u B lam) : ∀ᶠ m in UU, ∀ i j, i ≤ m → j ≤ m → u m i j ≤ 9 / 10 * Real.log m + 400 := by
 filter_upwards [h.sol, UU_ge 1] with m hm h1 i j hi hj
 exact hm.2.2.2.le_K (Sq.K0 h1) hm.2.1 hm.1 hi hj
lemma Sq.eq (h : Sq B2 u B lam) : ∀ᶠ m in UU, ∀ i t, i ≤ m → t ≤ m → (0 < i ∨ t < m) →
  B m * (pE m (u m) (i+1) t - pE m (u m) i t) + (qE m (B m) (u m) i (t+1) - qE m (B m) (u m) i t)
   = -(B m / m * (cE m (lam m) (u m) i t * sE m (lam m) (u m) i t)) := by
 filter_upwards [h.sol, h.Kle, UU_ge 2] with m hm hk h2 i t hi ht h0
 exact vE_eq hm.2.2.2 h2 (by linarith [hm.2.1]) hk hi ht h0
lemma Sq.Bp (h : Sq B2 u B lam) : ∀ᶠ m in UU, 0 < B m ∧ B m ≤ B2 := by
 filter_upwards [h.sol] with m hm
 exact ⟨by linarith [hm.2.1], hm.2.2.1⟩
lemma Sq.cfN (h : Sq B2 u B lam) : Cf B2 B (fun m => sE m (lam m) (u m)) (fun m => cE m (lam m) (u m))
  (fun m => pE m (u m)) (fun m => qE m (B m) (u m)) :=
 ⟨h.hB2, h.Bp, h.gs, h.gc, h.gp, h.gq, h.ds, h.dc, by
  filter_upwards [h.eq] with m hm i t hi ht h0
  rw [hm i t hi ht h0]; ring⟩
lemma Sq.cfD (h : Sq B2 u B lam) : Cf B2 B (fun m => cE m (lam m) (u m)) (fun m => sE m (lam m) (u m))
  (fun m => pE m (u m)) (fun m => qE m (B m) (u m)) :=
 ⟨h.hB2, h.Bp, h.gc, h.gs, h.gp, h.gq, h.dc, h.ds, h.eq⟩
lemma Sq.q1 (h : Sq B2 u B lam) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in UU, ∀ i, RI r m i m → i + 1 ≤ m →
  |qE m (B m) (u m) i m| ≤ C / m := by
 obtain ⟨C, hC, H⟩ := h.gp r hr
 obtain ⟨C1, hC1, H1⟩ := (h.gc.mul h.gs) r hr
 have hB2 := h.hB2
 refine ⟨B2 * (C + C1), by positivity, ?_⟩
 filter_upwards [H, H1, h.Bp, h.eq, UU_ge 1] with m H H1 hB he hm i hi hi'
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 have hi0 : 0 < i := by
  by_contra hc
  have : i = 0 := by omega
  subst this
  have := hi.2.2
  push_cast at this
  rw [sub_self, max_self] at this
  nlinarith [mul_pos hr hm0]
 have e := he i m hi.1 le_rfl (Or.inl hi0)
 rw [qE_bot hm] at e
 have a1 := H.2.1 i m hi hi'
 have a2 := H1.1 i m hi
 have e2 : 2 * qE m (B m) (u m) i m = B m * (pE m (u m) (i+1) m - pE m (u m) i m)
   + B m / m * (cE m (lam m) (u m) i m * sE m (lam m) (u m) i m) := by linarith
 have a3 : |B m * (pE m (u m) (i+1) m - pE m (u m) i m)| ≤ B2 * (C / m) := by
  rw [abs_mul, abs_of_pos hB.1]; gcongr; exact hB.2
 have a4 : |B m / m * (cE m (lam m) (u m) i m * sE m (lam m) (u m) i m)| ≤ B2 / m * C1 := by
  rw [abs_mul, abs_of_pos (div_pos hB.1 hm0)]; gcongr; exact hB.2
 have a5 : |2 * qE m (B m) (u m) i m| ≤ B2 * (C / m) + B2 / m * C1 := by
  rw [e2]; exact (abs_add_le _ _).trans (add_le_add a3 a4)
 rw [abs_mul, abs_two] at a5
 have a6 : B2 * (C / m) + B2 / m * C1 = B2 * (C + C1) / m := by ring
 linarith [abs_nonneg (qE m (B m) (u m) i m)]
def IA (B lam : ℕ → ℝ) (u : ℕ → ℕ → ℕ → ℝ) (m i t : ℕ) : ℝ :=
 B m * Sm (fun m i t => cE m (lam m) (u m) i t * sE m (lam m) (u m) i t) m i t
def TA (B : ℕ → ℝ) (u : ℕ → ℕ → ℕ → ℝ) (m i t : ℕ) : ℝ := -(B m * Sm (fun m => pE m (u m)) m i t)
lemma Sq.gI (h : Sq B2 u B lam) : Gd (IA B lam u) := h.gB.mul (h.gc.mul h.gs).Sm
lemma Sq.gT (h : Sq B2 u B lam) : Gd (TA B u) := (h.gB.mul h.gp.Sm).neg
lemma Sq.dI (h : Sq B2 u B lam) : ∃ ψ, Gd ψ ∧ Dv (IA B lam u) ψ
  (fun m i t => B m * (cE m (lam m) (u m) i t * sE m (lam m) (u m) i t)) := by
 refine ⟨_, ?_, ((h.dc.mul h.ds h.gc h.gs (h.gc.mul h.gp).bdd (h.gB.mul (h.gc.mul h.gq)).bdd).Sm).smul h.Bbd⟩
 exact h.gB.mul (((h.gs.mul h.gp).mul h.gs).add (h.gc.mul (h.gc.mul h.gp))).Sm
lemma Sq.dT (h : Sq B2 u B lam) : Dv (TA B u) (fun m i t => qE m (B m) (u m) i t + IA B lam u m i t)
  (fun m i t => -(B m * pE m (u m) i t)) := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h.q0
 refine ⟨C, hC, ?_⟩
 filter_upwards [H, h.eq, UU_ge 1] with m H he hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 refine ⟨fun i t hi hi' => ?_, fun i t hi => ?_⟩
 ·have key : TA B u m (i+1) t - TA B u m i t - (qE m (B m) (u m) i t + IA B lam u m i t) / m
    = -(qE m (B m) (u m) i 0 / m) := by
   have e1 : ∑ s ∈ range t, (qE m (B m) (u m) i (s+1) - qE m (B m) (u m) i s)
     = qE m (B m) (u m) i t - qE m (B m) (u m) i 0 := sum_range_sub _ t
   have e2 : ∑ s ∈ range t, (qE m (B m) (u m) i (s+1) - qE m (B m) (u m) i s)
     = ∑ s ∈ range t, (-(B m / m * (cE m (lam m) (u m) i s * sE m (lam m) (u m) i s))
       - B m * (pE m (u m) (i+1) s - pE m (u m) i s)) := by
    apply sum_congr rfl
    intro s hs
    have hs' := mem_range.1 hs
    have := hi.2.1
    have := he i s hi.1 (by omega) (Or.inr (by omega))
    linarith
   have e3 := e1.symm.trans e2
   rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib] at e3
   unfold TA IA SG.Sm
   field_simp
   field_simp at e3
   linear_combination (-1) * e3
  rw [key, abs_neg, abs_div, abs_of_pos hm0, sq, ← div_div]
  gcongr
  exact (H i hi.1).1
 ·have key : TA B u m i (t+1) - TA B u m i t - -(B m * pE m (u m) i t) / m = 0 := by
   unfold TA SG.Sm
   rw [sum_range_succ]; ring
  rw [key, abs_zero]; positivity
end
end
noncomputable section
open Topology Finset
lemma rpow_tenth {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ x ^ (1 / 10 : ℝ) := by
 rcases h0.eq_or_lt with h | h
 ·rw [← h, Real.zero_rpow (by norm_num)]
 ·calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
   _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
lemma massb_strip {n k : ℕ} {B B2 lam : ℝ} {u : ℕ → ℕ → ℝ}
  (h : DiscSol (n+1) (9 / 10 * Real.log ((n+1 : ℕ) : ℝ) + 400) B lam u) (hB : 1 ≤ B) (hBB : B ≤ B2)
  (hm : 1000 * B ≤ ((n+1 : ℕ) : ℝ)) (hk : k + 1 ≤ n + 1) :
  massb (n+1) (9 / 10 * Real.log ((n+1 : ℕ) : ℝ) + 400) B u k n
   ≤ (800 * Real.exp 800 + B2 * Real.sinh 2) * ((((k:ℝ) + 1) / ((n+1 : ℕ) : ℝ)) ^ (1 / 10 : ℝ)) := by
 set m := n + 1 with hmn
 set K := 9 / 10 * Real.log (m : ℝ) + 400 with hK
 have hm1 : 1 ≤ m := by omega
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
 have hK0 : 0 ≤ K := Sq.K0 hm1
 have hK1 : 1 ≤ K := by
  have := Real.log_nonneg (x := m) (by exact_mod_cast hm1); rw [hK]; linarith
 have hB0 : 0 < B := by linarith
 set J := ⌊(m : ℝ) / B⌋₊ with hJ
 have h1 : (J : ℝ) ≤ m / B := Nat.floor_le (by positivity)
 have h2 : (m : ℝ) / B < J + 1 := Nat.lt_floor_add_one _
 have h1' : B * (J : ℝ) ≤ m := by rw [le_div_iff₀ hB0] at h1; linarith
 have h2' : (m : ℝ) < B * (J + 1) := by rw [div_lt_iff₀ hB0] at h2; linarith
 have hs2 : 0 ≤ Real.sinh 2 := (Real.sinh_pos_iff.2 (by norm_num)).le
 set E := Real.sinh 2 / 2 with hE
 have hE0 : 0 ≤ E := by positivity
 set x := ((k:ℝ) + 1) / m with hx
 have hx0 : 0 ≤ x := by positivity
 have hkm : ((k:ℝ) + 1) ≤ m := by exact_mod_cast hk
 have hx1 : x ≤ 1 := by rw [hx, div_le_one hm0]; exact hkm
 have t0 : ∀ i j, 0 ≤ om m i * om m j * (B / m^2) * gK K (u i j) := by
  intro i j
  have := gK_nonneg hK0 (h.nonneg i j)
  have := (om_pos m i).le
  have := (om_pos m j).le
  positivity
 have e1 : massb m K B u k n ≤ massb m K B u k J + ∑ i ∈ range (k+1), ∑ j ∈ range (n+1), B / m^2 * E := by
  unfold massb
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.1 hi
  calc ∑ j ∈ range (n+1), om m i * om m j * (B / m^2) * gK K (u i j)
    ≤ ∑ j ∈ range (n+1), ((if j < J + 1 then om m i * om m j * (B / m^2) * gK K (u i j) else 0) + B / m^2 * E) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.1 hj
        split_ifs with hc
        ·have : 0 ≤ B / m^2 * E := by positivity
         linarith
        ·have hj2 : (m : ℝ) ≤ B * j := by
          have : (J : ℝ) + 1 ≤ j := by exact_mod_cast (not_lt.1 hc)
          nlinarith
         have hu := h.far hK0 hB0 (i := i) (j := j) (by omega) (by omega) hj2 hm1
         have g1 : gK K (u i j) ≤ E := by
          rw [gK_eq (hu.trans hK1), hE]
          have : Real.sinh (2 * u i j) ≤ Real.sinh 2 := Real.sinh_le_sinh.2 (by linarith)
          linarith
         have g0 := gK_nonneg hK0 (h.nonneg i j)
         have o1 := om_le m i
         have o2 := om_le m j
         have o3 := (om_pos m i).le
         have o4 := (om_pos m j).le
         rw [zero_add]
         calc _ ≤ 1 * 1 * (B / m^2) * E := by gcongr
          _ = _ := by ring
   _ = (∑ j ∈ range (n+1), if j < J + 1 then om m i * om m j * (B / m^2) * gK K (u i j) else 0) + _ := sum_add_distrib
   _ ≤ _ := by
     gcongr
     rw [← sum_filter]
     apply sum_le_sum_of_subset_of_nonneg
     ·intro j hj
      rw [mem_filter] at hj
      exact mem_range.2 hj.2
     ·intro j _ _; exact t0 i j
 have e2 := h.massb_pow hK hB hm (I := k) (J := J) (by omega) h1'
 have e3 : ((B * ((J:ℝ) + 1)) / m) ^ (1 / 10 : ℝ) ≤ 2 := by
  have a : (B * ((J:ℝ) + 1)) / m ≤ 2 := by rw [div_le_iff₀ hm0]; nlinarith
  calc _ ≤ (2:ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) a (by norm_num)
   _ ≤ (2:ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
   _ = 2 := Real.rpow_one _
 have e4 : ∑ i ∈ range (k+1), ∑ j ∈ range (n+1), B / m^2 * E ≤ B2 * Real.sinh 2 * x ^ (1 / 10 : ℝ) := by
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : ((k+1 : ℕ) : ℝ) * (((n+1 : ℕ) : ℝ) * (B / m^2 * E)) = x * (B * E) := by
   rw [hx, ← hmn]; push_cast; field_simp
  rw [this]
  calc _ ≤ x ^ (1 / 10 : ℝ) * (B2 * Real.sinh 2) := by
        gcongr
        ·exact rpow_tenth hx0 hx1
        ·linarith
        ·rw [hE]; linarith
   _ = _ := by ring
 have hxp : 0 ≤ x ^ (1 / 10 : ℝ) := Real.rpow_nonneg hx0 _
 calc _ ≤ _ := e1
  _ ≤ 400 * Real.exp 800 * (x ^ (1 / 10 : ℝ) * 2) + B2 * Real.sinh 2 * x ^ (1 / 10 : ℝ) := by
    refine add_le_add (e2.trans ?_) e4
    gcongr
  _ = _ := by ring
section
variable {B2 : ℝ} {u : ℕ → ℕ → ℕ → ℝ} {B lam : ℕ → ℝ}
lemma pE_nat {m k t : ℕ} (u : ℕ → ℕ → ℝ) (hk : k + 1 ≤ m) (ht : t ≤ m) :
  pE m u (k+1) t = m * (u (k+1) (m - t) - u k (m - t)) := by
 unfold pE FP
 push_cast
 rw [add_sub_cancel_right]
 have e1 := Ue_nat (m := m) (u := u) (i := k) (j := m - t) (by omega) (by omega)
 have e2 := Ue_nat (m := m) (u := u) (i := k + 1) (j := m - t) (by omega) (by omega)
 rw [Nat.cast_sub ht] at e1 e2
 push_cast at e2
 rw [e1, e2]
lemma vE_nat {m i t : ℕ} (u : ℕ → ℕ → ℝ) (hi : i ≤ m) (ht : t ≤ m) : vE m u i t = u i (m - t) := by
 unfold vE
 have e1 := Ue_nat (m := m) (u := u) (i := i) (j := m - t) hi (by omega)
 rwa [Nat.cast_sub ht] at e1
lemma TA_eq {m k : ℕ} (hk : k + 1 ≤ m) : TA B u m (k+1) m
  = B m * (∑ j ∈ range (m+1), (u m k j - u m (k+1) j) - (u m k 0 - u m (k+1) 0)) := by
 have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 unfold TA Sm
 have e1 : ∑ s ∈ range m, pE m (u m) (k+1) s = ∑ s ∈ range m, m * (u m (k+1) (m - 1 - s + 1) - u m k (m - 1 - s + 1)) := by
  apply sum_congr rfl
  intro s hs
  have := mem_range.1 hs
  rw [pE_nat _ hk (by omega), show m - 1 - s + 1 = m - s by omega]
 rw [e1, sum_range_reflect (fun j => (m:ℝ) * (u m (k+1) (j+1) - u m k (j+1))) m, sum_range_succ', ← mul_sum,
  sum_sub_distrib, sum_sub_distrib]
 field_simp
 ring
lemma Sq.T1m (h : Sq B2 u B lam) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in UU,
  ∀ i, RI r m i m → |TA B u m i m - Real.pi / 6| ≤ C * ((i : ℝ) / m) ^ (1 / 10 : ℝ) + D / m := by
 have hB2 := h.hB2
 have hs2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.2 (by norm_num)
 refine ⟨800 * Real.exp 800 + B2 * Real.sinh 2, by positivity, fun r hr => ?_⟩
 obtain ⟨C, hC, H⟩ := h.gp r hr
 obtain ⟨C1, hC1, H1⟩ := h.q0
 refine ⟨B2 * C1 + 2 * (B2 * C), by positivity, ?_⟩
 filter_upwards [H, H1, h.sol, h.lam1, UU_geR (1 / r), UU_ge 1] with m H H1 hs hl hmr hm i hi
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 obtain ⟨s1, s2, s3, s4⟩ := hs
 have hB0 : 0 < B m := by linarith
 have hi0 : 0 < i := by
  by_contra hc
  have : i = 0 := by omega
  subst this
  have := hi.2.2
  push_cast at this
  rw [sub_self, max_self] at this
  nlinarith [mul_pos hr hm0]
 obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
 obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
 have hk : k + 1 ≤ n + 1 := hi.1
 set m := n + 1 with hmn
 set g : ℕ → ℝ := fun j => u m k j - u m (k+1) j with hg
 have f := s4.flux hB0 (I := k) (J := n) (by omega) (by omega)
 have hsum : ∑ j ∈ range (n+1), om m j * (u m k j - u m (k+1) j) = ∑ j ∈ range (n+1), g j - g 0 / 2 := by
  rw [sum_range_succ', sum_range_succ' g, om_zero]
  have : ∑ j ∈ range n, om m (j+1) * (u m k (j+1) - u m (k+1) (j+1)) = ∑ j ∈ range n, g (j+1) := by
   apply sum_congr rfl
   intro j hj
   have := mem_range.1 hj
   rw [om_mid (by omega) (by omega), one_mul]
  rw [this]; simp only [hg]; ring
 rw [hsum] at f
 have eT := TA_eq (B := B) (u := u) hk
 rw [sum_range_succ] at eT
 change _ = B m * (∑ j ∈ range (n+1), g j + g m - g 0) at eT
 have pg : ∀ t, t ≤ m → pE m (u m) (k+1) t = -(m * g (m - t)) := by
  intro t ht; rw [pE_nat _ hk ht]; simp only [hg]; ring
 have g0 : |g 0| ≤ C / m := by
  have := H.1 (k+1) m hi
  rw [pg m le_rfl, Nat.sub_self, abs_neg, abs_mul, abs_of_pos hm0] at this
  rw [le_div_iff₀ hm0]; linarith
 have gm : |g m| ≤ C / m := by
  have := H.1 (k+1) 0 (hi.down (Nat.zero_le _))
  rw [pg 0 (Nat.zero_le _), Nat.sub_zero, abs_neg, abs_mul, abs_of_pos hm0] at this
  rw [le_div_iff₀ hm0]; linarith
 set S := ∑ i ∈ range (k+1), om m i * (u m i n - u m i (n+1)) with hS
 have hSb : |1 / B m * S| ≤ B2 * C1 / m := by
  have b1 : ∀ i ∈ range (k+1), |om m i * (u m i n - u m i (n+1))| ≤ B2 * C1 / m / m := by
   intro i hi
   have hi' := mem_range.1 hi
   have q := (H1 i (by omega)).2
   have ev := vE_y (m := m) (by omega) hB0 (u m) i 0
   rw [zero_add, vE_nat _ (by omega) (by omega), vE_nat _ (by omega) (by omega), Nat.sub_zero,
    show m - 1 = n by omega, hmn] at ev
   rw [ev, abs_mul, abs_of_pos (om_pos _ _), abs_div, abs_mul, abs_of_pos hB0, abs_of_pos hm0]
   calc _ ≤ 1 * (B2 * (C1 / m) / m) := by
         gcongr
         ·exact om_le _ _
    _ = _ := by ring
  have b2 : |S| ≤ B2 * C1 / m := by
   refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b1).trans ?_)
   rw [sum_const, card_range, nsmul_eq_mul]
   have : ((k+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
   calc _ ≤ (m:ℝ) * (B2 * C1 / m / m) := by gcongr
    _ = _ := by field_simp
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 1 * |S| := by gcongr; rw [div_le_one hB0]; exact s2
   _ ≤ _ := by rw [one_mul]; exact b2
 have hM := massb_strip s4 s2 s3 s1 hk
 have hM0 := s4.massb_nonneg (Sq.K0 hm) hB0 k n
 have e : TA B u m (k+1) m - Real.pi / 6 = lam m * massb m (9 / 10 * Real.log (m:ℝ) + 400) (B m) (u m) k n
   + (-(1 / B m * S) + (B m * g m - B m * (g 0 / 2))) := by
  rw [eT]; linear_combination f
 rw [e]
 have t1 : |lam m * massb m (9 / 10 * Real.log (m:ℝ) + 400) (B m) (u m) k n|
   ≤ (800 * Real.exp 800 + B2 * Real.sinh 2) * ((((k+1 : ℕ) : ℝ)) / m) ^ (1 / 10 : ℝ) := by
  rw [abs_mul, abs_of_pos s4.lam_pos, abs_of_nonneg hM0]
  have hc : ((k+1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
  rw [hc]
  calc _ ≤ 1 * massb m (9 / 10 * Real.log (m:ℝ) + 400) (B m) (u m) k n := by gcongr
   _ ≤ _ := by rw [one_mul]; exact hM
 have t2 : |B m * g m| ≤ B2 * (C / m) := by rw [abs_mul, abs_of_pos hB0]; gcongr
 have t3 : |B m * (g 0 / 2)| ≤ B2 * (C / m) := by
  rw [abs_mul, abs_of_pos hB0]; gcongr
  rw [abs_div, abs_two]; linarith [abs_nonneg (g 0)]
 have t4 : (B2 * C1 + 2 * (B2 * C)) / m = B2 * C1 / m + (B2 * (C / m) + B2 * (C / m)) := by ring
 rw [t4]
 refine (abs_add_le _ _).trans (add_le_add t1 ((abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)))
 exact (abs_sub _ _).trans (add_le_add t2 t3)
lemma Sq.Tmm (h : Sq B2 u B lam) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in UU, |TA B u m m m - Real.pi / 4| ≤ D / m := by
 have hB2 := h.hB2
 obtain ⟨C, hC, H⟩ := h.gp 1 (by norm_num)
 refine ⟨B2 * C, by positivity, ?_⟩
 filter_upwards [H, h.sol, UU_ge 2] with m H hs hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 obtain ⟨s1, s2, s3, s4⟩ := hs
 have hB0 : 0 < B m := by linarith
 obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
 set m := n + 1 with hmn
 have f := s4.flux_end (by omega) hB0
 rw [show m - 1 = n by omega] at f
 have eT := TA_eq (B := B) (u := u) (m := m) (k := n) le_rfl
 simp only [show n + 1 = m from rfl, s4.zero, sub_zero] at eT
 have hsum : ∑ j ∈ range (m+1), om m j * u m n j = ∑ j ∈ range (m+1), u m n j - u m n 0 / 2 - u m n m / 2 := by
  rw [sum_range_succ, sum_range_succ (fun j => u m n j), sum_range_succ', sum_range_succ' (fun j => u m n j), om_zero, om_self]
  have : ∑ j ∈ range n, om m (j+1) * u m n (j+1) = ∑ j ∈ range n, u m n (j+1) := by
   apply sum_congr rfl
   intro j hj
   have := mem_range.1 hj
   rw [om_mid (by omega) (by omega), one_mul]
  rw [this]; ring
 rw [hsum] at f
 have rr : ∀ t ≤ m, RI 1 m m t := fun t ht => ⟨le_rfl, ht, by rw [one_mul]; exact le_max_left _ _⟩
 have g0 : |u m n 0| ≤ C / m := by
  have := H.1 (n+1) m (rr m le_rfl)
  rw [pE_nat _ le_rfl le_rfl, Nat.sub_self, s4.zero, zero_sub, mul_neg, abs_neg, abs_mul, abs_of_pos hm0] at this
  rw [le_div_iff₀ hm0]; linarith
 have gm : |u m n m| ≤ C / m := by
  have := H.1 (n+1) 0 (rr 0 (Nat.zero_le _))
  rw [pE_nat _ le_rfl (Nat.zero_le _), Nat.sub_zero, s4.zero, zero_sub, mul_neg, abs_neg, abs_mul, abs_of_pos hm0] at this
  rw [le_div_iff₀ hm0]; linarith
 have e : TA B u m m m - Real.pi / 4 = B m * ((u m n m - u m n 0) / 2) := by
  rw [eT]; linear_combination f
 rw [e, abs_mul, abs_of_pos hB0, mul_div_assoc]
 gcongr
 rw [abs_div, abs_two]
 linarith [abs_sub (u m n m) (u m n 0)]
lemma Sq.vlog (h : Sq B2 u B lam) : ∀ᶠ m : ℕ in UU, ∀ i t : ℕ, i ≤ m → t ≤ m → (0 < i ∨ t < m) →
  0 ≤ vE m (u m) i t ∧ Real.exp (vE m (u m) i t) ≤ Real.exp 400 * (max (i:ℝ) ((m:ℝ) - t) / m) ^ (-(9 / 10) : ℝ) := by
 filter_upwards [h.sol, UU_ge 1] with m hs hm i t hi ht h0
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 obtain ⟨s1, s2, s3, s4⟩ := hs
 have hB0 : 0 < B m := by linarith
 rw [vE_nat _ hi ht]
 refine ⟨s4.nonneg _ _, ?_⟩
 set j := m - t with hj
 have hjr : (m:ℝ) - t = (j:ℝ) := by rw [hj, Nat.cast_sub ht]
 rw [hjr]
 set M := max (i:ℝ) (j:ℝ) with hM
 have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
 have hjm : (j:ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
 have hM0 : 0 < M := by
  rcases h0 with h | h
  ·exact lt_max_of_lt_left (by exact_mod_cast h)
  ·exact lt_max_of_lt_right (by exact_mod_cast (by omega : 0 < j))
 have hMm : M ≤ m := max_le hi' hjm
 have hlog : 0 ≤ Real.log (m / M) := Real.log_nonneg (by rw [le_div_iff₀ hM0]; linarith)
 have key : u m i j ≤ 9 / 10 * Real.log (m / M) + 400 := by
  by_cases hc : B m * j ≤ m
  ·refine (s4.logbd (Sq.K0 hm) s2 s1 hi hc).trans ?_
   have : (m:ℝ) / max (max (i:ℝ) (B m * j)) (B m) ≤ m / M := by
    apply div_le_div_of_nonneg_left hm0.le hM0
    apply le_max_of_le_left
    apply max_le_max le_rfl
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
   have := Real.log_le_log (by positivity) this
   linarith
  ·push Not at hc
   have := s4.far (Sq.K0 hm) hB0 hi (by omega : j ≤ m) hc.le hm
   linarith
 calc _ ≤ Real.exp (9 / 10 * Real.log (m / M) + 400) := Real.exp_le_exp.2 key
  _ = _ := by
   rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
   congr 1
   rw [← inv_div (m:ℝ) M, Real.log_inv]; ring
end
end
noncomputable section
open Topology Finset
def Rgn (x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ (0 < x ∨ y < 1)
lemma Rgn.reg {x y : ℝ} (h : Rgn x y) : Reg (max x (1 - y)) x y := (reg_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1
lemma Rgn.pos {x y : ℝ} (h : Rgn x y) : 0 < max x (1 - y) := (reg_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2
lemma Reg.rgn {r x y : ℝ} (h : Reg r x y) (hr : 0 < r) : Rgn x y := by
 refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
 rcases lt_max_iff.1 (hr.trans_le h.2.2.2.2) with h | h
 ·exact Or.inl h
 ·exact Or.inr (by linarith)
lemma T1.congr {f fx fy f' fx' fy' : ℝ → ℝ → ℝ} (h : T1 f fx fy) (h0 : ∀ x y, Rgn x y → f' x y = f x y)
  (h1 : ∀ x y, Rgn x y → fx' x y = fx x y) (h2 : ∀ x y, Rgn x y → fy' x y = fy x y) : T1 f' fx' fy' := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h r hr
 refine ⟨C, hC, fun x y x' y' a b => ?_⟩
 rw [h0 _ _ (a.rgn hr), h0 _ _ (b.rgn hr), h1 _ _ (a.rgn hr), h2 _ _ (a.rgn hr)]
 exact H x y x' y' a b
section alg
variable {φ ψ : ℕ → ℕ → ℕ → ℝ} {x y : ℝ}
lemma Gd.lim (h : Gd φ) (hr : Rgn x y) : Filter.Tendsto (fun m => φ m ⌊x * m⌋₊ ⌊y * m⌋₊) UU (𝓝 (LL φ x y)) :=
 h.tendsto hr.pos hr.reg
lemma LL_add (h1 : Gd φ) (h2 : Gd ψ) (hr : Rgn x y) : LL (fun m i t => φ m i t + ψ m i t) x y = LL φ x y + LL ψ x y :=
 LL_eq ((h1.lim hr).add (h2.lim hr))
lemma LL_sub (h1 : Gd φ) (h2 : Gd ψ) (hr : Rgn x y) : LL (fun m i t => φ m i t - ψ m i t) x y = LL φ x y - LL ψ x y :=
 LL_eq ((h1.lim hr).sub (h2.lim hr))
lemma LL_mul (h1 : Gd φ) (h2 : Gd ψ) (hr : Rgn x y) : LL (fun m i t => φ m i t * ψ m i t) x y = LL φ x y * LL ψ x y :=
 LL_eq ((h1.lim hr).mul (h2.lim hr))
lemma LL_neg (h1 : Gd φ) (hr : Rgn x y) : LL (fun m i t => - φ m i t) x y = - LL φ x y :=
 LL_eq (h1.lim hr).neg
lemma LL_const (β : ℕ → ℝ) : LL (fun m _ _ => β m) x y = UL β := rfl
end alg
structure Sol (B : ℝ) (c1 c2 p q a b d g : ℝ → ℝ → ℝ) : Prop where
 ta : T1 a (fun x y => -q x y * b x y - c1 x y * d x y) (fun x y => B * (p x y * b x y))
 tb : T1 b (fun x y => q x y * a x y) (fun x y => B * (-p x y * a x y - c2 x y * d x y))
 td : T1 d (fun x y => c1 x y * a x y) (fun x y => B * (c2 x y * b x y))
 tg : T1 g (fun x y => c2 x y * a x y) (fun x y => B * (c1 x y * b x y))
lemma Cf.sol {B2 : ℝ} {B : ℕ → ℝ} {c1 c2 p q : ℕ → ℕ → ℕ → ℝ} (h : Cf B2 B c1 c2 p q) (F0 : St) :
  Sol (UL B) (LL c1) (LL c2) (LL p) (LL q) (LL (fun m i t => (FA B c1 c2 p q F0 m i t).1))
   (LL (fun m i t => (FA B c1 c2 p q F0 m i t).2.1)) (LL (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.1))
   (LL (fun m i t => (FA B c1 c2 p q F0 m i t).2.2.2)) := by
 obtain ⟨ga, gb, gd, gg, da, db, dd, dg⟩ := h.frame F0
 have gB : Gd (fun m _ _ => B m) := Gd.const (C := B2) (h.hB.mono fun m hm => by rw [abs_of_pos hm.1]; exact hm.2)
 constructor
 ·refine (da.T1 ga ((h.gq.neg.mul gb).sub (h.g1.mul gd)) (gB.mul (h.gp.mul gb))).congr (fun _ _ _ => rfl) (fun x y hr => ?_) (fun x y hr => ?_)
  ·rw [LL_sub (h.gq.neg.mul gb) (h.g1.mul gd) hr, LL_mul h.gq.neg gb hr, LL_mul h.g1 gd hr, LL_neg h.gq hr]
  ·rw [LL_mul gB (h.gp.mul gb) hr, LL_mul h.gp gb hr, LL_const]
 ·refine (db.T1 gb (h.gq.mul ga) (gB.mul ((h.gp.neg.mul ga).sub (h.g2.mul gd)))).congr (fun _ _ _ => rfl) (fun x y hr => ?_) (fun x y hr => ?_)
  ·rw [LL_mul h.gq ga hr]
  ·rw [LL_mul gB ((h.gp.neg.mul ga).sub (h.g2.mul gd)) hr, LL_sub (h.gp.neg.mul ga) (h.g2.mul gd) hr, LL_mul h.gp.neg ga hr,
    LL_mul h.g2 gd hr, LL_neg h.gp hr, LL_const]
 ·refine (dd.T1 gd (h.g1.mul ga) (gB.mul (h.g2.mul gb))).congr (fun _ _ _ => rfl) (fun x y hr => ?_) (fun x y hr => ?_)
  ·rw [LL_mul h.g1 ga hr]
  ·rw [LL_mul gB (h.g2.mul gb) hr, LL_mul h.g2 gb hr, LL_const]
 ·refine (dg.T1 gg (h.g2.mul ga) (gB.mul (h.g1.mul gb))).congr (fun _ _ _ => rfl) (fun x y hr => ?_) (fun x y hr => ?_)
  ·rw [LL_mul h.g2 ga hr]
  ·rw [LL_mul gB (h.g1.mul gb) hr, LL_mul h.g1 gb hr, LL_const]
lemma LL_zero_zero (φ : ℕ → ℕ → ℕ → ℝ) (z : ℝ) (h : ∀ m, φ m 0 0 = z) : LL φ 0 0 = z := by
 apply LL_eq
 simp only [floor_zero', h]
 exact tendsto_const_nhds
structure Pk (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) : Prop where
 hB : 1 ≤ B
 lc : Lpz c
 ls : Lpz s
 lp : Lpz p
 lq : Lpz q
 c_pos : ∀ x y, Rgn x y → 0 < c x y
 s_nn : ∀ x y, Rgn x y → 0 ≤ s x y
 s_pos : ∀ x y, Rgn x y → x < 1 → 0 < s x y
 s_le : ∀ x y, Rgn x y → s x y ≤ c x y
 s_side : ∀ y, 0 ≤ y → y ≤ 1 → s 1 y = 0
 p_np : ∀ x y, Rgn x y → p x y ≤ 0
 q_nn : ∀ x y, Rgn x y → 0 ≤ q x y
 p_zero : ∀ y, 0 ≤ y → y < 1 → p 0 y = 0
 q_zero : ∀ x, 0 ≤ x → x ≤ 1 → q x 0 = 0
 q_one : ∀ x, 0 < x → x ≤ 1 → q x 1 = 0
 frN : ∀ a0 b0 d0 : ℝ, ∃ a b d g, Sol B s c p q a b d g ∧ a 0 0 = a0 ∧ b 0 0 = b0 ∧ d 0 0 = d0 ∧ g 0 0 = 0
 frD : ∀ a0 b0 d0 : ℝ, ∃ a b d g, Sol B c s p q a b d g ∧ a 0 0 = a0 ∧ b 0 0 = b0 ∧ d 0 0 = d0 ∧ g 0 0 = 0
 tT : T1 Th (fun x y => q x y + I x y) (fun x y => -(B * p x y))
 T0 : ∀ y, 0 ≤ y → y < 1 → Th 0 y = 0
 Tx0 : ∀ x, 0 ≤ x → x ≤ 1 → Th x 0 = 0
 T1m : ∃ C, 0 < C ∧ ∀ x, 0 < x → x ≤ 1 → |Th x 1 - Real.pi / 6| ≤ C * x ^ (1 / 10 : ℝ)
 T11 : Th 1 1 = Real.pi / 4
 tI : T1 I Ix (fun x y => B * (c x y * s x y))
 Ix0 : ∀ x, 0 ≤ x → x ≤ 1 → I x 0 = 0
 bd : ∃ C, 0 < C ∧ ∀ x y, Rgn x y → c x y ≤ C * (max x (1 - y)) ^ (-(9 / 10) : ℝ)
section
variable {B2 : ℝ} {u : ℕ → ℕ → ℕ → ℝ} {B lam : ℕ → ℝ}
lemma UU_inv (D : ℝ) : Filter.Tendsto (fun m : ℕ => D / (m:ℝ)) UU (𝓝 0) :=
 (tendsto_const_div_atTop_nhds_zero_nat D).mono_left UU_le
lemma ratio_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
  Filter.Tendsto (fun m : ℕ => max ((⌊x * m⌋₊ : ℕ) : ℝ) ((m:ℝ) - (⌊y * m⌋₊ : ℕ)) / m) UU (𝓝 (max x (1 - y))) := by
 have := (floor_ratio hx).max ((tendsto_const_nhds (x := (1:ℝ))).sub (floor_ratio hy))
 refine this.congr' ?_
 filter_upwards [UU_ge 1] with m hm
 have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
 rw [← max_div_div_right hm0.le, sub_div, div_self hm0.ne']
lemma Sq.Blim (h : Sq B2 u B lam) : Filter.Tendsto B UU (𝓝 (UL B)) := UL_tendsto h.Bbd
lemma Sq.Llim (h : Sq B2 u B lam) : Filter.Tendsto (fun m => √(lam m)) UU (𝓝 (UL fun m => √(lam m))) := UL_tendsto h.lambd
lemma Sq.lamge (h : Sq B2 u B lam) : ∀ᶠ m in UU, √(Real.pi / 12 / C0) ≤ √(lam m) := by
 filter_upwards [h.sol] with m hm
 exact Real.sqrt_le_sqrt (hm.2.2.2.lam_ge rfl hm.2.1 hm.1)
lemma l0_pos : 0 < √(Real.pi / 12 / C0) := by
 have := C0_pos; have := Real.pi_pos; positivity
lemma Sq.nn (h : Sq B2 u B lam) {x y : ℝ} (hr : Rgn x y) : ∀ᶠ m : ℕ in UU, 1 ≤ m ∧ ⌊x * m⌋₊ ≤ m ∧ ⌊y * m⌋₊ ≤ m ∧
  0 ≤ vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊ ∧ Real.exp (vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊)
   ≤ Real.exp 400 * (max ((⌊x * m⌋₊ : ℕ):ℝ) ((m:ℝ) - (⌊y * m⌋₊ : ℕ)) / m) ^ (-(9 / 10) : ℝ) := by
 filter_upwards [h.vlog, hr.reg.ri hr.pos, UU_ge 1] with m h1 h2 h3
 have hm0 : (0 : ℝ) < m := by exact_mod_cast h3
 refine ⟨h3, h2.1, h2.2.1, h1 _ _ h2.1 h2.2.1 ?_⟩
 have := h2.2.2
 have h4 : 0 < max x (1 - y) / 2 * m := mul_pos (half_pos hr.pos) hm0
 rcases le_max_iff.1 this with h | h
 ·left; exact_mod_cast h4.trans_le h
 ·right
  have := h4.trans_le h
  have : ((⌊y * m⌋₊ : ℕ) : ℝ) < m := by linarith
  exact_mod_cast this
theorem Sq.pk (h : Sq B2 u B lam) : ∃ Ix, Pk (UL B) (LL fun m => cE m (lam m) (u m)) (LL fun m => sE m (lam m) (u m))
  (LL fun m => pE m (u m)) (LL fun m => qE m (B m) (u m)) (LL (TA B u)) (LL (IA B lam u)) Ix := by
 obtain ⟨ψ, gψ, dψ⟩ := h.dI
 refine ⟨LL ψ, ?_⟩
 have hsqrt := Real.sqrt_nonneg
 have hB2 := h.hB2
 constructor
 ·exact ge_of_tendsto h.Blim (h.sol.mono fun m hm => hm.2.1)
 ·exact h.gc.Lpz
 ·exact h.gs.Lpz
 ·exact h.gp.Lpz
 ·exact h.gq.Lpz
 ·intro x y hr
  refine l0_pos.trans_le (ge_of_tendsto (h.gc.lim hr) ?_)
  filter_upwards [h.lamge] with m hm
  refine hm.trans ?_
  unfold cE
  exact le_mul_of_one_le_right (hsqrt _) (Real.one_le_cosh _)
 ·intro x y hr
  refine ge_of_tendsto (h.gs.lim hr) ?_
  filter_upwards [h.nn hr] with m hm
  exact mul_nonneg (hsqrt _) (Real.sinh_nonneg_iff.2 hm.2.2.2.1)
 ·intro x y hr hx1
  set δ := √(Real.pi / 12 / C0) * (Real.exp (-(Real.pi * B2)) * (Real.pi / (24 * B2))) with hδ
  have hpi := Real.pi_pos
  have hδ0 : 0 < δ := by have := l0_pos; positivity
  have l1 : Filter.Tendsto (fun m : ℕ => δ * (1 - ((⌊x * m⌋₊ : ℕ) : ℝ) / m)) UU (𝓝 (δ * (1 - x))) :=
   (tendsto_const_nhds.sub (floor_ratio hr.1)).const_mul δ
  refine lt_of_lt_of_le (mul_pos hδ0 (by linarith)) (le_of_tendsto_of_tendsto l1 (h.gs.lim hr) ?_)
  filter_upwards [h.nn hr, h.lamge, h.sol] with m h1 h2 h3
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1.1
  have hB0 : 0 < B m := by linarith [h3.2.1]
  have low := h3.2.2.2.low (Sq.K0 h1.1) h3.2.1 h3.1 (i := ⌊x * m⌋₊) (j := m - ⌊y * m⌋₊) h1.2.1 (by omega)
  rw [← vE_nat (u m) h1.2.1 h1.2.2.1] at low
  have hz : 0 ≤ 1 - ((⌊x * m⌋₊ : ℕ) : ℝ) / m := by
   rw [sub_nonneg, div_le_one hm0]; exact_mod_cast h1.2.1
  have e1 : Real.exp (-(Real.pi * B2)) * (Real.pi / (24 * B2)) ≤ Real.exp (-(Real.pi * B m)) * (Real.pi / (24 * B m)) := by
   have := h3.2.2.1
   gcongr
  have sh : vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊ ≤ Real.sinh (vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊) := Real.self_le_sinh_iff.2 h1.2.2.2.1
  unfold sE
  calc _ = √(Real.pi / 12 / C0) * (Real.exp (-(Real.pi * B2)) * (Real.pi / (24 * B2)) * (1 - ((⌊x * m⌋₊ : ℕ) : ℝ) / m)) := by rw [hδ]; ring
   _ ≤ √(lam m) * (Real.exp (-(Real.pi * B m)) * (Real.pi / (24 * B m)) * (1 - ((⌊x * m⌋₊ : ℕ) : ℝ) / m)) := by gcongr
   _ ≤ _ := by gcongr; exact low.trans sh
 ·intro x y hr
  refine le_of_tendsto_of_tendsto (h.gs.lim hr) (h.gc.lim hr) (Filter.Eventually.of_forall fun m => ?_)
  exact mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le (hsqrt _)
 ·intro y h0 h1
  apply LL_eq
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [h.sol, UU_ge 1] with m hs hm
  unfold sE vE
  rw [floor_one, Ue_side hs.2.2.2.zero, Real.sinh_zero, mul_zero]
 ·intro x y hr
  rcases hr.1.eq_or_lt with hx | hx
  ·subst hx
   obtain ⟨C, hC, H⟩ := h.p0 (half_pos hr.pos)
   refine le_of_tendsto_of_tendsto (h.gp.lim hr) (UU_inv C) ?_
   filter_upwards [H, hr.reg.ri hr.pos] with m h1 h2
   rw [floor_zero'] at h2 ⊢
   exact (le_abs_self _).trans (h1 _ h2)
  ·refine le_of_tendsto (h.gp.lim hr) ?_
   filter_upwards [h.sol, h.nn hr, UU_geR (1 / x)] with m hs hn hm
   rw [div_le_iff₀ hx] at hm
   have : 1 ≤ ⌊x * m⌋₊ := Nat.le_floor (by push_cast; linarith)
   obtain ⟨k, hk⟩ : ∃ k, ⌊x * m⌋₊ = k + 1 := ⟨⌊x * m⌋₊ - 1, by omega⟩
   have hle := hn.2.1
   rw [hk] at hle ⊢
   rw [pE_nat _ hle hn.2.2.1]
   have := hs.2.2.2.anti_x k (m - ⌊y * m⌋₊) (by omega)
   exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
 ·intro x y hr
  rcases hr.2.2.1.eq_or_lt with hy | hy
  ·subst hy
   obtain ⟨C, hC, H⟩ := h.q0
   have l0 := UU_inv (-C)
   refine le_of_tendsto_of_tendsto l0 (h.gq.lim hr) ?_
   filter_upwards [H, h.nn hr] with m h1 h2
   rw [floor_zero', neg_div]
   exact (abs_le.1 (h1 _ h2.2.1).1).1
  ·refine ge_of_tendsto (h.gq.lim hr) ?_
   filter_upwards [h.sol, h.nn hr, UU_geR (1 / y)] with m hs hn hm
   rw [div_le_iff₀ hy] at hm
   have : 1 ≤ ⌊y * m⌋₊ := Nat.le_floor (by push_cast; linarith)
   obtain ⟨k, hk⟩ : ∃ k, ⌊y * m⌋₊ = k + 1 := ⟨⌊y * m⌋₊ - 1, by omega⟩
   have hle := hn.2.2.1
   have hB0 : 0 < B m := by linarith [hs.2.1]
   have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.1
   rw [hk] at hle ⊢
   have e := vE_y (m := m) hn.1 hB0 (u m) ⌊x * m⌋₊ k
   rw [vE_nat _ hn.2.1 hle, vE_nat _ hn.2.1 (by omega)] at e
   have := hs.2.2.2.antiY (j := m - (k + 1)) (j' := m - k) (by omega) (by omega) ⌊x * m⌋₊
   have h3 : 0 ≤ B m * qE m (B m) (u m) ⌊x * m⌋₊ (k + 1) / m := by rw [← e]; linarith
   by_contra hc
   push Not at hc
   have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hB0 hc) hm0
   linarith
 ·intro y h0 h1
  have hr : Rgn 0 y := ⟨le_rfl, zero_le_one, h0, h1.le, Or.inr h1⟩
  obtain ⟨C, hC, H⟩ := h.p0 (half_pos hr.pos)
  apply LL_eq
  refine squeeze_zero_norm' ?_ (UU_inv C)
  filter_upwards [H, hr.reg.ri hr.pos] with m h1 h2
  rw [floor_zero'] at h2 ⊢
  exact h1 _ h2
 ·intro x h0 h1
  obtain ⟨C, hC, H⟩ := h.q0
  have hr : Rgn x 0 := ⟨h0, h1, le_rfl, zero_le_one, Or.inr zero_lt_one⟩
  apply LL_eq
  refine squeeze_zero_norm' ?_ (UU_inv C)
  filter_upwards [H, h.nn hr] with m h1 h2
  rw [floor_zero']
  exact (h1 _ h2.2.1).1
 ·intro x h0 h1
  have hr : Rgn x 1 := ⟨h0.le, h1, zero_le_one, le_rfl, Or.inl h0⟩
  rcases h1.eq_or_lt with hx | hx
  ·subst hx
   apply LL_eq
   refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
   filter_upwards [h.sol] with m hs
   unfold qE FQ
   rw [floor_one, Ue_side hs.2.2.2.zero, Ue_side hs.2.2.2.zero]; ring
  ·obtain ⟨C, hC, H⟩ := h.q1 (half_pos hr.pos)
   apply LL_eq
   refine squeeze_zero_norm' ?_ (UU_inv C)
   filter_upwards [H, hr.reg.ri hr.pos, UU_ge 1] with m h1 h2 h3
   have hm0 : (0 : ℝ) < m := by exact_mod_cast h3
   rw [floor_one] at h2 ⊢
   apply h1 _ h2
   have : ⌊x * m⌋₊ < m := by
    rw [Nat.floor_lt (by positivity)]
    nlinarith
   omega
 ·intro a0 b0 d0
  exact ⟨_, _, _, _, h.cfN.sol (a0, b0, d0, 0), LL_zero_zero _ _ fun m => rfl, LL_zero_zero _ _ fun m => rfl,
   LL_zero_zero _ _ fun m => rfl, LL_zero_zero _ _ fun m => rfl⟩
 ·intro a0 b0 d0
  exact ⟨_, _, _, _, h.cfD.sol (a0, b0, d0, 0), LL_zero_zero _ _ fun m => rfl, LL_zero_zero _ _ fun m => rfl,
   LL_zero_zero _ _ fun m => rfl, LL_zero_zero _ _ fun m => rfl⟩
 ·refine (h.dT.T1 h.gT (h.gq.add h.gI) (h.gB.mul h.gp).neg).congr (fun _ _ _ => rfl) (fun x y hr => ?_) (fun x y hr => ?_)
  ·rw [LL_add h.gq h.gI hr]
  ·rw [LL_neg (h.gB.mul h.gp) hr, LL_mul h.gB h.gp hr, LL_const]
 ·intro y h0 h1
  have hr : Rgn 0 y := ⟨le_rfl, zero_le_one, h0, h1.le, Or.inr h1⟩
  obtain ⟨C, hC, H⟩ := h.p0 (half_pos hr.pos)
  apply LL_eq
  refine squeeze_zero_norm' ?_ (UU_inv (B2 * C))
  filter_upwards [H, hr.reg.ri hr.pos, h.Bp, UU_ge 1] with m h1 h2 hB hm
  rw [floor_zero'] at h2 ⊢
  have := sum_bd (f := pE m (u m) 0) (C := C / m) (by positivity) hm h2.2.1 fun s hs => h1 s (h2.down hs.le)
  unfold TA Sm
  rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos hB.1, mul_div_assoc]
  exact mul_le_mul hB.2 this (abs_nonneg _) (by linarith)
 ·intro x h0 h1
  apply LL_eq
  have : ∀ m : ℕ, TA B u m ⌊x * m⌋₊ ⌊(0:ℝ) * m⌋₊ = 0 := by
   intro m; rw [floor_zero']; unfold TA Sm; simp
  simp only [this]; exact tendsto_const_nhds
 ·obtain ⟨C, hC, H⟩ := h.T1m
  refine ⟨C, hC, fun x h0 h1 => ?_⟩
  have hr : Rgn x 1 := ⟨h0.le, h1, zero_le_one, le_rfl, Or.inl h0⟩
  obtain ⟨D, hD, H⟩ := H _ (half_pos hr.pos)
  have l1 := (((floor_ratio h0.le).rpow_const (p := (1/10 : ℝ)) (Or.inr (by norm_num))).const_mul C).add (UU_inv D)
  rw [add_zero] at l1
  refine le_of_tendsto_of_tendsto ((h.gT.lim hr).sub_const _).abs l1 ?_
  filter_upwards [H, hr.reg.ri hr.pos] with m h1 h2
  rw [floor_one] at h2 ⊢
  exact h1 _ h2
 ·obtain ⟨D, hD, H⟩ := h.Tmm
  apply LL_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (UU_inv D)
  filter_upwards [H] with m h1
  rw [floor_one]; exact h1
 ·refine (dψ.T1 h.gI gψ (h.gB.mul (h.gc.mul h.gs))).congr (fun _ _ _ => rfl) (fun x y hr => rfl) (fun x y hr => ?_)
  rw [LL_mul h.gB (h.gc.mul h.gs) hr, LL_mul h.gc h.gs hr, LL_const]
 ·intro x h0 h1
  apply LL_eq
  have : ∀ m : ℕ, IA B lam u m ⌊x * m⌋₊ ⌊(0:ℝ) * m⌋₊ = 0 := by
   intro m; rw [floor_zero']; unfold IA Sm; simp
  simp only [this]; exact tendsto_const_nhds
 ·refine ⟨Real.exp 400, Real.exp_pos _, fun x y hr => ?_⟩
  have l1 := ((ratio_max hr.1 hr.2.2.1).rpow_const (p := (-(9/10) : ℝ)) (Or.inl hr.pos.ne')).const_mul (Real.exp 400)
  refine le_of_tendsto_of_tendsto (h.gc.lim hr) l1 ?_
  filter_upwards [h.nn hr, h.lam1] with m h1 h2
  unfold cE
  have hc : Real.cosh (vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊) ≤ Real.exp (vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊) := by
   rw [Real.cosh_eq]
   have := Real.exp_le_exp.2 (by linarith [h1.2.2.2.1] : -vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊ ≤ vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊)
   linarith
  have hl : √(lam m) ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; simpa using h2
  calc _ ≤ 1 * Real.exp (vE m (u m) ⌊x * m⌋₊ ⌊y * m⌋₊) := mul_le_mul hl hc (Real.cosh_pos _).le zero_le_one
   _ ≤ _ := by rw [one_mul]; exact h1.2.2.2.2
lemma Sq.cside (h : Sq B2 u B lam) {y : ℝ} : LL (fun m => cE m (lam m) (u m)) 1 y = UL (fun m => √(lam m)) := by
 apply LL_eq
 refine h.Llim.congr' ?_
 filter_upwards [h.sol] with m hs
 unfold cE vE
 rw [floor_one, Ue_side hs.2.2.2.zero, Real.cosh_zero, mul_one]
end
end
noncomputable section
open Topology Finset
lemma hd_of_sq {f : ℝ → ℝ} {f' x C : ℝ} {s : Set ℝ} (hC : 0 < C)
  (h : ∀ᶠ y in 𝓝[s] x, |f y - f x - (y - x) * f'| ≤ C * |y - x|^2) : HasDerivWithinAt f f' s x := by
 rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
 intro c hc
 have h2 : ∀ᶠ y in 𝓝[s] x, |y - x| < c / C := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have := Metric.ball_mem_nhds x (div_pos hc hC)
  filter_upwards [this] with y hy
  rwa [Metric.mem_ball, Real.dist_eq] at hy
 filter_upwards [h, h2] with y h3 h4
 rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
 rw [lt_div_iff₀ hC] at h4
 refine h3.trans ?_
 have := abs_nonneg (y - x)
 nlinarith
lemma near_reg {x y x' y' : ℝ} (h : Rgn x y) (hx0 : 0 ≤ x') (hx1 : x' ≤ 1) (hy0 : 0 ≤ y') (hy1 : y' ≤ 1)
  (h1 : |x' - x| < max x (1 - y) / 2) (h2 : |y' - y| < max x (1 - y) / 2) : Reg (max x (1 - y) / 2) x' y' := by
 refine ⟨hx0, hx1, hy0, hy1, ?_⟩
 rw [abs_lt] at h1 h2
 have hp := h.pos
 rcases le_total x (1 - y) with hh | hh
 ·rw [max_eq_right hh] at *
  exact le_max_of_le_right (by linarith)
 ·rw [max_eq_left hh] at *
  exact le_max_of_le_left (by linarith)
lemma ev_near {x δ : ℝ} (hδ : 0 < δ) (s : Set ℝ) : ∀ᶠ y in 𝓝[s] x, y ∈ s ∧ |y - x| < δ := by
 refine Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[s] x, y ∈ s) ?_
 apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
 filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
 rwa [Metric.mem_ball, Real.dist_eq] at hy
lemma T1.dy {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) {x y : ℝ} (hr : Rgn x y) :
  HasDerivWithinAt (fun y => f x y) (fy x y) (Set.Icc 0 1) y := by
 have hp := half_pos hr.pos
 obtain ⟨C, hC, H⟩ := h _ hp
 apply hd_of_sq hC
 filter_upwards [ev_near hp (Set.Icc 0 1)] with y' hy'
 have := H x y x y' (hr.reg.mono (by linarith [hr.pos])) (near_reg hr hr.1 hr.2.1 hy'.1.1 hy'.1.2 (by simpa using hp) hy'.2)
 simpa using this
lemma T1.dx {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) {x y : ℝ} (hr : Rgn x y) :
  HasDerivWithinAt (fun x => f x y) (fx x y) (Set.Icc 0 1) x := by
 have hp := half_pos hr.pos
 obtain ⟨C, hC, H⟩ := h _ hp
 apply hd_of_sq hC
 filter_upwards [ev_near hp (Set.Icc 0 1)] with x' hx'
 have := H x y x' y (hr.reg.mono (by linarith [hr.pos])) (near_reg hr hx'.1.1 hx'.1.2 hr.2.2.1 hr.2.2.2.1 hx'.2 (by simpa using hp))
 simpa using this
lemma mono1 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
  (h : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) : f a ≤ f b :=
 monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (fun x hx => (hf x hx).continuousWithinAt)
  (fun x hx => (hf x (interior_subset hx)).mono interior_subset) (fun x hx => h x (interior_subset hx))
  ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
lemma smono1 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
  (h : ∀ x ∈ Set.Ioo a b, 0 < f' x) : f a < f b :=
 strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (fun x hx => (hf x hx).continuousWithinAt)
  (fun x hx => (hf x (interior_subset hx)).mono interior_subset) (fun x hx => h x (by rwa [interior_Icc] at hx))
  ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
lemma const1 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) x) :
  f b = f a := by
 apply le_antisymm
 ·have := mono1 (f := fun x => -f x) (f' := fun _ => 0) hab (fun x hx => by have := (hf x hx).neg; rw [neg_zero] at this; exact this) (fun _ _ => le_rfl)
  simpa using this
 ·exact mono1 (f' := fun _ => 0) hab hf (fun _ _ => le_rfl)
structure Sd (k θm : ℝ) (a b d th w : ℝ → ℝ) : Prop where
 hk : 0 < k
 hw : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ w y
 da : ∀ y ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt a (-(w y * b y)) (Set.Icc 0 1) y
 db : ∀ y ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt b (w y * a y - k * d y) (Set.Icc 0 1) y
 dd : ∀ y ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt d (k * b y) (Set.Icc 0 1) y
 dth : ∀ y ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt th (w y) (Set.Icc 0 1) y
 a0 : a 0 = 0
 b0 : b 0 = 1
 d0 : d 0 = 0
 th0 : th 0 = 0
 th1 : th 1 = θm
section
variable {k θm : ℝ} {a b d th w : ℝ → ℝ}
lemma sub01 {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hz : z ∈ Set.Icc x y) : z ∈ Set.Icc (0:ℝ) 1 :=
 ⟨hx.trans hz.1, hz.2.trans hy⟩
lemma ss01 {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : Set.Icc x y ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc hx hy
lemma Sd.unit (h : Sd k θm a b d th w) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : a y ^ 2 + b y ^ 2 + d y ^ 2 = 1 := by
 have := const1 (f := fun y => a y ^ 2 + b y ^ 2 + d y ^ 2) h0 (fun x hx => by
  have hx' := sub01 le_rfl h1 hx
  refine (((((h.da x hx').pow 2).add ((h.db x hx').pow 2)).add ((h.dd x hx').pow 2)).mono (ss01 le_rfl h1)).congr_deriv ?_
  norm_num; ring)
 simp only [h.a0, h.b0, h.d0] at this
 linarith
lemma Sd.lower (h : Sd k θm a b d th w) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1 - θm ^ 2 / 2 - k ^ 2 / 2 ≤ b y := by
 have hb : ∀ x ∈ Set.Icc (0:ℝ) 1, |b x| ≤ 1 := by
  intro x hx
  have := h.unit hx.1 hx.2
  rw [abs_le_one_iff_mul_self_le_one]
  nlinarith [sq_nonneg (a x), sq_nonneg (d x)]
 have hk := h.hk
 have ha1 : ∀ x ∈ Set.Icc (0:ℝ) 1, a x ≤ th x ∧ -th x ≤ a x := by
  intro x hx
  constructor
  ·have := mono1 (f := fun y => th y - a y) (f' := fun y => w y - -(w y * b y)) hx.1 (fun z hz =>
    ((h.dth z (sub01 le_rfl hx.2 hz)).sub (h.da z (sub01 le_rfl hx.2 hz))).mono (ss01 le_rfl hx.2)) (fun z hz => by
     have hz' := sub01 le_rfl hx.2 hz
     have := h.hw z hz'
     have := (abs_le.1 (hb z hz')).1
     nlinarith)
   simp only [h.a0, h.th0] at this; linarith
  ·have := mono1 (f := fun y => th y + a y) (f' := fun y => w y + -(w y * b y)) hx.1 (fun z hz =>
    ((h.dth z (sub01 le_rfl hx.2 hz)).add (h.da z (sub01 le_rfl hx.2 hz))).mono (ss01 le_rfl hx.2)) (fun z hz => by
     have hz' := sub01 le_rfl hx.2 hz
     have := h.hw z hz'
     have := (abs_le.1 (hb z hz')).2
     nlinarith)
   simp only [h.a0, h.th0] at this; linarith
 have hd1 : ∀ x ∈ Set.Icc (0:ℝ) 1, d x ≤ k * x := by
  intro x hx
  have := mono1 (f := fun y => k * y - d y) (f' := fun y => k * 1 - k * b y) hx.1 (fun z hz =>
    (((hasDerivWithinAt_id z _).const_mul k).sub (h.dd z (sub01 le_rfl hx.2 hz))).mono (ss01 le_rfl hx.2)) (fun z hz => by
     have hz' := sub01 le_rfl hx.2 hz
     have := (abs_le.1 (hb z hz')).2
     nlinarith)
  simp only [h.d0] at this; linarith
 have key := mono1 (f := fun y => b y + (th y ^ 2 / 2 + k ^ 2 * y ^ 2 / 2))
  (f' := fun y => (w y * a y - k * d y) + (th y * w y + k ^ 2 * y)) h0 (fun z hz => by
   have hz' := sub01 le_rfl h1 hz
   refine (((h.db z hz').add ((((h.dth z hz').pow 2).div_const 2).add ((((hasDerivWithinAt_id z _).pow 2).const_mul (k^2)).div_const 2))).mono (ss01 le_rfl h1)).congr_deriv ?_
   norm_num; ring) (fun z hz => by
   have hz' := sub01 le_rfl h1 hz
   have e1 := (ha1 z hz').2
   have e2 := hd1 z hz'
   have e3 := h.hw z hz'
   nlinarith)
 simp only [h.b0, h.th0] at key
 have th_mono : 0 ≤ th y ∧ th y ≤ θm := by
  constructor
  ·have := mono1 (f := th) (f' := w) h0 (fun z hz => (h.dth z (sub01 le_rfl h1 hz)).mono (ss01 le_rfl h1)) (fun z hz => h.hw z (sub01 le_rfl h1 hz))
   rwa [h.th0] at this
  ·have := mono1 (f := th) (f' := w) h1 (fun z hz => (h.dth z (sub01 h0 le_rfl hz)).mono (ss01 h0 le_rfl)) (fun z hz => h.hw z (sub01 h0 le_rfl hz))
   rwa [h.th1] at this
 have e1 : th y ^ 2 ≤ θm ^ 2 := by nlinarith
 have e2 : k ^ 2 * y ^ 2 ≤ k ^ 2 := by
  have : y ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg k]
 linarith
lemma Sd.signs (h : Sd k θm a b d th w) (hb : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b y) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
  0 < d y ∧ a y ≤ 0 := by
 have hk := h.hk
 constructor
 ·have hc : ContinuousWithinAt b (Set.Icc 0 1) 0 := (h.db 0 ⟨le_rfl, zero_le_one⟩).continuousWithinAt
  have h2 : ∀ᶠ z in 𝓝[Set.Icc 0 1] (0:ℝ), 0 < b z := by
   apply hc.eventually (lt_mem_nhds _)
   rw [h.b0]; norm_num
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨ε, hε, H⟩ := h2
  set δ := min (ε / 2) y with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) h0
  have hδy : δ ≤ y := min_le_right _ _
  have s1 := smono1 (f := d) (f' := fun y => k * b y) hδ0 (fun z hz => (h.dd z (sub01 le_rfl (hδy.trans h1) hz)).mono (ss01 le_rfl (hδy.trans h1)))
   (fun z hz => by
    have : z < ε := by linarith [hz.2, min_le_left (ε / 2) y]
    have := H (y := z) (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact this) ⟨hz.1.le, by linarith [hz.2]⟩
    positivity)
  have s2 := mono1 (f := d) (f' := fun y => k * b y) hδy (fun z hz => (h.dd z (sub01 hδ0.le h1 hz)).mono (ss01 hδ0.le h1))
   (fun z hz => mul_nonneg hk.le (hb z (sub01 hδ0.le h1 hz)))
  rw [h.d0] at s1
  linarith
 ·have := mono1 (f := fun y => -a y) (f' := fun y => - -(w y * b y)) h0.le (fun z hz => ((h.da z (sub01 le_rfl h1 hz)).mono (ss01 le_rfl h1)).neg)
   (fun z hz => by
    have hz' := sub01 le_rfl h1 hz
    rw [neg_neg]; exact mul_nonneg (h.hw z hz') (hb z hz'))
  simp only [h.a0] at this; linarith
lemma Sd.zero_end (h : Sd k θm a b d th w) (hb : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b y) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
  0 < b y := by
 rcases h0.eq_or_lt with hy | hy
 ·rw [← hy, h.b0]; norm_num
 rcases (hb y ⟨h0, h1.le⟩).eq_or_lt with hh | hh
 ·exfalso
  have := smono1 (f := fun y => -b y) (f' := fun y => -(w y * a y - k * d y)) h1
   (fun z hz => ((h.db z (sub01 h0 le_rfl hz)).mono (ss01 h0 le_rfl)).neg) (fun z hz => by
    have hz' := sub01 h0 le_rfl ⟨hz.1.le, hz.2.le⟩
    have := h.signs hb (hy.trans hz.1) hz.2.le
    have := mul_nonpos_of_nonneg_of_nonpos (h.hw z hz') this.2
    have := mul_pos h.hk (h.signs hb (hy.trans hz.1) hz.2.le).1
    linarith)
  have := hb 1 ⟨zero_le_one, le_rfl⟩
  linarith
 ·exact hh
lemma Sd.not_long (h : Sd k θm a b d th w) (hb : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b y) (hk2 : 2 ≤ k) : False := by
 have hk := h.hk
 set y := 2 / k with hy
 have hy0 : 0 < y := by positivity
 have hy1 : y ≤ 1 := by rw [hy, div_le_one hk]; exact hk2
 have hs := h.signs hb hy0 hy1
 have key := mono1 (f := fun y => d y * Real.cos (k * y) - b y * Real.sin (k * y))
  (f' := fun y => -(w y * a y) * Real.sin (k * y)) hy0.le (fun z hz => by
   have hz' := sub01 le_rfl hy1 hz
   have dk : HasDerivWithinAt (fun y : ℝ => k * y) k (Set.Icc 0 1) z := by
    simpa using (hasDerivWithinAt_id z (Set.Icc (0:ℝ) 1)).const_mul k
   have dc := (Real.hasDerivAt_cos (k * z)).comp_hasDerivWithinAt z dk
   have ds := (Real.hasDerivAt_sin (k * z)).comp_hasDerivWithinAt z dk
   refine ((((h.dd z hz').mul dc).sub ((h.db z hz').mul ds)).mono (ss01 le_rfl hy1)).congr_deriv ?_
   simp only [Function.comp]; ring) (fun z hz => by
   have hz' := sub01 le_rfl hy1 hz
   have az : a z ≤ 0 := by
    rcases hz'.1.eq_or_lt with h' | h'
    ·rw [← h', h.a0]
    ·exact (h.signs hb h' hz'.2).2
   have : 0 ≤ Real.sin (k * z) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk.le hz'.1)
    have : k * z ≤ k * y := by gcongr; exact hz.2
    have e : k * y = 2 := by rw [hy]; field_simp
    linarith [Real.pi_gt_three]
   have := mul_nonneg (h.hw z hz') (neg_nonneg.2 az)
   have := mul_nonneg this ‹0 ≤ Real.sin (k * z)›
   linarith)
 have e : k * y = 2 := by rw [hy]; field_simp
 simp only [h.d0, e, mul_zero, Real.sin_zero, zero_mul, sub_self] at key
 have hs2 : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
 have hc2 : Real.cos 2 < 0 := Real.cos_two_neg
 have := hb y ⟨hy0.le, hy1⟩
 nlinarith [mul_pos hs.1 (neg_pos.2 hc2), mul_nonneg this hs2.le]
end
def ph (m : ℕ) (z : (ℕ → ℕ → ℝ) × ℝ × ℝ) (t : ℕ) : ℝ :=
 (fr (1 / m) (max z.2.2 1) (sE m z.2.1 z.1) (cE m z.2.1 z.1) (pE m z.1) (qE m (max z.2.2 1) z.1) (0, 1, 0, 0) m t).2.1
lemma Ue_cont (m : ℕ) (i j : ℤ) : Continuous fun z : (ℕ → ℕ → ℝ) × ℝ × ℝ => Ue m z.1 i j := by
 unfold Ue
 have : ∀ a b : ℕ, Continuous fun z : (ℕ → ℕ → ℝ) × ℝ × ℝ => z.1 a b := fun a b =>
  (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
 split_ifs
 ·exact this _ _
 ·exact (this _ _).neg
lemma fr_cont {Z : Type*} [TopologicalSpace Z] {h : ℝ} {B : Z → ℝ} {c1 c2 p q : Z → ℕ → ℕ → ℝ} {F0 : St} (hB : Continuous B)
  (h1 : ∀ i t, Continuous fun z => c1 z i t) (h2 : ∀ i t, Continuous fun z => c2 z i t)
  (hp : ∀ i t, Continuous fun z => p z i t) (hq : ∀ i t, Continuous fun z => q z i t) (i t : ℕ) :
  Continuous fun z => fr h (B z) (c1 z) (c2 z) (p z) (q z) F0 i t := by
 have r0 : ∀ i, Continuous fun z => rowF h (c1 z) (c2 z) (q z) F0 i := by
  intro i
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
   have := h1 i 0
   have := h2 i 0
   have := hq i 0
   simp only [rowF, stX]
   fun_prop
 induction t with
 | zero => exact r0 i
 | succ t ih =>
  have := h1 i t
  have := h2 i t
  have := hp i t
  simp only [fr, stY]
  fun_prop
lemma ph_cont (m t : ℕ) : Continuous fun z => ph m z t := by
 have hB : Continuous fun z : (ℕ → ℕ → ℝ) × ℝ × ℝ => max z.2.2 1 := by fun_prop
 have hB0 : ∀ z : (ℕ → ℕ → ℝ) × ℝ × ℝ, max z.2.2 1 ≠ 0 := fun z => (lt_max_of_lt_right zero_lt_one).ne'
 have hv : ∀ i t, Continuous fun z : (ℕ → ℕ → ℝ) × ℝ × ℝ => vE m z.1 i t := fun i t => Ue_cont m _ _
 have hl : Continuous fun z : (ℕ → ℕ → ℝ) × ℝ × ℝ => √z.2.1 := by fun_prop
 unfold ph
 refine (fr_cont (Z := (ℕ → ℕ → ℝ) × ℝ × ℝ) (c1 := fun z => sE m z.2.1 z.1) (c2 := fun z => cE m z.2.1 z.1) (p := fun z => pE m z.1)
  (q := fun z => qE m (max z.2.2 1) z.1) hB (fun i t => ?_) (fun i t => ?_) (fun i t => ?_) (fun i t => ?_) m t).snd.fst
 ·exact hl.mul (Real.continuous_sinh.comp (hv i t))
 ·exact hl.mul (Real.continuous_cosh.comp (hv i t))
 ·exact continuous_const.mul ((Ue_cont m _ _).sub (Ue_cont m _ _))
 ·exact ((continuous_const.div hB hB0).mul ((Ue_cont m _ _).sub (Ue_cont m _ _))).neg
def bA (B lam : ℕ → ℝ) (u : ℕ → ℕ → ℕ → ℝ) (m i t : ℕ) : ℝ :=
 (FA B (fun m => sE m (lam m) (u m)) (fun m => cE m (lam m) (u m)) (fun m => pE m (u m)) (fun m => qE m (B m) (u m)) (0, 1, 0, 0) m i t).2.1
theorem exists_sq : ∃ (B2 : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (B lam : ℕ → ℝ), Sq B2 u B lam ∧ 2 ≤ B2 * √(Real.pi / 12 / C0) ∧
  ((∀ᶠ m in UU, (∀ t ≤ m, 0 ≤ bA B lam u m m t) ∧ ∃ t ≤ m, bA B lam u m m t = 0) ∨
   (∀ᶠ m in UU, B m = 11 / 10 ∧ ∃ t ≤ m, bA B lam u m m t ≤ 0) ∨
   (∀ᶠ m in UU, B m = B2 ∧ ∀ t ≤ m, 0 ≤ bA B lam u m m t)) := by
 have hl0 := l0_pos
 set l0 := √(Real.pi / 12 / C0) with hl
 set B2 := 2 + 2 / l0 with hB2
 have hB2' : 2 ≤ B2 := by have : 0 < 2 / l0 := by positivity
                          linarith
 have ne : ∀ m : ℕ, (range (m+1)).Nonempty := fun m => ⟨0, by simp⟩
 have ex : ∀ m : ℕ, ∃ (u : ℕ → ℕ → ℝ) (B lam : ℝ), 2 ≤ m → 11 / 10 ≤ B ∧ B ≤ B2 ∧ DiscSol m (9 / 10 * Real.log m + 400) B lam u ∧
   ((range (m+1)).inf' (ne m) (ph m (u, lam, B)) = 0 ∨ (B = 11 / 10 ∧ (range (m+1)).inf' (ne m) (ph m (u, lam, B)) ≤ 0) ∨
    (B = B2 ∧ 0 ≤ (range (m+1)).inf' (ne m) (ph m (u, lam, B)))) := by
  intro m
  by_cases hm : 2 ≤ m
  ·obtain ⟨u, B, lam, H⟩ := exists_disc hm (Sq.K0 (by omega : 1 ≤ m)) (B1 := 11 / 10) (B2 := B2) (by norm_num) (by linarith)
    (fun z => (range (m+1)).inf' (ne m) (ph m z)) (Continuous.finset_inf'_apply (ne m) fun t _ => ph_cont m t)
   exact ⟨u, B, lam, fun _ => H⟩
  ·exact ⟨fun _ _ => 0, 0, 0, fun h => absurd h hm⟩
 choose u B lam H using ex
 refine ⟨B2, u, B, lam, ⟨by linarith, ?_⟩, ?_, ?_⟩
 ·filter_upwards [UU_ge 2, UU_geR (1000 * B2)] with m hm hm2
  obtain ⟨h1, h2, h3, -⟩ := H m hm
  exact ⟨by linarith, by linarith, h2, h3⟩
 ·rw [hB2, add_mul, div_mul_cancel₀ _ hl0.ne']
  have : 0 < 2 * l0 := by positivity
  linarith
 ·have e : ∀ m, 2 ≤ m → ∀ t, ph m (u m, lam m, B m) t = bA B lam u m m t := by
   intro m hm t
   have := (H m hm).1
   unfold ph bA FA
   rw [show max (B m) 1 = B m from max_eq_left (by linarith)]
  have key : ∀ᶠ m in UU, ((∀ t ≤ m, 0 ≤ bA B lam u m m t) ∧ ∃ t ≤ m, bA B lam u m m t = 0) ∨
    ((B m = 11 / 10 ∧ ∃ t ≤ m, bA B lam u m m t ≤ 0) ∨ (B m = B2 ∧ ∀ t ≤ m, 0 ≤ bA B lam u m m t)) := by
   filter_upwards [UU_ge 2] with m hm
   obtain ⟨t0, ht0, ht⟩ := Finset.exists_mem_eq_inf' (ne m) (ph m (u m, lam m, B m))
   have ht1 : t0 ≤ m := by have := mem_range.1 ht0; omega
   have lb : ∀ t ≤ m, (range (m+1)).inf' (ne m) (ph m (u m, lam m, B m)) ≤ bA B lam u m m t := fun t h => by
    rw [← e m hm]; exact Finset.inf'_le _ (mem_range.2 (by omega))
   rw [e m hm] at ht
   rcases (H m hm).2.2.2 with h | h | h
   ·left; exact ⟨fun t h' => h ▸ lb t h', t0, ht1, by rw [← ht, h]⟩
   ·right; left; exact ⟨h.1, t0, ht1, by rw [← ht]; exact h.2⟩
   ·right; right; exact ⟨h.1, fun t h' => h.2.trans (lb t h')⟩
  rcases UU_or key with h | h
  ·exact Or.inl h
  ·exact Or.inr (UU_or h)
lemma side_seq {φ : ℕ → ℕ → ℕ → ℝ} (hg : Gd φ) (P : ℕ → ℝ → Prop) (h : ∀ᶠ m in UU, ∃ t ≤ m, P m (φ m m t)) :
  ∃ y ∈ Set.Icc (0:ℝ) 1, ∃ g : ℕ → ℝ, (∀ᶠ m in UU, P m (g m)) ∧ Filter.Tendsto g UU (𝓝 (LL φ 1 y)) := by
 have ex : ∀ m : ℕ, ∃ t : ℕ, (∃ t ≤ m, P m (φ m m t)) → t ≤ m ∧ P m (φ m m t) := by
  intro m
  by_cases hh : ∃ t ≤ m, P m (φ m m t)
  ·obtain ⟨t, h1, h2⟩ := hh; exact ⟨t, fun _ => ⟨h1, h2⟩⟩
  ·exact ⟨0, fun h => absurd h hh⟩
 choose T hT using ex
 have hT' : ∀ᶠ m in UU, T m ≤ m ∧ P m (φ m m (T m)) := h.mono fun m hm => hT m hm
 have r01 : ∀ᶠ m : ℕ in UU, 0 ≤ (T m : ℝ) / m ∧ (T m : ℝ) / m ≤ 1 := by
  filter_upwards [hT', UU_ge 1] with m h1 h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h2
  exact ⟨by positivity, by rw [div_le_one hm0]; exact_mod_cast h1.1⟩
 have l := UL_tendsto (g := fun m : ℕ => (T m : ℝ) / m) (C := 1) (r01.mono fun m hm => by rw [abs_of_nonneg hm.1]; exact hm.2)
 set y := UL (fun m : ℕ => (T m : ℝ) / m) with hy
 have y0 : 0 ≤ y := ge_of_tendsto l (r01.mono fun m hm => hm.1)
 have y1 : y ≤ 1 := le_of_tendsto l (r01.mono fun m hm => hm.2)
 refine ⟨y, ⟨y0, y1⟩, fun m => φ m m (T m), hT'.mono fun m hm => hm.2, ?_⟩
 refine hg.tendsto' (r := 1) one_pos ⟨zero_le_one, le_rfl, y0, y1, le_max_left _ _⟩ (I := fun m => m) (T := T) ?_ l ?_
 ·refine tendsto_const_nhds.congr' ?_
  filter_upwards [UU_ge 1] with m h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h2
  rw [div_self hm0.ne']
 ·filter_upwards [hT'] with m h1
  refine ⟨le_rfl, h1.1, le_max_of_le_left ?_⟩
  have : (0:ℝ) ≤ m := Nat.cast_nonneg _
  linarith
theorem exists_pk : ∃ (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ), Pk B c s p q Th I Ix ∧
  ∃ a b d g, Sol B s c p q a b d g ∧ a 0 0 = 0 ∧ b 0 0 = 1 ∧ d 0 0 = 0 ∧ g 0 0 = 0 ∧
   (∀ y, 0 ≤ y → y < 1 → 0 < b 1 y) ∧ b 1 1 = 0 := by
 obtain ⟨B2, u, B, lam, h, hB2l, hcase⟩ := exists_sq
 obtain ⟨Ix, pk⟩ := h.pk
 refine ⟨_, _, _, _, _, _, _, Ix, pk, ?_⟩
 have fr := h.cfN.frame (0, 1, 0, 0)
 have so := h.cfN.sol (0, 1, 0, 0)
 set a := LL (fun m i t => (FA B (fun m => sE m (lam m) (u m)) (fun m => cE m (lam m) (u m)) (fun m => pE m (u m)) (fun m => qE m (B m) (u m)) (0, 1, 0, 0) m i t).1) with ha
 set d := LL (fun m i t => (FA B (fun m => sE m (lam m) (u m)) (fun m => cE m (lam m) (u m)) (fun m => pE m (u m)) (fun m => qE m (B m) (u m)) (0, 1, 0, 0) m i t).2.2.1) with hd
 set g := LL (fun m i t => (FA B (fun m => sE m (lam m) (u m)) (fun m => cE m (lam m) (u m)) (fun m => pE m (u m)) (fun m => qE m (B m) (u m)) (0, 1, 0, 0) m i t).2.2.2) with hgg
 have gb : Gd (bA B lam u) := fr.2.1
 change Sol _ _ _ _ _ a (LL (bA B lam u)) d g at so
 set b := LL (bA B lam u) with hb
 have a00 : a 0 0 = 0 := LL_zero_zero _ _ fun m => rfl
 have b00 : b 0 0 = 1 := LL_zero_zero _ _ fun m => rfl
 have d00 : d 0 0 = 0 := LL_zero_zero _ _ fun m => rfl
 have g00 : g 0 0 = 0 := LL_zero_zero _ _ fun m => rfl
 refine ⟨a, b, d, g, so, a00, b00, d00, g00, ?_⟩
 set L := UL (fun m => √(lam m)) with hL
 have hL0 : √(Real.pi / 12 / C0) ≤ L := ge_of_tendsto h.Llim h.lamge
 have hL1 : L ≤ 1 := le_of_tendsto h.Llim (h.lambd.mono fun m hm => (le_abs_self _).trans hm)
 have hLp : 0 < L := l0_pos.trans_le hL0
 have rg0 : ∀ x ∈ Set.Icc (0:ℝ) 1, Rgn x 0 := fun x hx => ⟨hx.1, hx.2, le_rfl, zero_le_one, Or.inr zero_lt_one⟩
 have rg1 : ∀ y ∈ Set.Icc (0:ℝ) 1, Rgn 1 y := fun x hx => ⟨zero_le_one, le_rfl, hx.1, hx.2, Or.inl zero_lt_one⟩
 have hb0 : ∀ x ∈ Set.Icc (0:ℝ) 1, b x 0 = 1 := by
  intro x hx
  rw [← b00]
  refine const1 (f := fun x => b x 0) hx.1 fun z hz => ?_
  have hz' := sub01 le_rfl hx.2 hz
  refine ((so.tb.dx (rg0 z hz')).mono (ss01 le_rfl hx.2)).congr_deriv ?_
  rw [pk.q_zero z hz'.1 hz'.2, zero_mul]
 have hn0 : a 1 0 ^ 2 + d 1 0 ^ 2 = 0 := by
  have := const1 (f := fun x => a x 0 ^ 2 + d x 0 ^ 2) zero_le_one fun z hz => by
   refine (((so.ta.dx (rg0 z hz)).pow 2).add ((so.td.dx (rg0 z hz)).pow 2)).congr_deriv ?_
   rw [pk.q_zero z hz.1 hz.2]; norm_num; ring
  simp only [a00, d00] at this
  simpa using this
 have a10 : a 1 0 = 0 := by nlinarith [sq_nonneg (a 1 0), sq_nonneg (d 1 0)]
 have d10 : d 1 0 = 0 := by nlinarith [sq_nonneg (a 1 0), sq_nonneg (d 1 0)]
 have hBp : 0 < UL B := by linarith [pk.hB]
 have sd : Sd (UL B * L) (Real.pi / 4) (fun y => a 1 y) (fun y => b 1 y) (fun y => d 1 y) (fun y => LL (TA B u) 1 y)
   (fun y => -(UL B * LL (fun m => pE m (u m)) 1 y)) := by
  constructor
  ·positivity
  ·intro y hy
   have := pk.p_np 1 y (rg1 y hy)
   nlinarith
  ·intro y hy
   refine (so.ta.dy (rg1 y hy)).congr_deriv ?_
   ring
  ·intro y hy
   refine (so.tb.dy (rg1 y hy)).congr_deriv ?_
   rw [h.cside]; ring
  ·intro y hy
   refine (so.td.dy (rg1 y hy)).congr_deriv ?_
   rw [h.cside]; ring
  ·intro y hy
   exact pk.tT.dy (rg1 y hy)
  ·exact a10
  ·exact hb0 1 ⟨zero_le_one, le_rfl⟩
  ·exact d10
  ·exact pk.Tx0 1 zero_le_one le_rfl
  ·exact pk.T11
 have nn : (∀ᶠ m in UU, ∀ t ≤ m, 0 ≤ bA B lam u m m t) → ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b 1 y := by
  intro H y hy
  refine ge_of_tendsto (gb.lim (rg1 y hy)) ?_
  filter_upwards [H, h.nn (rg1 y hy)] with m h1 h2
  rw [floor_one]; exact h1 _ h2.2.2.1
 rcases hcase with H | H | H
 ·have hnn := nn (H.mono fun m hm => hm.1)
  refine ⟨fun y h0 h1 => sd.zero_end hnn h0 h1, ?_⟩
  obtain ⟨y, hy, G, hG, hl⟩ := side_seq gb (fun _ z => z = 0) (H.mono fun m hm => hm.2)
  have hz : b 1 y = 0 := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hG.mono fun m hm => hm.symm))
  rcases hy.2.eq_or_lt with h1 | h1
  ·rw [h1] at hz; exact hz
  ·exact absurd hz (sd.zero_end hnn hy.1 h1).ne'
 ·exfalso
  obtain ⟨y, hy, G, hG, hl⟩ := side_seq gb (fun _ z => z ≤ 0) (H.mono fun m hm => hm.2)
  have hz : b 1 y ≤ 0 := le_of_tendsto hl hG
  have hBe : UL B = 11 / 10 := UL_eq (tendsto_const_nhds.congr' (H.mono fun m hm => hm.1.symm))
  have lo := sd.lower hy.1 hy.2
  rw [hBe] at lo
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have e1 : (Real.pi / 4) ^ 2 ≤ (3.15 / 4) ^ 2 := by gcongr
  have e2 : (11 / 10 * L) ^ 2 ≤ (11 / 10 * 1) ^ 2 := by gcongr
  norm_num at e1 e2
  linarith
 ·exfalso
  have hBe : UL B = B2 := UL_eq (tendsto_const_nhds.congr' (H.mono fun m hm => hm.1.symm))
  refine sd.not_long (nn (H.mono fun m hm => hm.2)) ?_
  rw [hBe]
  have : 0 ≤ B2 := by linarith [h.hB2]
  calc (2:ℝ) ≤ _ := hB2l
   _ ≤ _ := by gcongr
end
noncomputable section
open Topology Finset
lemma mono2 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
  (hf : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
  (h : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b :=
 monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
  (fun x hx => (hf x (by rwa [interior_Icc] at hx)).mono interior_subset) (fun x hx => h x (by rwa [interior_Icc] at hx))
  ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
lemma smono2 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Set.Icc a b))
  (hf : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
  (h : ∀ x ∈ Set.Ioo a b, 0 < f' x) : f a < f b :=
 strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hc
  (fun x hx => (hf x (by rwa [interior_Icc] at hx)).mono interior_subset) (fun x hx => h x (by rwa [interior_Icc] at hx))
  ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
lemma lip1 {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
  (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
  (h : ∀ x ∈ Set.Icc a b, |f' x| ≤ M) : |f b - f a| ≤ M * (b - a) := by
 have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := M) hf
  (fun x hx => by rw [Real.norm_eq_abs]; exact h x hx) (x := a) (y := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
 rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)] at this
lemma clopen2 {J : Set ℝ} (hJ : IsPreconnected J) {φ ψ : ℝ → ℝ → ℝ}
  (hφ : ContinuousOn (fun z : ℝ × ℝ => φ z.1 z.2) (J ×ˢ Set.Icc 0 1))
  (hψ : ContinuousOn (fun z : ℝ × ℝ => ψ z.1 z.2) (J ×ˢ Set.Icc 0 1))
  (h1 : ∀ t ∈ J, (∀ y ∈ Set.Icc (0:ℝ) 1, 0 < φ t y) → ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ ψ t y)
  (h2 : ∀ t ∈ J, (∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ ψ t y) → ∀ y ∈ Set.Icc (0:ℝ) 1, 0 < φ t y)
  {t0 : ℝ} (ht0 : t0 ∈ J) (h0 : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ ψ t0 y) :
  ∀ t ∈ J, ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ ψ t y := by
 have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 hJ
 let Φ : J × Set.Icc (0:ℝ) 1 → ℝ := fun z => φ z.1 z.2
 let Ψ : J × Set.Icc (0:ℝ) 1 → ℝ := fun z => ψ z.1 z.2
 have hi : Continuous fun z : J × Set.Icc (0:ℝ) 1 => ((z.1 : ℝ), (z.2 : ℝ)) := by fun_prop
 have cΦ : Continuous Φ := hφ.comp_continuous hi (fun z => ⟨z.1.2, z.2.2⟩)
 have cΨ : Continuous Ψ := hψ.comp_continuous hi (fun z => ⟨z.1.2, z.2.2⟩)
 let S : Set J := {t | ∀ y : Set.Icc (0:ℝ) 1, 0 ≤ Ψ (t, y)}
 have cl : IsClosed S := by
  have : S = ⋂ y : Set.Icc (0:ℝ) 1, {t | 0 ≤ Ψ (t, y)} := by ext t; simp [S]
  rw [this]
  exact isClosed_iInter fun y => isClosed_le continuous_const (cΨ.comp (by fun_prop))
 have op : IsOpen S := by
  have : S = (Prod.fst '' {z : J × Set.Icc (0:ℝ) 1 | Φ z ≤ 0})ᶜ := by
   ext t
   constructor
   ·rintro ht ⟨z, hz, rfl⟩
    exact absurd (h2 z.1 z.1.2 (fun y hy => ht ⟨y, hy⟩) z.2 z.2.2) (not_lt.2 hz)
   ·intro ht y
    refine h1 t t.2 (fun y hy => ?_) y y.2
    by_contra hh
    exact ht ⟨(t, ⟨y, hy⟩), not_lt.1 hh, rfl⟩
  rw [this]
  exact (isClosedMap_fst_of_compactSpace _ (isClosed_le cΦ continuous_const)).isOpen_compl
 have hu : S = Set.univ := IsClopen.eq_univ ⟨cl, op⟩ ⟨⟨t0, ht0⟩, fun y => h0 y y.2⟩
 intro t ht y hy
 have : (⟨t, ht⟩ : J) ∈ S := by rw [hu]; trivial
 exact this ⟨y, hy⟩
structure Cn (A b d w k : ℝ → ℝ) : Prop where
 dA : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt A (w t * b t) (Set.Icc 0 1) t
 db : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt b (-(w t * A t + k t * d t)) (Set.Icc 0 1) t
 dd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt d (k t * b t) (Set.Icc 0 1) t
 A0 : A 0 = 0
 d0 : d 0 = 0
 b0 : 0 < b 0
 hw : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ w t
 hk : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ k t
variable {A b d w k : ℝ → ℝ}
lemma Cn.signs (h : Cn A b d w k) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ b t) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
  0 ≤ A t ∧ 0 ≤ d t := by
 constructor
 ·rw [← h.A0]
  exact mono1 ht.1 (fun z hz => (h.dA z (sub01 le_rfl ht.2 hz)).mono (ss01 le_rfl ht.2))
   (fun z hz => mul_nonneg (h.hw z (sub01 le_rfl ht.2 hz)) (hb z (sub01 le_rfl ht.2 hz)))
 ·rw [← h.d0]
  exact mono1 ht.1 (fun z hz => (h.dd z (sub01 le_rfl ht.2 hz)).mono (ss01 le_rfl ht.2))
   (fun z hz => mul_nonneg (h.hk z (sub01 le_rfl ht.2 hz)) (hb z (sub01 le_rfl ht.2 hz)))
lemma Cn.dmono (h : Cn A b d w k) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ b t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
  d s ≤ d t :=
 mono1 hst (fun z hz => (h.dd z (sub01 hs ht hz)).mono (ss01 hs ht))
   (fun z hz => mul_nonneg (h.hk z (sub01 hs ht hz)) (hb z (sub01 hs ht hz)))
lemma Cn.anti (h : Cn A b d w k) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ b t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
  b t ≤ b s := by
 have := mono1 (f := fun x => - b x) (f' := fun x => (w x * A x + k x * d x)) hst
  (fun z hz => by
   have := ((h.db z (sub01 hs ht hz)).mono (ss01 hs ht)).neg
   rwa [neg_neg] at this)
  (fun z hz => by
   have hz' := sub01 hs ht hz
   have := h.signs hb hz'
   exact add_nonneg (mul_nonneg (h.hw z hz') this.1) (mul_nonneg (h.hk z hz') this.2))
 linarith
lemma Cn.bcont (h : Cn A b d w k) : ContinuousOn b (Set.Icc 0 1) := fun t ht => (h.db t ht).continuousWithinAt
lemma Cn.dpos (h : Cn A b d w k) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ b t) (hk : ∀ t ∈ Set.Ico (0:ℝ) 1, 0 < k t)
  {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) : 0 < d t := by
 have hc : ∀ᶠ z in 𝓝[Set.Icc 0 1] (0:ℝ), 0 < b z :=
  (h.db 0 ⟨le_rfl, zero_le_one⟩).continuousWithinAt.eventually (lt_mem_nhds h.b0)
 rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
 obtain ⟨ε, hε, H⟩ := hc
 have hδ0 : 0 < min (ε / 2) t := lt_min (by linarith) ht0
 have hδt : min (ε / 2) t ≤ t := min_le_right _ _
 have s1 := smono1 (f := d) (f' := fun y => k y * b y) hδ0
  (fun z hz => (h.dd z (sub01 le_rfl (hδt.trans ht) hz)).mono (ss01 le_rfl (hδt.trans ht)))
  (fun z hz => by
   have h1 : z < ε := by linarith [hz.2, min_le_left (ε / 2) t]
   have h2 := H (y := z) (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact h1) ⟨hz.1.le, by linarith [hz.2]⟩
   exact mul_pos (hk z ⟨hz.1.le, by linarith [hz.2]⟩) h2)
 have s2 := h.dmono hb hδ0.le hδt ht
 rw [h.d0] at s1
 linarith
lemma Cn.param {J : Set ℝ} (hJ : IsPreconnected J) {A b d w k : ℝ → ℝ → ℝ} (h : ∀ x ∈ J, Cn (A x) (b x) (d x) (w x) (k x))
  (cb : ContinuousOn (fun z : ℝ × ℝ => b z.1 z.2) (J ×ˢ Set.Icc 0 1))
  (cW : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2 * A z.1 z.2 + k z.1 z.2 * d z.1 z.2) (J ×ˢ Set.Icc 0 1))
  (he : ∀ x ∈ J, 0 ≤ b x 1 ∧ (0 < b x 1 ∨ ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < k x t))
  {x0 : ℝ} (hx0 : x0 ∈ J) (h0 : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b x0 y) :
  ∀ x ∈ J, ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b x y := by
 refine clopen2 (φ := fun x t => max (b x t) (w x t * A x t + k x t * d x t)) hJ (ContinuousOn.sup cb cW) cb ?_ ?_ hx0 h0
 ·intro x hx hp
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, le_rfl, zero_le_one⟩ : (Set.Icc (0:ℝ) 1).Nonempty) (h x hx).bcont
  by_contra hh
  push Not at hh
  obtain ⟨y, hy, hby⟩ := hh
  have hneg : b x m < 0 := lt_of_le_of_lt (hmin hy) hby
  have m0 : m ≠ 0 := fun e => by rw [e] at hneg; linarith [(h x hx).b0]
  have m1 : m ≠ 1 := fun e => by rw [e] at hneg; linarith [(he x hx).1]
  have hn : Set.Icc (0:ℝ) 1 ∈ 𝓝 m := Icc_mem_nhds (lt_of_le_of_ne hm.1 (Ne.symm m0)) (lt_of_le_of_ne hm.2 m1)
  have := (hmin.isLocalMin hn).hasDerivAt_eq_zero (((h x hx).db m hm).hasDerivAt hn)
  have hp := hp m hm
  rcases lt_max_iff.1 hp with h3 | h3 <;> linarith
 ·intro x hx hb y hy
  have hs := (h x hx).signs hb hy
  have nn : 0 ≤ w x y * A x y + k x y * d x y :=
   add_nonneg (mul_nonneg ((h x hx).hw y hy) hs.1) (mul_nonneg ((h x hx).hk y hy) hs.2)
  rcases (hb y hy).lt_or_eq with h3 | h3
  ·exact lt_max_of_lt_left h3
  ·rcases (he x hx).2 with h4 | h4
   ·linarith [(h x hx).anti hb hy.1 hy.2 le_rfl]
   ·have y0 : 0 < y := by
     rcases hy.1.lt_or_eq with h5 | h5
     ·exact h5
     ·rw [← h5] at h3; linarith [(h x hx).b0]
    have := (h x hx).dpos hb (fun t ht => h4 t ⟨ht.1, ht.2.le⟩) y0 hy.2
    apply lt_max_of_lt_right
    have := mul_pos (h4 y hy) this
    have := mul_nonneg ((h x hx).hw y hy) hs.1
    linarith
lemma T1.cont {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) :
  ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2} := by
 rintro ⟨x, y⟩ hr
 have hr : Rgn x y := hr
 have hp := half_pos hr.pos
 obtain ⟨C, hC, H⟩ := h _ hp
 rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
 have key : Filter.Tendsto (fun z : ℝ × ℝ => C * (|z.1 - x| + |z.2 - y|)^2 + |z.1 - x| * |fx x y| + |z.2 - y| * |fy x y|)
   (𝓝[{z | Rgn z.1 z.2}] (x, y)) (𝓝 0) := by
  have : Continuous (fun z : ℝ × ℝ => C * (|z.1 - x| + |z.2 - y|)^2 + |z.1 - x| * |fx x y| + |z.2 - y| * |fy x y|) := by fun_prop
  have := (this.tendsto (x, y)).mono_left (nhdsWithin_le_nhds (s := {z | Rgn z.1 z.2}))
  simpa using this
 refine squeeze_zero' (Filter.Eventually.of_forall fun z => dist_nonneg) ?_ key
 have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝[{z | Rgn z.1 z.2}] (x, y), dist z (x, y) < max x (1 - y) / 2 :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2 ⟨_, hp, fun _ h => h⟩)
 filter_upwards [e1, self_mem_nhdsWithin] with z hz hz2
 have hz2 : Rgn z.1 z.2 := hz2
 rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
 have := H x y z.1 z.2 (hr.reg.mono (by linarith [hr.pos])) (near_reg hr hz2.1 hz2.2.1 hz2.2.2.1 hz2.2.2.2.1 hz.1 hz.2)
 rw [Real.dist_eq]
 have e2 : f z.1 z.2 - f x y = (f z.1 z.2 - f x y - (z.1 - x) * fx x y - (z.2 - y) * fy x y) + (z.1 - x) * fx x y + (z.2 - y) * fy x y := by ring
 rw [e2]
 refine (abs_add_three _ _ _).trans ?_
 rw [abs_mul, abs_mul]
 linarith
lemma Lpz.cont {f : ℝ → ℝ → ℝ} (h : Lpz f) : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2} := by
 rintro ⟨x, y⟩ hr
 have hr : Rgn x y := hr
 have hp := half_pos hr.pos
 obtain ⟨C, hC, H⟩ := h _ hp
 rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
 have key : Filter.Tendsto (fun z : ℝ × ℝ => C * (|z.1 - x| + |z.2 - y|))
   (𝓝[{z | Rgn z.1 z.2}] (x, y)) (𝓝 0) := by
  have : Continuous (fun z : ℝ × ℝ => C * (|z.1 - x| + |z.2 - y|)) := by fun_prop
  have := (this.tendsto (x, y)).mono_left (nhdsWithin_le_nhds (s := {z | Rgn z.1 z.2}))
  simpa using this
 refine squeeze_zero' (Filter.Eventually.of_forall fun z => dist_nonneg) ?_ key
 have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝[{z | Rgn z.1 z.2}] (x, y), dist z (x, y) < max x (1 - y) / 2 :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2 ⟨_, hp, fun _ h => h⟩)
 filter_upwards [e1, self_mem_nhdsWithin] with z hz hz2
 have hz2 : Rgn z.1 z.2 := hz2
 rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
 rw [Real.dist_eq]
 exact (H x y z.1 z.2 (hr.reg.mono (by linarith [hr.pos])) (near_reg hr hz2.1 hz2.2.1 hz2.2.2.1 hz2.2.2.2.1 hz.1 hz.2)).2
lemma corner_ext {φ φx φy : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
  (hx : ∀ x y, Rgn x y → HasDerivWithinAt (fun x => φ x y) (φx x y) (Set.Icc 0 1) x)
  (hy : ∀ x y, Rgn x y → HasDerivWithinAt (fun y => φ x y) (φy x y) (Set.Icc 0 1) y)
  (bx : ∀ x y, Rgn x y → |φx x y| ≤ C * (max x (1 - y)) ^ (-(9/10) : ℝ))
  (by' : ∀ x y, Rgn x y → |φy x y| ≤ C * (max x (1 - y)) ^ (-(9/10) : ℝ)) :
  ∃ L C' : ℝ, 0 < C' ∧ ∀ x y, Rgn x y → |φ x y - L| ≤ C' * (max x (1 - y)) ^ (1/10 : ℝ) := by
 have pw : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 10 * C * x ^ (1/10:ℝ)) (C * x ^ (-(9/10):ℝ)) x := by
  intro x hx
  have := (Real.hasDerivAt_rpow_const (p := (1/10:ℝ)) (Or.inl hx.ne')).const_mul (10 * C)
  have e : 10 * C * (1/10 * x ^ ((1/10:ℝ) - 1)) = C * x ^ (-(9/10):ℝ) := by
   rw [show (1/10:ℝ) - 1 = -(9/10) by norm_num]; ring
  rw [← e]; exact this
 have rg1 : ∀ x : ℝ, 0 < x → x ≤ 1 → Rgn x 1 := fun x h0 h1 => ⟨h0.le, h1, zero_le_one, le_rfl, Or.inl h0⟩
 have up1 : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ 1 → φ r 1 + 10 * C * r ^ (1/10:ℝ) ≤ φ s 1 + 10 * C * s ^ (1/10:ℝ) := by
  intro r s hr hrs hs
  refine mono1 (f := fun x => φ x 1 + 10 * C * x ^ (1/10:ℝ)) (f' := fun x => φx x 1 + C * x ^ (-(9/10):ℝ)) hrs (fun z hz => ?_) (fun z hz => ?_)
  ·have z0 := hr.trans_le hz.1
   exact ((hx z 1 (rg1 z z0 (hz.2.trans hs))).mono (ss01 hr.le hs)).add (pw z z0).hasDerivWithinAt
  ·have z0 := hr.trans_le hz.1
   have := bx z 1 (rg1 z z0 (hz.2.trans hs))
   rw [sub_self, max_eq_left z0.le] at this
   linarith [neg_abs_le (φx z 1)]
 have dn1 : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ 1 → φ s 1 - 10 * C * s ^ (1/10:ℝ) ≤ φ r 1 - 10 * C * r ^ (1/10:ℝ) := by
  intro r s hr hrs hs
  have := mono1 (f := fun x => 10 * C * x ^ (1/10:ℝ) - φ x 1) (f' := fun x => C * x ^ (-(9/10):ℝ) - φx x 1) hrs (fun z hz => ?_) (fun z hz => ?_)
  ·linarith
  ·have z0 := hr.trans_le hz.1
   exact (pw z z0).hasDerivWithinAt.sub ((hx z 1 (rg1 z z0 (hz.2.trans hs))).mono (ss01 hr.le hs))
  ·have z0 := hr.trans_le hz.1
   have := bx z 1 (rg1 z z0 (hz.2.trans hs))
   rw [sub_self, max_eq_left z0.le] at this
   linarith [le_abs_self (φx z 1)]
 let S : Set ℝ := (fun x => φ x 1 + 10 * C * x ^ (1/10:ℝ)) '' Set.Ioc 0 1
 have hSn : S.Nonempty := ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
 have low : ∀ x, 0 < x → x ≤ 1 → ∀ v ∈ S, φ x 1 - 10 * C * x ^ (1/10:ℝ) ≤ v := by
  rintro x x0 x1 v ⟨r, hr, rfl⟩
  have p1 : 0 ≤ 10 * C * x ^ (1/10:ℝ) := by positivity
  have p2 : 0 ≤ 10 * C * r ^ (1/10:ℝ) := by have := hr.1; positivity
  simp only
  rcases le_total r x with h | h
  ·have := dn1 r x hr.1 h x1; linarith
  ·have := up1 x r x0 h hr.2; linarith
 have hSb : BddBelow S := ⟨_, fun v hv => low 1 zero_lt_one le_rfl v hv⟩
 have st1 : ∀ x, 0 < x → x ≤ 1 → |φ x 1 - sInf S| ≤ 10 * C * x ^ (1/10:ℝ) := by
  intro x x0 x1
  have h1 := le_csInf hSn (low x x0 x1)
  have h2 : sInf S ≤ φ x 1 + 10 * C * x ^ (1/10:ℝ) := csInf_le hSb ⟨x, ⟨x0, x1⟩, rfl⟩
  rw [abs_le]; constructor <;> linarith
 have pp : ∀ r : ℝ, 0 < r → r ^ (-(9/10):ℝ) * r = r ^ (1/10:ℝ) := by
  intro r hr
  rw [← Real.rpow_add_one hr.ne']; norm_num
 have st2 : ∀ x y, Rgn x y → 1 - y ≤ x → |φ x y - sInf S| ≤ 11 * C * x ^ (1/10:ℝ) := by
  intro x y hr hxy
  have x0 : 0 < x := by
   rcases hr.2.2.2.2 with h | h
   ·exact h
   ·linarith
  have := lip1 (f := fun y => φ x y) (f' := fun y => φy x y) (M := C * x ^ (-(9/10):ℝ)) hr.2.2.2.1
   (fun z hz => (hy x z ⟨hr.1, hr.2.1, hr.2.2.1.trans hz.1, hz.2, Or.inl x0⟩).mono (ss01 hr.2.2.1 le_rfl))
   (fun z hz => by
    have := by' x z ⟨hr.1, hr.2.1, hr.2.2.1.trans hz.1, hz.2, Or.inl x0⟩
    rwa [max_eq_left (by linarith [hz.1] : 1 - z ≤ x)] at this)
  have h3 : C * x ^ (-(9/10):ℝ) * (1 - y) ≤ C * x ^ (1/10:ℝ) := by
   rw [← pp x x0, ← mul_assoc]
   have : 0 < x ^ (-(9/10):ℝ) := Real.rpow_pos_of_pos x0 _
   gcongr
  have h4 := st1 x x0 hr.2.1
  have h5 : φ x y - sInf S = -(φ x 1 - φ x y) + (φ x 1 - sInf S) := by ring
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith
 refine ⟨sInf S, 12 * C, by positivity, fun x y hr => ?_⟩
 rcases le_total (1 - y) x with h | h
 ·rw [max_eq_left h]
  have := st2 x y hr h
  have : 0 ≤ C * x ^ (1/10:ℝ) := by have := hr.1; positivity
  linarith
 ·rw [max_eq_right h]
  have r0 : 0 < 1 - y := by have := hr.pos; rwa [max_eq_right h] at this
  have rr : ∀ z, 0 ≤ z → z ≤ 1 - y → Rgn z y := fun z z0 z1 => ⟨z0, by linarith [hr.2.2.1], hr.2.2.1, hr.2.2.2.1, Or.inr (by linarith)⟩
  have := lip1 (f := fun x => φ x y) (f' := fun x => φx x y) (M := C * (1 - y) ^ (-(9/10):ℝ)) h
   (fun z hz => (hx z y (rr z (hr.1.trans hz.1) hz.2)).mono (ss01 hr.1 (by have := hr.2.2.1; linarith)))
   (fun z hz => by
    have := bx z y (rr z (hr.1.trans hz.1) hz.2)
    rwa [max_eq_right hz.2] at this)
  have h3 : C * (1 - y) ^ (-(9/10):ℝ) * (1 - y - x) ≤ C * (1 - y) ^ (1/10:ℝ) := by
   rw [← pp (1 - y) r0, ← mul_assoc]
   have : 0 < (1 - y) ^ (-(9/10):ℝ) := Real.rpow_pos_of_pos r0 _
   have := hr.1
   refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := st2 (1 - y) y (rr _ r0.le le_rfl) le_rfl
  have h5 : φ x y - sInf S = -(φ (1 - y) y - φ x y) + (φ (1 - y) y - sInf S) := by ring
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith
end
noncomputable section
open Topology Finset
variable {B : ℝ} {c1 c2 c s p q Th I Ix a b d g a' b' d' g' : ℝ → ℝ → ℝ}
lemma rgn_x0 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Rgn x 0 := ⟨h0, h1, le_rfl, zero_le_one, Or.inr zero_lt_one⟩
lemma rgn_0y {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : Rgn 0 y := ⟨le_rfl, zero_le_one, h0, h1.le, Or.inr h1⟩
lemma rgn_pos {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (h0 : 0 ≤ y) (h1 : y ≤ 1) : Rgn x y := ⟨hx.le, hx1, h0, h1, Or.inl hx⟩
lemma rgn_lt {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (h0 : 0 ≤ y) (h1 : y < 1) : Rgn x y := ⟨hx, hx1, h0, h1.le, Or.inr h1⟩
lemma Rgn.down {x y y' : ℝ} (h : Rgn x y) (h0 : 0 ≤ y') (h1 : y' ≤ y) : Rgn x y' :=
 ⟨h.1, h.2.1, h0, h1.trans h.2.2.2.1, h.2.2.2.2.imp id (fun h => lt_of_le_of_lt h1 h)⟩
lemma Rgn.right {x x' y : ℝ} (h : Rgn x y) (h0 : x ≤ x') (h1 : x' ≤ 1) : Rgn x' y :=
 ⟨h.1.trans h0, h1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp (fun h => lt_of_lt_of_le h h0) id⟩
lemma path_const {φ : ℝ → ℝ → ℝ} (hx : ∀ x, 0 ≤ x → x ≤ 1 → HasDerivWithinAt (fun x => φ x 0) 0 (Set.Icc 0 1) x)
  (hy : ∀ x y, Rgn x y → HasDerivWithinAt (fun y => φ x y) 0 (Set.Icc 0 1) y) {x y : ℝ} (hr : Rgn x y) : φ x y = φ 0 0 := by
 have h1 := const1 (f := fun x => φ x 0) hr.1 (fun z hz => (hx z hz.1 (hz.2.trans hr.2.1)).mono (ss01 le_rfl hr.2.1))
 have h2 := const1 (f := fun y => φ x y) hr.2.2.1 (fun z hz => (hy x z (hr.down hz.1 hz.2)).mono (ss01 le_rfl hr.2.2.2.1))
 exact h2.trans h1
lemma T1.lin {f fx fy g gx gy : ℝ → ℝ → ℝ} (h : T1 f fx fy) (h' : T1 g gx gy) (u v : ℝ) :
  T1 (fun x y => u * f x y + v * g x y) (fun x y => u * fx x y + v * gx x y) (fun x y => u * fy x y + v * gy x y) := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h r hr
 obtain ⟨C', hC', H'⟩ := h' r hr
 refine ⟨|u| * C + |v| * C' + 1, by positivity, fun x y x' y' h1 h2 => ?_⟩
 have e1 := H x y x' y' h1 h2
 have e2 := H' x y x' y' h1 h2
 set D := (|x' - x| + |y' - y|)^2 with hD
 have hD0 : 0 ≤ D := sq_nonneg _
 have : u * f x' y' + v * g x' y' - (u * f x y + v * g x y) - (x' - x) * (u * fx x y + v * gx x y) - (y' - y) * (u * fy x y + v * gy x y)
   = u * (f x' y' - f x y - (x' - x) * fx x y - (y' - y) * fy x y) + v * (g x' y' - g x y - (x' - x) * gx x y - (y' - y) * gy x y) := by ring
 rw [this]
 refine (abs_add_le _ _).trans ?_
 rw [abs_mul, abs_mul]
 have i1 := mul_le_mul_of_nonneg_left e1 (abs_nonneg u)
 have i2 := mul_le_mul_of_nonneg_left e2 (abs_nonneg v)
 nlinarith
lemma Sol.lin (h : Sol B c1 c2 p q a b d g) (h' : Sol B c1 c2 p q a' b' d' g') (u v : ℝ) :
  Sol B c1 c2 p q (fun x y => u * a x y + v * a' x y) (fun x y => u * b x y + v * b' x y)
   (fun x y => u * d x y + v * d' x y) (fun x y => u * g x y + v * g' x y) where
 ta := (h.ta.lin h'.ta u v).congr (fun _ _ _ => rfl) (fun _ _ _ => by ring) (fun _ _ _ => by ring)
 tb := (h.tb.lin h'.tb u v).congr (fun _ _ _ => rfl) (fun _ _ _ => by ring) (fun _ _ _ => by ring)
 td := (h.td.lin h'.td u v).congr (fun _ _ _ => rfl) (fun _ _ _ => by ring) (fun _ _ _ => by ring)
 tg := (h.tg.lin h'.tg u v).congr (fun _ _ _ => rfl) (fun _ _ _ => by ring) (fun _ _ _ => by ring)
lemma Sol.inner (h : Sol B c1 c2 p q a b d g) (h' : Sol B c1 c2 p q a' b' d' g') {x y : ℝ} (hr : Rgn x y) :
  a x y * a' x y + b x y * b' x y + d x y * d' x y = a 0 0 * a' 0 0 + b 0 0 * b' 0 0 + d 0 0 * d' 0 0 := by
 refine path_const (φ := fun x y => a x y * a' x y + b x y * b' x y + d x y * d' x y) (fun x h0 h1 => ?_) (fun x y hr => ?_) hr
 ·have hr := rgn_x0 h0 h1
  exact ((((h.ta.dx hr).mul (h'.ta.dx hr)).add ((h.tb.dx hr).mul (h'.tb.dx hr))).add ((h.td.dx hr).mul (h'.td.dx hr))).congr_deriv (by ring)
 ·exact ((((h.ta.dy hr).mul (h'.ta.dy hr)).add ((h.tb.dy hr).mul (h'.tb.dy hr))).add ((h.td.dy hr).mul (h'.td.dy hr))).congr_deriv (by ring)
lemma Sol.uniq (h : Sol B c1 c2 p q a b d g) (h' : Sol B c1 c2 p q a' b' d' g') (e1 : a 0 0 = a' 0 0) (e2 : b 0 0 = b' 0 0)
  (e3 : d 0 0 = d' 0 0) (e4 : g 0 0 = g' 0 0) {x y : ℝ} (hr : Rgn x y) :
  a x y = a' x y ∧ b x y = b' x y ∧ d x y = d' x y ∧ g x y = g' x y := by
 have H := h.lin h' 1 (-1)
 have key : ∀ {x y : ℝ}, Rgn x y → a x y = a' x y ∧ b x y = b' x y ∧ d x y = d' x y := by
  intro x y hr
  have := H.inner H hr
  simp only [e1, e2, e3] at this
  have e : (a x y - a' x y)^2 + (b x y - b' x y)^2 + (d x y - d' x y)^2 = 0 := by linear_combination this
  have := sq_nonneg (a x y - a' x y)
  have := sq_nonneg (b x y - b' x y)
  have := sq_nonneg (d x y - d' x y)
  refine ⟨?_, ?_, ?_⟩
  ·exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (a x y - a' x y)^2 = 0))
  ·exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (b x y - b' x y)^2 = 0))
  ·exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (d x y - d' x y)^2 = 0))
 refine ⟨(key hr).1, (key hr).2.1, (key hr).2.2, ?_⟩
 have := path_const (φ := fun x y => 1 * g x y + (-1) * g' x y) (fun x h0 h1 => ?_) (fun x y hr => ?_) hr
 ·simp only [e4] at this; linarith
 ·have hr := rgn_x0 h0 h1
  exact (H.tg.dx hr).congr_deriv (by rw [(key hr).1]; ring)
 ·exact (H.tg.dy hr).congr_deriv (by rw [(key hr).2.1]; ring)
lemma Sol.side_y0 (h : Sol B c1 c2 p q a b d g) (hq : ∀ x, 0 ≤ x → x ≤ 1 → q x 0 = 0) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
  b x 0 = b 0 0 :=
 const1 (f := fun x => b x 0) h0 (fun z hz => ((h.tb.dx (rgn_x0 hz.1 (hz.2.trans h1))).mono (ss01 le_rfl h1)).congr_deriv
  (by rw [hq z hz.1 (hz.2.trans h1), zero_mul]))
lemma Sol.side_x0 (h : Sol B c1 c2 p q a b d g) (hp : ∀ y, 0 ≤ y → y < 1 → p 0 y = 0) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
  a 0 y = a 0 0 :=
 const1 (f := fun y => a 0 y) h0 (fun z hz => ((h.ta.dy (rgn_0y hz.1 (lt_of_le_of_lt hz.2 h1))).mono (ss01 le_rfl h1.le)).congr_deriv
  (by rw [hp z hz.1 (lt_of_le_of_lt hz.2 h1), zero_mul, mul_zero]))
lemma Sol.side_y1 (h : Sol B c1 c2 p q a b d g) (hq : ∀ x, 0 < x → x ≤ 1 → q x 1 = 0) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
  b x 1 = b 1 1 :=
 (const1 (f := fun x => b x 1) h1 (fun z hz => ((h.tb.dx (rgn_pos (h0.trans_le hz.1) hz.2 zero_le_one le_rfl)).mono (ss01 h0.le le_rfl)).congr_deriv
  (by rw [hq z (h0.trans_le hz.1) hz.2, zero_mul]))).symm
lemma Pk.Ib (P : Pk B c s p q Th I Ix) : ∃ C : ℝ, 0 < C ∧ ∀ x y, Rgn x y → |I x y| ≤ C * (max x (1 - y)) ^ (-(9/10) : ℝ) := by
 obtain ⟨C, hC, H⟩ := P.bd
 have hB : 0 < B := lt_of_lt_of_le one_pos P.hB
 refine ⟨10 * B * C^2, by positivity, fun x y hr => ?_⟩
 set K := (max x (1 - y)) ^ (-(9/10) : ℝ) with hK
 have hK0 : 0 < K := Real.rpow_pos_of_pos hr.pos _
 have dI : ∀ z ∈ Set.Icc 0 y, HasDerivWithinAt (fun y => I x y) (B * (c x z * s x z)) (Set.Icc 0 y) z :=
  fun z hz => (P.tI.dy (hr.down hz.1 hz.2)).mono (ss01 le_rfl hr.2.2.2.1)
 have cs : ∀ z ∈ Set.Icc 0 y, 0 ≤ c x z * s x z ∧ c x z * s x z ≤ c x z ^ 2 := by
  intro z hz
  have hz' := hr.down hz.1 hz.2
  have h1 := P.c_pos _ _ hz'
  have h2 := P.s_nn _ _ hz'
  have h3 := P.s_le _ _ hz'
  exact ⟨mul_nonneg h1.le h2, by nlinarith⟩
 have I0 : 0 ≤ I x y := by
  rw [← P.Ix0 x hr.1 hr.2.1]
  exact mono1 hr.2.2.1 dI (fun z hz => mul_nonneg hB.le (cs z hz).1)
 have pw : ∀ z : ℝ, z < 1 → HasDerivAt (fun z : ℝ => -(10 * B * C^2 * K) * (1 - z) ^ (1/10:ℝ)) (B * C^2 * K * (1 - z) ^ (-(9/10):ℝ)) z := by
  intro z hz
  have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  have := (h1.rpow_const (p := (1/10:ℝ)) (Or.inl (by linarith : (1:ℝ) - z ≠ 0))).const_mul (-(10 * B * C^2 * K))
  have e : -(10 * B * C^2 * K) * (-1 * (1/10) * (1 - z) ^ ((1/10:ℝ) - 1)) = B * C^2 * K * (1 - z) ^ (-(9/10):ℝ) := by
   rw [show (1/10:ℝ) - 1 = -(9/10) by norm_num]; ring
  rw [← e]; exact this
 have := mono2 (f := fun z => -(10 * B * C^2 * K) * (1 - z) ^ (1/10:ℝ) - I x z)
  (f' := fun z => B * C^2 * K * (1 - z) ^ (-(9/10):ℝ) - B * (c x z * s x z)) hr.2.2.1 ?_ ?_ ?_
 ·rw [P.Ix0 x hr.1 hr.2.1, sub_zero (1:ℝ), Real.one_rpow] at this
  have : 0 ≤ (10 * B * C^2 * K) * (1 - y) ^ (1/10:ℝ) := by
   have : 0 ≤ (1 - y) ^ (1/10:ℝ) := Real.rpow_nonneg (by linarith [hr.2.2.2.1]) _
   positivity
  rw [abs_of_nonneg I0]
  linarith
 ·refine ContinuousOn.sub (Continuous.continuousOn ?_) (fun z hz => (dI z hz).continuousWithinAt)
  exact continuous_const.mul ((continuous_const.sub continuous_id).rpow_const (fun x => Or.inr (by norm_num)))
 ·intro z hz
  have hz1 : z < 1 := lt_of_lt_of_le hz.2 hr.2.2.2.1
  exact (pw z hz1).hasDerivWithinAt.sub (dI z ⟨hz.1.le, hz.2.le⟩)
 ·intro z hz
  have hz1 : 0 < 1 - z := by linarith [lt_of_lt_of_le hz.2 hr.2.2.2.1]
  have hz' := hr.down hz.1.le hz.2.le
  have h1 := H x z hz'
  have h2 := (cs z ⟨hz.1.le, hz.2.le⟩).2
  have h3 : (max x (1 - z)) ^ (-(9/10):ℝ) ≤ K :=
   Real.rpow_le_rpow_of_nonpos hr.pos (max_le_max le_rfl (by linarith [hz.2])) (by norm_num)
  have h4 : (max x (1 - z)) ^ (-(9/10):ℝ) ≤ (1 - z) ^ (-(9/10):ℝ) :=
   Real.rpow_le_rpow_of_nonpos hz1 (le_max_right _ _) (by norm_num)
  have h5 : 0 < (max x (1 - z)) ^ (-(9/10):ℝ) := Real.rpow_pos_of_pos hz'.pos _
  have h6 : c x z ^ 2 ≤ C^2 * (K * (1 - z) ^ (-(9/10):ℝ)) := by
   have := P.c_pos _ _ hz'
   calc c x z ^ 2 ≤ (C * (max x (1 - z)) ^ (-(9/10):ℝ)) ^ 2 := by gcongr
    _ = C^2 * ((max x (1 - z)) ^ (-(9/10):ℝ) * (max x (1 - z)) ^ (-(9/10):ℝ)) := by ring
    _ ≤ _ := by gcongr
  have := mul_le_mul_of_nonneg_left (h2.trans h6) hB.le
  linarith
lemma pow_tendsto (C : ℝ) : Filter.Tendsto (fun x : ℝ => C * x ^ (1/10:ℝ)) (𝓝 0) (𝓝 0) := by
 have : Continuous (fun x : ℝ => C * x ^ (1/10:ℝ)) := continuous_const.mul (continuous_id.rpow_const (fun x => Or.inr (by norm_num)))
 have := this.tendsto 0
 rwa [Real.zero_rpow (by norm_num), mul_zero] at this
lemma lim_x {φ : ℝ → ℝ} {L C : ℝ} (h : ∀ x, 0 < x → x ≤ 1 → |φ x - L| ≤ C * x ^ (1/10:ℝ)) :
  Filter.Tendsto φ (𝓝[>] 0) (𝓝 L) := by
 rw [tendsto_iff_dist_tendsto_zero]
 refine squeeze_zero' (Filter.Eventually.of_forall fun z => dist_nonneg) ?_ ((pow_tendsto C).mono_left nhdsWithin_le_nhds)
 filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
 exact h x hx.1 hx.2
lemma lim_y {φ : ℝ → ℝ} {L C : ℝ} (h : ∀ y, 0 ≤ y → y < 1 → |φ y - L| ≤ C * (1 - y) ^ (1/10:ℝ)) :
  Filter.Tendsto φ (𝓝[<] 1) (𝓝 L) := by
 rw [tendsto_iff_dist_tendsto_zero]
 have h1 : Filter.Tendsto (fun y : ℝ => 1 - y) (𝓝 1) (𝓝 0) := by
  have : Continuous (fun y : ℝ => 1 - y) := by fun_prop
  have := this.tendsto 1
  rwa [sub_self] at this
 refine squeeze_zero' (Filter.Eventually.of_forall fun z => dist_nonneg) ?_ (((pow_tendsto C).comp h1).mono_left nhdsWithin_le_nhds)
 filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x hx
 exact h x hx.1 hx.2
lemma Sol.bdd (h : Sol B c1 c2 p q a b d g) : ∃ M : ℝ, 0 < M ∧ ∀ x y, Rgn x y → |a x y| ≤ M ∧ |b x y| ≤ M ∧ |d x y| ≤ M := by
 refine ⟨1 + (a 0 0 ^2 + b 0 0 ^ 2 + d 0 0 ^ 2), by positivity, fun x y hr => ?_⟩
 have := h.inner h hr
 have h1 := sq_nonneg (a x y)
 have h2 := sq_nonneg (b x y)
 have h3 := sq_nonneg (d x y)
 have key : ∀ t : ℝ, |t| ≤ 1 + t^2 := fun t => by
  rw [← sq_abs]; nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
 exact ⟨(key _).trans (by nlinarith), (key _).trans (by nlinarith), (key _).trans (by nlinarith)⟩
theorem Pk.corner (P : Pk B c s p q Th I Ix) (h : Sol B c1 c2 p q a b d g)
  (h1 : ∀ x y, Rgn x y → 0 ≤ c1 x y ∧ c1 x y ≤ c x y) (h2 : ∀ x y, Rgn x y → 0 ≤ c2 x y ∧ c2 x y ≤ c x y) :
  ∃ Lb Ld Lg : ℝ, (∀ x, 0 < x → x ≤ 1 → b x 1 = 1/2 * a 0 0 + √3/2 * Lb) ∧
   Filter.Tendsto (fun x => a x 1) (𝓝[>] 0) (𝓝 (√3/2 * a 0 0 - 1/2 * Lb)) ∧
   Filter.Tendsto (fun y => b 0 y) (𝓝[<] 1) (𝓝 Lb) ∧
   ∃ C : ℝ, 0 < C ∧ ∀ x y, Rgn x y → |d x y - Ld| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |g x y - Lg| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) := by
 have hB : 0 < B := lt_of_lt_of_le one_pos P.hB
 obtain ⟨M, hM, HM⟩ := h.bdd
 obtain ⟨C, hC, H⟩ := P.bd
 obtain ⟨C', hC', H'⟩ := P.Ib
 have mb : ∀ u v w z K : ℝ, |u| ≤ w → |v| ≤ z → |z| ≤ z → |u * v| ≤ w * z := by
  intro u v w z K h1 h2 h3
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
 have cb : ∀ (e u : ℝ → ℝ → ℝ), (∀ x y, Rgn x y → 0 ≤ e x y ∧ e x y ≤ c x y) → (∀ x y, Rgn x y → |u x y| ≤ M) →
   ∀ x y, Rgn x y → |e x y * u x y| ≤ C * M * (max x (1 - y)) ^ (-(9/10) : ℝ) := by
  intro e u he hu x y hr
  rw [abs_mul, abs_of_nonneg (he x y hr).1]
  have := mul_le_mul ((he x y hr).2.trans (H x y hr)) (hu x y hr) (abs_nonneg _) (by have := Real.rpow_pos_of_pos hr.pos (-(9/10):ℝ); positivity)
  linarith
 have ba : ∀ x y, Rgn x y → |a x y| ≤ M := fun x y hr => (HM x y hr).1
 have bb : ∀ x y, Rgn x y → |b x y| ≤ M := fun x y hr => (HM x y hr).2.1
 have bd : ∀ x y, Rgn x y → |d x y| ≤ M := fun x y hr => (HM x y hr).2.2
 have hKp : ∀ x y, Rgn x y → 0 < (max x (1 - y)) ^ (-(9/10) : ℝ) := fun x y hr => Real.rpow_pos_of_pos hr.pos _
 let D := C * M + B * (C * M) + 2 * C' * M
 have hD : 0 < D := by positivity
 have scale : ∀ x y, Rgn x y → ∀ u, |u| ≤ C * M * (max x (1 - y)) ^ (-(9/10) : ℝ) → |u| ≤ D * (max x (1 - y)) ^ (-(9/10) : ℝ) ∧
   |B * u| ≤ D * (max x (1 - y)) ^ (-(9/10) : ℝ) := by
  intro x y hr u hu
  have k := hKp x y hr
  have e1 : 0 ≤ C * M * (max x (1 - y)) ^ (-(9/10) : ℝ) := by positivity
  have e2 : 0 ≤ B * (C * M * (max x (1 - y)) ^ (-(9/10) : ℝ)) := by positivity
  have e3 : 0 ≤ C' * M * (max x (1 - y)) ^ (-(9/10) : ℝ) := by positivity
  have e4 : D * (max x (1 - y)) ^ (-(9/10) : ℝ) = C * M * (max x (1 - y)) ^ (-(9/10) : ℝ) + B * (C * M * (max x (1 - y)) ^ (-(9/10) : ℝ))
   + 2 * (C' * M * (max x (1 - y)) ^ (-(9/10) : ℝ)) := by simp only [D]; ring
  rw [abs_mul, abs_of_pos hB]
  have := mul_le_mul_of_nonneg_left hu hB.le
  exact ⟨by linarith, by linarith⟩
 obtain ⟨Ld, Cd, hCd, Hd⟩ := corner_ext hD (fun x y hr => h.td.dx hr) (fun x y hr => h.td.dy hr)
  (fun x y hr => (scale x y hr _ (cb c1 a h1 ba x y hr)).1) (fun x y hr => (scale x y hr _ (cb c2 b h2 bb x y hr)).2)
 obtain ⟨Lg, Cg, hCg, Hg⟩ := corner_ext hD (fun x y hr => h.tg.dx hr) (fun x y hr => h.tg.dy hr)
  (fun x y hr => (scale x y hr _ (cb c2 a h2 ba x y hr)).1) (fun x y hr => (scale x y hr _ (cb c1 b h1 bb x y hr)).2)
 have tr : ∀ t z : ℝ, |t * Real.cos z| ≤ |t| ∧ |t * Real.sin z| ≤ |t| := by
  intro t z
  rw [abs_mul, abs_mul]
  exact ⟨mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _), mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)⟩
 have bI : ∀ x y, Rgn x y → ∀ u v w t : ℝ, |u| ≤ C * M * (max x (1 - y)) ^ (-(9/10) : ℝ) → |v| ≤ M → |w| ≤ M →
   |u * Real.cos t + I x y * (v * Real.cos t + w * Real.sin t)| ≤ D * (max x (1 - y)) ^ (-(9/10) : ℝ) ∧
   |u * Real.sin t + I x y * (v * Real.cos t + w * Real.sin t)| ≤ D * (max x (1 - y)) ^ (-(9/10) : ℝ) := by
  intro x y hr u v w t hu hv hw
  have k := hKp x y hr
  have e2 : 0 ≤ B * (C * M * (max x (1 - y)) ^ (-(9/10) : ℝ)) := by positivity
  have e4 : D * (max x (1 - y)) ^ (-(9/10) : ℝ) = C * M * (max x (1 - y)) ^ (-(9/10) : ℝ) + B * (C * M * (max x (1 - y)) ^ (-(9/10) : ℝ))
   + (C' * (max x (1 - y)) ^ (-(9/10) : ℝ)) * (2 * M) := by simp only [D]; ring
  have e5 : |v * Real.cos t + w * Real.sin t| ≤ 2 * M :=
   (abs_add_le _ _).trans (by linarith [(tr v t).1, (tr w t).2])
  have e6 : |I x y * (v * Real.cos t + w * Real.sin t)| ≤ (C' * (max x (1 - y)) ^ (-(9/10) : ℝ)) * (2 * M) := by
   rw [abs_mul]
   exact mul_le_mul (H' x y hr) e5 (abs_nonneg _) (by positivity)
  constructor
  ·exact (abs_add_le _ _).trans (by linarith [(tr u t).1])
  ·exact (abs_add_le _ _).trans (by linarith [(tr u t).2])
 obtain ⟨La, Ca, hCa, Ha⟩ := corner_ext (φ := fun x y => a x y * Real.cos (Th x y) + b x y * Real.sin (Th x y))
  (φx := fun x y => (-(c1 x y * d x y)) * Real.cos (Th x y) + I x y * (b x y * Real.cos (Th x y) + (-a x y) * Real.sin (Th x y)))
  (φy := fun x y => B * (-(c2 x y * d x y) * Real.sin (Th x y))) hD
  (fun x y hr => (((h.ta.dx hr).mul (P.tT.dx hr).cos).add ((h.tb.dx hr).mul (P.tT.dx hr).sin)).congr_deriv (by ring))
  (fun x y hr => (((h.ta.dy hr).mul (P.tT.dy hr).cos).add ((h.tb.dy hr).mul (P.tT.dy hr).sin)).congr_deriv (by ring))
  (fun x y hr => (bI x y hr _ _ _ _ (by rw [abs_neg]; exact cb c1 d h1 bd x y hr) (bb x y hr) (by rw [abs_neg]; exact ba x y hr)).1)
  (fun x y hr => (scale x y hr _ ((tr _ _).2.trans (by rw [abs_neg]; exact cb c2 d h2 bd x y hr))).2)
 obtain ⟨Lb, Cb, hCb, Hb⟩ := corner_ext (φ := fun x y => b x y * Real.cos (Th x y) - a x y * Real.sin (Th x y))
  (φx := fun x y => ((c1 x y * d x y)) * Real.sin (Th x y) + I x y * ((-a x y) * Real.cos (Th x y) + (-b x y) * Real.sin (Th x y)))
  (φy := fun x y => B * (-(c2 x y * d x y) * Real.cos (Th x y))) hD
  (fun x y hr => (((h.tb.dx hr).mul (P.tT.dx hr).cos).sub ((h.ta.dx hr).mul (P.tT.dx hr).sin)).congr_deriv (by ring))
  (fun x y hr => (((h.tb.dy hr).mul (P.tT.dy hr).cos).sub ((h.ta.dy hr).mul (P.tT.dy hr).sin)).congr_deriv (by ring))
  (fun x y hr => (bI x y hr _ _ _ _ (cb c1 d h1 bd x y hr) (by rw [abs_neg]; exact ba x y hr) (by rw [abs_neg]; exact bb x y hr)).2)
  (fun x y hr => (scale x y hr _ ((tr _ _).1.trans (by rw [abs_neg]; exact cb c2 d h2 bd x y hr))).2)
 have mx : ∀ y : ℝ, y < 1 → max 0 (1 - y) = 1 - y := fun y hy => max_eq_right (by linarith)
 have la : La = a 0 0 := by
  have t1 : Filter.Tendsto (fun y : ℝ => a 0 0) (𝓝[<] 1) (𝓝 La) := by
   refine lim_y (C := Ca) (fun y y0 y1 => ?_)
   have := Ha 0 y (rgn_0y y0 y1)
   rw [mx y y1, P.T0 y y0 y1, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, h.side_x0 P.p_zero y0 y1] at this
   exact this
  exact tendsto_nhds_unique t1 tendsto_const_nhds
 have tb0 : Filter.Tendsto (fun y => b 0 y) (𝓝[<] 1) (𝓝 Lb) := by
  refine lim_y (C := Cb) (fun y y0 y1 => ?_)
  have := Hb 0 y (rgn_0y y0 y1)
  rw [mx y y1, P.T0 y y0 y1, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at this
  exact this
 have m1 : ∀ x : ℝ, 0 < x → max x (1 - 1) = x := fun x hx => by rw [sub_self]; exact max_eq_left hx.le
 have tA : Filter.Tendsto (fun x => a x 1 * Real.cos (Th x 1) + b x 1 * Real.sin (Th x 1)) (𝓝[>] 0) (𝓝 La) := by
  refine lim_x (C := Ca) (fun x x0 x1 => ?_)
  have := Ha x 1 (rgn_pos x0 x1 zero_le_one le_rfl)
  rwa [m1 x x0] at this
 have tB : Filter.Tendsto (fun x => b x 1 * Real.cos (Th x 1) - a x 1 * Real.sin (Th x 1)) (𝓝[>] 0) (𝓝 Lb) := by
  refine lim_x (C := Cb) (fun x x0 x1 => ?_)
  have := Hb x 1 (rgn_pos x0 x1 zero_le_one le_rfl)
  rwa [m1 x x0] at this
 have tT : Filter.Tendsto (fun x => Th x 1) (𝓝[>] 0) (𝓝 (Real.pi / 6)) := by
  obtain ⟨K, _, HK⟩ := P.T1m
  exact lim_x (C := K) (fun x x0 x1 => HK x x0 x1)
 have tc := (Real.continuous_cos.tendsto _).comp tT
 have ts := (Real.continuous_sin.tendsto _).comp tT
 rw [Real.cos_pi_div_six] at tc
 rw [Real.sin_pi_div_six] at ts
 have ra : Filter.Tendsto (fun x => a x 1) (𝓝[>] 0) (𝓝 (√3/2 * a 0 0 - 1/2 * Lb)) := by
  have := (tc.mul tA).sub (ts.mul tB)
  rw [la] at this
  refine this.congr (fun x => ?_)
  simp only [Function.comp]
  linear_combination (a x 1) * Real.sin_sq_add_cos_sq (Th x 1)
 have rb : Filter.Tendsto (fun x => b x 1) (𝓝[>] 0) (𝓝 (1/2 * a 0 0 + √3/2 * Lb)) := by
  have := (ts.mul tA).add (tc.mul tB)
  rw [la] at this
  refine this.congr (fun x => ?_)
  simp only [Function.comp]
  linear_combination (b x 1) * Real.sin_sq_add_cos_sq (Th x 1)
 have eb : b 1 1 = 1/2 * a 0 0 + √3/2 * Lb := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) rb
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  exact (h.side_y1 P.q_one hx.1 hx.2).symm
 refine ⟨Lb, Ld, Lg, fun x x0 x1 => (h.side_y1 P.q_one x0 x1).trans eb, ra, tb0, Cd + Cg, by positivity, fun x y hr => ?_⟩
 have k : 0 < (max x (1 - y)) ^ (1/10 : ℝ) := Real.rpow_pos_of_pos hr.pos _
 have := Hd x y hr
 have := Hg x y hr
 constructor
 ·refine (Hd x y hr).trans ?_
  gcongr; linarith
 ·refine (Hg x y hr).trans ?_
  gcongr; linarith
end
noncomputable section
open Topology Finset
structure Rot (a0 b0 d0 a1 b1 d1 a2 b2 d2 : ℝ) : Prop where
 r00 : a0 * a0 + b0 * b0 + d0 * d0 = 1
 r11 : a1 * a1 + b1 * b1 + d1 * d1 = 1
 r22 : a2 * a2 + b2 * b2 + d2 * d2 = 1
 r01 : a0 * a1 + b0 * b1 + d0 * d1 = 0
 r02 : a0 * a2 + b0 * b2 + d0 * d2 = 0
 r12 : a1 * a2 + b1 * b2 + d1 * d2 = 0
 ca0 : b1 * d2 - d1 * b2 = a0
 cb0 : d1 * a2 - a1 * d2 = b0
 cd0 : a1 * b2 - b1 * a2 = d0
 ca1 : b2 * d0 - d2 * b0 = a1
 cb1 : d2 * a0 - a2 * d0 = b1
 cd1 : a2 * b0 - b2 * a0 = d1
 ca2 : b0 * d1 - d0 * b1 = a2
 cb2 : d0 * a1 - a0 * d1 = b2
 cd2 : a0 * b1 - b0 * a1 = d2
 caa : a0 * a0 + a1 * a1 + a2 * a2 = 1
 cbb : b0 * b0 + b1 * b1 + b2 * b2 = 1
 cdd : d0 * d0 + d1 * d1 + d2 * d2 = 1
 cab : a0 * b0 + a1 * b1 + a2 * b2 = 0
 cad : a0 * d0 + a1 * d1 + a2 * d2 = 0
 cbd : b0 * d0 + b1 * d1 + b2 * d2 = 0
lemma cross_eq {a0 b0 d0 a1 b1 d1 a2 b2 d2 : ℝ}
  (r00 : a0 * a0 + b0 * b0 + d0 * d0 = 1) (r11 : a1 * a1 + b1 * b1 + d1 * d1 = 1) (r22 : a2 * a2 + b2 * b2 + d2 * d2 = 1)
  (r12 : a1 * a2 + b1 * b2 + d1 * d2 = 0)
  (W : a0 * (b1 * d2 - d1 * b2) + b0 * (d1 * a2 - a1 * d2) + d0 * (a1 * b2 - b1 * a2) = 1) :
  b1 * d2 - d1 * b2 = a0 ∧ d1 * a2 - a1 * d2 = b0 ∧ a1 * b2 - b1 * a2 = d0 := by
 have e : (b1 * d2 - d1 * b2 - a0)^2 + (d1 * a2 - a1 * d2 - b0)^2 + (a1 * b2 - b1 * a2 - d0)^2 = 0 := by
  linear_combination (a2 * a2 + b2 * b2 + d2 * d2) * r11 + r22 - (a1 * a2 + b1 * b2 + d1 * d2) * r12 - 2 * W + r00
 have h1 := sq_nonneg (b1 * d2 - d1 * b2 - a0)
 have h2 := sq_nonneg (d1 * a2 - a1 * d2 - b0)
 have h3 := sq_nonneg (a1 * b2 - b1 * a2 - d0)
 refine ⟨?_, ?_, ?_⟩
 ·exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (b1 * d2 - d1 * b2 - a0)^2 = 0))
 ·exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (d1 * a2 - a1 * d2 - b0)^2 = 0))
 ·exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (a1 * b2 - b1 * a2 - d0)^2 = 0))
lemma Rot.mk' {a0 b0 d0 a1 b1 d1 a2 b2 d2 : ℝ}
  (r00 : a0 * a0 + b0 * b0 + d0 * d0 = 1) (r11 : a1 * a1 + b1 * b1 + d1 * d1 = 1) (r22 : a2 * a2 + b2 * b2 + d2 * d2 = 1)
  (r01 : a0 * a1 + b0 * b1 + d0 * d1 = 0) (r02 : a0 * a2 + b0 * b2 + d0 * d2 = 0) (r12 : a1 * a2 + b1 * b2 + d1 * d2 = 0)
  (W : a0 * (b1 * d2 - d1 * b2) + b0 * (d1 * a2 - a1 * d2) + d0 * (a1 * b2 - b1 * a2) = 1) :
  Rot a0 b0 d0 a1 b1 d1 a2 b2 d2 := by
 obtain ⟨ca0, cb0, cd0⟩ := cross_eq r00 r11 r22 r12 W
 obtain ⟨ca1, cb1, cd1⟩ := cross_eq r11 r22 r00 (by linarith) (by linear_combination W)
 obtain ⟨ca2, cb2, cd2⟩ := cross_eq r22 r00 r11 (by linarith) (by linear_combination W)
 refine ⟨r00, r11, r22, r01, r02, r12, ca0, cb0, cd0, ca1, cb1, cd1, ca2, cb2, cd2, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·linear_combination W - a0 * ca0 - a1 * ca1 - a2 * ca2
 ·linear_combination W - b0 * cb0 - b1 * cb1 - b2 * cb2
 ·linear_combination W - d0 * cd0 - d1 * cd1 - d2 * cd2
 ·linear_combination - b0 * ca0 - b1 * ca1 - b2 * ca2
 ·linear_combination - d0 * ca0 - d1 * ca1 - d2 * ca2
 ·linear_combination - d0 * cb0 - d1 * cb1 - d2 * cb2
structure Fr (B : ℝ) (c1 c2 p q : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ) : Prop where
 sol : ∀ k, Sol B c1 c2 p q (a k) (b k) (d k) (g k)
 a00 : a 0 0 0 = 1
 a10 : a 1 0 0 = 0
 a20 : a 2 0 0 = 0
 b00 : b 0 0 0 = 0
 b10 : b 1 0 0 = 1
 b20 : b 2 0 0 = 0
 d00 : d 0 0 0 = 0
 d10 : d 1 0 0 = 0
 d20 : d 2 0 0 = 1
def cmb (n : Fin 3 → ℝ) (a : Fin 3 → ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := n 0 * a 0 x y + n 1 * a 1 x y + n 2 * a 2 x y
variable {B : ℝ} {c1 c2 c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ}
lemma Fr.rot (F : Fr B c1 c2 p q a b d g) {x y : ℝ} (hr : Rgn x y) :
  Rot (a 0 x y) (b 0 x y) (d 0 x y) (a 1 x y) (b 1 x y) (d 1 x y) (a 2 x y) (b 2 x y) (d 2 x y) := by
 have i := fun k l => (F.sol k).inner (F.sol l) hr
 have i00 := i 0 0
 have i11 := i 1 1
 have i22 := i 2 2
 have i01 := i 0 1
 have i02 := i 0 2
 have i12 := i 1 2
 simp only [F.a00, F.a10, F.a20, F.b00, F.b10, F.b20, F.d00, F.d10, F.d20, mul_one, mul_zero, zero_add, add_zero] at i00 i11 i22 i01 i02 i12
 refine Rot.mk' i00 i11 i22 i01 i02 i12 ?_
 have := path_const (φ := fun x y => a 0 x y * (b 1 x y * d 2 x y - d 1 x y * b 2 x y) + b 0 x y * (d 1 x y * a 2 x y - a 1 x y * d 2 x y)
   + d 0 x y * (a 1 x y * b 2 x y - b 1 x y * a 2 x y)) (fun x h0 h1 => ?_) (fun x y hr => ?_) hr
 ·simp only [F.a00, F.a10, F.a20, F.b00, F.b10, F.b20, F.d00, F.d10, F.d20] at this
  rw [this]; norm_num
 ·have hr := rgn_x0 h0 h1
  have A := fun k => (F.sol k).ta.dx hr
  have Bb := fun k => (F.sol k).tb.dx hr
  have D := fun k => (F.sol k).td.dx hr
  exact ((((A 0).mul (((Bb 1).mul (D 2)).sub ((D 1).mul (Bb 2)))).add ((Bb 0).mul (((D 1).mul (A 2)).sub ((A 1).mul (D 2))))).add
   ((D 0).mul (((A 1).mul (Bb 2)).sub ((Bb 1).mul (A 2))))).congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
 ·have A := fun k => (F.sol k).ta.dy hr
  have Bb := fun k => (F.sol k).tb.dy hr
  have D := fun k => (F.sol k).td.dy hr
  exact ((((A 0).mul (((Bb 1).mul (D 2)).sub ((D 1).mul (Bb 2)))).add ((Bb 0).mul (((D 1).mul (A 2)).sub ((A 1).mul (D 2))))).add
   ((D 0).mul (((A 1).mul (Bb 2)).sub ((Bb 1).mul (A 2))))).congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
lemma Fr.sc (F : Fr B c1 c2 p q a b d g) (n : Fin 3 → ℝ) : Sol B c1 c2 p q (cmb n a) (cmb n b) (cmb n d) (cmb n g) := by
 have h := ((F.sol 0).lin (F.sol 1) (n 0) (n 1)).lin (F.sol 2) 1 (n 2)
 have e : ∀ f : Fin 3 → ℝ → ℝ → ℝ, (fun x y => 1 * (n 0 * f 0 x y + n 1 * f 1 x y) + n 2 * f 2 x y) = cmb n f := by
  intro f; funext x y; simp only [cmb]; ring
 simp only [e] at h
 exact h
lemma Fr.sc_norm (F : Fr B c1 c2 p q a b d g) (n : Fin 3 → ℝ) {x y : ℝ} (hr : Rgn x y) :
  cmb n a x y ^ 2 + cmb n b x y ^ 2 + cmb n d x y ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
 have := (F.sc n).inner (F.sc n) hr
 simp only [cmb, F.a00, F.a10, F.a20, F.b00, F.b10, F.b20, F.d00, F.d10, F.d20] at this ⊢
 linear_combination this
lemma sq_zero3 {a b d : ℝ} (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) (hb : b = 1) : a = 0 ∧ d = 0 := by
 subst hb
 have := sq_nonneg a
 have := sq_nonneg d
 exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
lemma ge_x0 {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) {r : ℝ} (H : ∀ x, 0 < x → x ≤ 1 → r ≤ f x y) :
  r ≤ f 0 y := by
 have hc := (h.dx (rgn_0y y0 y1)).continuousWithinAt
 have h2 : Filter.Tendsto (fun x => f x y) (𝓝[>] 0) (𝓝 (f 0 y)) := by
  refine hc.tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx using ⟨hx.1.le, hx.2⟩
 refine ge_of_tendsto h2 ?_
 filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx using H x hx.1 hx.2
lemma rev {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivWithinAt f f' (Set.Icc 0 1) (1 - t)) :
  HasDerivWithinAt (fun t => f (1 - t)) (-f') (Set.Icc 0 1) t := by
 have h1 : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Set.Icc 0 1) t := by
  simpa using (hasDerivWithinAt_id t _).const_sub 1
 have := h.comp t h1 (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
 rw [mul_neg_one] at this
 exact this
lemma ioc_sub : Set.Ioc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 ⊆ {z : ℝ × ℝ | Rgn z.1 z.2} := fun _ hz => rgn_pos hz.1.1 hz.1.2 hz.2.1 hz.2.2
lemma Fr.step1 (P : Pk B c s p q Th I Ix) (F : Fr B c1 c2 p q a b d g)
  (h2 : ∀ x y, Rgn x y → 0 ≤ c2 x y) (l2 : Lpz c2) (hβ : 0 ≤ b 1 1 1)
  (hβ' : 0 < b 1 1 1 ∨ ∀ x y, Rgn x y → 0 < c2 x y) (base : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ b 1 1 y) :
  ∀ x y, Rgn x y → b 1 1 1 ≤ b 1 x y ∧ a 1 x y ≤ 0 ∧ 0 ≤ d 1 x y := by
 have hB : 0 < B := lt_of_lt_of_le one_pos P.hB
 have b0 : ∀ x, 0 ≤ x → x ≤ 1 → b 1 x 0 = 1 := fun x h0 h1 => ((F.sol 1).side_y0 P.q_zero h0 h1).trans F.b10
 have cn : ∀ x ∈ Set.Ioc (0:ℝ) 1, Cn (fun y => - a 1 x y) (fun y => b 1 x y) (fun y => d 1 x y) (fun y => -(B * p x y)) (fun y => B * c2 x y) := by
  intro x hx
  have rg : ∀ t ∈ Set.Icc (0:ℝ) 1, Rgn x t := fun t ht => rgn_pos hx.1 hx.2 ht.1 ht.2
  have z := (F.rot (rgn_x0 hx.1.le hx.2)).r11
  have z := sq_zero3 (a := a 1 x 0) (b := b 1 x 0) (d := d 1 x 0) (by linear_combination z) (b0 x hx.1.le hx.2)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, by simp [z.1], z.2, ?_, fun t ht => ?_, fun t ht => ?_⟩
  ·exact ((F.sol 1).ta.dy (rg t ht)).neg.congr_deriv (by ring)
  ·exact ((F.sol 1).tb.dy (rg t ht)).congr_deriv (by ring)
  ·exact ((F.sol 1).td.dy (rg t ht)).congr_deriv (by ring)
  ·rw [b0 x hx.1.le hx.2]; exact one_pos
  ·have := mul_nonneg hB.le (neg_nonneg.2 (P.p_np x t (rg t ht))); linarith
  ·exact mul_nonneg hB.le (h2 x t (rg t ht))
 have cb := (F.sol 1).tb.cont.mono ioc_sub
 have ca := (F.sol 1).ta.cont.mono ioc_sub
 have cd := (F.sol 1).td.cont.mono ioc_sub
 have cp := P.lp.cont.mono ioc_sub
 have cc := l2.cont.mono ioc_sub
 have hp := Cn.param (J := Set.Ioc 0 1) isPreconnected_Ioc cn cb
  (((continuousOn_const.mul cp).neg.mul ca.neg).add ((continuousOn_const.mul cc).mul cd))
  (fun x hx => by
   have e : b 1 x 1 = b 1 1 1 := (F.sol 1).side_y1 P.q_one hx.1 hx.2
   refine ⟨by rw [e]; exact hβ, ?_⟩
   rw [e]
   exact hβ'.imp id (fun h t ht => mul_pos hB (h x t (rgn_pos hx.1 hx.2 ht.1 ht.2))))
  (x0 := 1) ⟨one_pos, le_rfl⟩ base
 have key : ∀ x y, 0 < x → x ≤ 1 → 0 ≤ y → y ≤ 1 → b 1 1 1 ≤ b 1 x y ∧ 0 ≤ - a 1 x y ∧ 0 ≤ d 1 x y := by
  intro x y x0 x1 y0 y1
  have hx : x ∈ Set.Ioc (0:ℝ) 1 := ⟨x0, x1⟩
  have e : b 1 x 1 = b 1 1 1 := (F.sol 1).side_y1 P.q_one hx.1 hx.2
  have := (cn x hx).anti (hp x hx) y0 y1 le_rfl
  have h3 := (cn x hx).signs (hp x hx) ⟨y0, y1⟩
  exact ⟨by rw [← e]; exact this, h3.1, h3.2⟩
 intro x y hr
 rcases hr.1.lt_or_eq with h0 | h0
 ·have := key x y h0 hr.2.1 hr.2.2.1 hr.2.2.2.1
  exact ⟨this.1, by linarith [this.2.1], this.2.2⟩
 ·subst h0
  have y1 : y < 1 := by rcases hr.2.2.2.2 with h | h; exacts [absurd h (lt_irrefl _), h]
  refine ⟨ge_x0 (F.sol 1).tb hr.2.2.1 y1 (fun x x0 x1 => (key x y x0 x1 hr.2.2.1 y1.le).1), ?_,
   ge_x0 (F.sol 1).td hr.2.2.1 y1 (fun x x0 x1 => (key x y x0 x1 hr.2.2.1 y1.le).2.2)⟩
  rw [(F.sol 1).side_x0 P.p_zero hr.2.2.1 y1, F.a10]
lemma Fr.side0 (P : Pk B c s p q Th I Ix) (F : Fr B c1 c2 p q a b d g) {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) :
  a 0 0 y = 1 ∧ b 0 0 y = 0 ∧ d 0 0 y = 0 ∧ a 1 0 y = 0 ∧ a 2 0 y = 0 ∧ b 2 0 y = - d 1 0 y ∧ d 2 0 y = b 1 0 y := by
 have e0 := ((F.sol 0).side_x0 P.p_zero y0 y1).trans F.a00
 have e1 := ((F.sol 1).side_x0 P.p_zero y0 y1).trans F.a10
 have e2 := ((F.sol 2).side_x0 P.p_zero y0 y1).trans F.a20
 have R := F.rot (rgn_0y y0 y1)
 have z := sq_zero3 (a := b 0 0 y) (b := a 0 0 y) (d := d 0 0 y) (by linear_combination R.r00) e0
 refine ⟨e0, z.1, z.2, e1, e2, ?_, ?_⟩
 ·have := R.cb2; rw [z.2, e0] at this; linarith
 ·have := R.cd2; rw [z.1, e0] at this; linarith
lemma Fr.step2 (P : Pk B c s p q Th I Ix) (F : Fr B c1 c2 p q a b d g)
  (h1 : ∀ x y, Rgn x y → 0 ≤ c1 x y ∧ c1 x y ≤ c x y) (h2 : ∀ x y, Rgn x y → 0 ≤ c2 x y ∧ c2 x y ≤ c x y)
  (hd : ∀ y, 0 ≤ y → y < 1 → 0 ≤ d 1 0 y) :
  ∃ γ : ℝ, 0 ≤ γ ∧ b 1 1 1 ^ 2 + γ ^ 2 = 3/4 ∧ (∀ x, 0 < x → x ≤ 1 → b 0 x 1 = 1/2 ∧ b 1 x 1 = b 1 1 1 ∧ b 2 x 1 = - γ) ∧
   Filter.Tendsto (fun x => a 0 x 1) (𝓝[>] 0) (𝓝 (√3/2)) ∧
   Filter.Tendsto (fun x => a 1 x 1) (𝓝[>] 0) (𝓝 (- (b 1 1 1 / √3))) ∧
   Filter.Tendsto (fun x => a 2 x 1) (𝓝[>] 0) (𝓝 (γ / √3)) ∧
   ∃ (Lg : Fin 3 → ℝ) (C : ℝ), 0 < C ∧ ∀ x y, Rgn x y →
    |d 0 x y - 0| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |d 1 x y - 2 * γ / √3| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |d 2 x y - 2 * b 1 1 1 / √3| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    ∀ k, |g k x y - Lg k| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) := by
 have s3 : 0 < √3 := by positivity
 have s33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
 obtain ⟨u0, v0, w0, p0, q0, r0, C0, hC0, H0⟩ := P.corner (F.sol 0) h1 h2
 obtain ⟨u1, v1, w1, p1, q1, r1, C1, hC1, H1⟩ := P.corner (F.sol 1) h1 h2
 obtain ⟨u2, v2, w2, p2, q2, r2, C2, hC2, H2⟩ := P.corner (F.sol 2) h1 h2
 rw [F.a00] at p0 q0
 rw [F.a10] at p1 q1
 rw [F.a20] at p2 q2
 have ev : ∀ᶠ y : ℝ in 𝓝[<] 1, 0 ≤ y ∧ y < 1 := by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with y hy using hy
 have eu0 : u0 = 0 := tendsto_nhds_unique r0 (tendsto_const_nhds.congr' (by
  filter_upwards [ev] with y hy using (F.side0 P hy.1 hy.2).2.1.symm))
 have td : ∀ {k : Fin 3} {v C : ℝ}, (∀ x y, Rgn x y → |d k x y - v| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ)) →
   Filter.Tendsto (fun y => d k 0 y) (𝓝[<] 1) (𝓝 v) := by
  intro k v C h
  refine lim_y (C := C) (fun y y0 y1 => ?_)
  have := h 0 y (rgn_0y y0 y1)
  rwa [max_eq_right (by linarith : (0:ℝ) ≤ 1 - y)] at this
 have t0 := td (fun x y hr => (H0 x y hr).1)
 have t1 := td (fun x y hr => (H1 x y hr).1)
 have t2 := td (fun x y hr => (H2 x y hr).1)
 have ev0 : v0 = 0 := tendsto_nhds_unique t0 (tendsto_const_nhds.congr' (by
  filter_upwards [ev] with y hy using (F.side0 P hy.1 hy.2).2.2.1.symm))
 have ev1 : v1 = - u2 := tendsto_nhds_unique t1 (r2.neg.congr' (by
  filter_upwards [ev] with y hy
  rw [(F.side0 P hy.1 hy.2).2.2.2.2.2.1, neg_neg]))
 have ev2 : v2 = u1 := tendsto_nhds_unique t2 (r1.congr' (by
  filter_upwards [ev] with y hy using (F.side0 P hy.1 hy.2).2.2.2.2.2.2.symm))
 have v1n : 0 ≤ v1 := ge_of_tendsto t1 (by filter_upwards [ev] with y hy using hd y hy.1 hy.2)
 have nrm : u1 * u1 + u2 * u2 = 1 := by
  refine tendsto_nhds_unique ((r1.mul r1).add (r2.mul r2)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev] with y hy
  have R := (F.rot (rgn_0y hy.1 hy.2)).cbb
  rw [(F.side0 P hy.1 hy.2).2.1] at R
  linarith
 have hb1 : b 1 1 1 = √3/2 * u1 := by have := p1 1 one_pos le_rfl; linarith
 have eu1 : u1 = 2 * b 1 1 1 / √3 := by
  rw [hb1]; field_simp
 refine ⟨√3/2 * v1, by positivity, ?_, ?_, ?_, ?_, ?_, ![w0, w1, w2], C0 + C1 + C2, by positivity, ?_⟩
 ·rw [hb1, ev1]; linear_combination (1/4) * (u1 * u1 + u2 * u2) * s33 + (3/4) * nrm
 ·intro x x0 x1
  refine ⟨by rw [p0 x x0 x1, eu0]; ring, (F.sol 1).side_y1 P.q_one x0 x1, by rw [p2 x x0 x1, ev1]; ring⟩
 ·convert q0 using 2; rw [eu0]; ring
 ·convert q1 using 2; rw [eu1]; field_simp; ring
 ·convert q2 using 2; rw [ev1]; field_simp; ring
 ·intro x y hr
  have k : 0 < (max x (1 - y)) ^ (1/10 : ℝ) := Real.rpow_pos_of_pos hr.pos _
  have i0 : C0 * (max x (1 - y)) ^ (1/10 : ℝ) ≤ (C0 + C1 + C2) * (max x (1 - y)) ^ (1/10 : ℝ) := by gcongr; linarith
  have i1 : C1 * (max x (1 - y)) ^ (1/10 : ℝ) ≤ (C0 + C1 + C2) * (max x (1 - y)) ^ (1/10 : ℝ) := by gcongr; linarith
  have i2 : C2 * (max x (1 - y)) ^ (1/10 : ℝ) ≤ (C0 + C1 + C2) * (max x (1 - y)) ^ (1/10 : ℝ) := by gcongr; linarith
  have j0 := H0 x y hr
  have j1 := H1 x y hr
  have j2 := H2 x y hr
  rw [ev0] at j0
  rw [ev2, eu1] at j2
  refine ⟨j0.1.trans i0, ?_, j2.1.trans i2, ?_⟩
  ·have : 2 * (√3/2 * v1) / √3 = v1 := by field_simp
   rw [this]; exact j1.1.trans i1
  ·intro k
   fin_cases k
   ·exact j0.2.trans i0
   ·exact j1.2.trans i1
   ·exact j2.2.trans i2
lemma Fr.step3 (P : Pk B c s p q Th I Ix) (F : Fr B c1 c2 p q a b d g)
  (h2 : ∀ x y, Rgn x y → 0 ≤ c2 x y) (l2 : Lpz c2) (hβ : 0 ≤ b 1 1 1)
  (hβ' : 0 < b 1 1 1 ∨ ∀ x y, Rgn x y → 0 < c2 x y) {γ : ℝ} (hγ : b 1 1 1 ^ 2 + γ ^ 2 = 3/4)
  (hs : ∀ x, 0 < x → x ≤ 1 → b 0 x 1 = 1/2 ∧ b 1 x 1 = b 1 1 1 ∧ b 2 x 1 = - γ)
  (base : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ cmb ![1/2, b 1 1 1, -γ] b 1 y) :
  ∀ x y, Rgn x y → b 1 1 1 ≤ cmb ![1/2, b 1 1 1, -γ] b x y ∧ 0 ≤ cmb ![1/2, b 1 1 1, -γ] a x y ∧ cmb ![1/2, b 1 1 1, -γ] d x y ≤ 0 := by
 have hB : 0 < B := lt_of_lt_of_le one_pos P.hB
 set β := b 1 1 1 with hβdef
 set n : Fin 3 → ℝ := ![1/2, β, -γ] with hn
 have S := F.sc n
 have b1 : ∀ x, 0 < x → x ≤ 1 → cmb n b x 1 = 1 := by
  intro x h0 h1
  have := hs x h0 h1
  simp only [cmb, this.1, this.2.1, this.2.2, hn, Matrix.cons_val]
  linear_combination hγ
 have b0 : ∀ x, 0 ≤ x → x ≤ 1 → cmb n b x 0 = β := by
  intro x h0 h1
  simp only [cmb, (F.sol 0).side_y0 P.q_zero h0 h1, (F.sol 1).side_y0 P.q_zero h0 h1, (F.sol 2).side_y0 P.q_zero h0 h1, F.b00, F.b10, F.b20,
   hn, Matrix.cons_val]
  ring
 have cn : ∀ x ∈ Set.Ioc (0:ℝ) 1, Cn (fun t => cmb n a x (1 - t)) (fun t => cmb n b x (1 - t)) (fun t => - cmb n d x (1 - t))
   (fun t => -(B * p x (1 - t))) (fun t => B * c2 x (1 - t)) := by
  intro x hx
  have rg : ∀ t ∈ Set.Icc (0:ℝ) 1, Rgn x (1 - t) := fun t ht => rgn_pos hx.1 hx.2 (by linarith [ht.2]) (by linarith [ht.1])
  have z := F.sc_norm n (rgn_pos hx.1 hx.2 zero_le_one le_rfl)
  have z := sq_zero3 (a := cmb n a x 1) (b := cmb n b x 1) (d := cmb n d x 1)
   (by rw [z]; simp only [hn, Matrix.cons_val]; linear_combination hγ) (b1 x hx.1 hx.2)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, by simp [z.1], by simp [z.2], ?_, fun t ht => ?_, fun t ht => ?_⟩
  ·exact (rev (S.ta.dy (rg t ht))).congr_deriv (by ring)
  ·exact (rev (S.tb.dy (rg t ht))).congr_deriv (by ring)
  ·exact (rev (S.td.dy (rg t ht))).neg.congr_deriv (by ring)
  ·simp only [sub_zero]; rw [b1 x hx.1 hx.2]; exact one_pos
  ·have := mul_nonneg hB.le (neg_nonneg.2 (P.p_np x (1 - t) (rg t ht))); linarith
  ·exact mul_nonneg hB.le (h2 x (1 - t) (rg t ht))
 have cr : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2} →
   ContinuousOn (fun z : ℝ × ℝ => f z.1 (1 - z.2)) (Set.Ioc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  intro f hf
  refine hf.comp (f := fun z : ℝ × ℝ => (z.1, 1 - z.2)) (by fun_prop) (fun z hz => ?_)
  exact rgn_pos hz.1.1 hz.1.2 (by linarith [hz.2.2]) (by linarith [hz.2.1])
 have hp := Cn.param (J := Set.Ioc 0 1) isPreconnected_Ioc cn (cr S.tb.cont)
  (((continuousOn_const.mul (cr P.lp.cont)).neg.mul (cr S.ta.cont)).add ((continuousOn_const.mul (cr l2.cont)).mul (cr S.td.cont).neg))
  (fun x hx => by
   have e : cmb n b x (1 - 1) = β := by rw [sub_self]; exact b0 x hx.1.le hx.2
   refine ⟨by rw [e]; exact hβ, ?_⟩
   rw [e]
   exact hβ'.imp id (fun h t ht => mul_pos hB (h x _ (rgn_pos hx.1 hx.2 (by linarith [ht.2]) (by linarith [ht.1])))))
  (x0 := 1) ⟨one_pos, le_rfl⟩ (fun t ht => base (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
 have key : ∀ x y, 0 < x → x ≤ 1 → 0 ≤ y → y ≤ 1 → β ≤ cmb n b x y ∧ 0 ≤ cmb n a x y ∧ 0 ≤ - cmb n d x y := by
  intro x y x0 x1 y0 y1
  have hx : x ∈ Set.Ioc (0:ℝ) 1 := ⟨x0, x1⟩
  have h3 := (cn x hx).anti (hp x hx) (s := 1 - y) (t := 1) (by linarith) (by linarith) le_rfl
  have h4 := (cn x hx).signs (hp x hx) (t := 1 - y) ⟨by linarith, by linarith⟩
  simp only [sub_self, sub_sub_cancel] at h3 h4
  rw [b0 x x0.le x1] at h3
  exact ⟨h3, h4.1, h4.2⟩
 intro x y hr
 rcases hr.1.lt_or_eq with h0 | h0
 ·have := key x y h0 hr.2.1 hr.2.2.1 hr.2.2.2.1
  exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
 ·subst h0
  have y1 : y < 1 := by rcases hr.2.2.2.2 with h | h; exacts [absurd h (lt_irrefl _), h]
  refine ⟨ge_x0 S.tb hr.2.2.1 y1 (fun x x0 x1 => (key x y x0 x1 hr.2.2.1 y1.le).1),
   ge_x0 S.ta hr.2.2.1 y1 (fun x x0 x1 => (key x y x0 x1 hr.2.2.1 y1.le).2.1), ?_⟩
  have := ge_x0 (F.sc (fun k => - n k)).td hr.2.2.1 y1 (r := 0) (fun x x0 x1 => by
   have := (key x y x0 x1 hr.2.2.1 y1.le).2.2
   simp only [cmb] at this ⊢; linarith)
  simp only [cmb] at this ⊢; linarith
end
noncomputable section
open Topology Finset
lemma pos_start {d b k : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
  (dd : ∀ t ∈ Set.Icc 0 y, HasDerivWithinAt d (k t * b t) (Set.Icc 0 y) t) (cb : ContinuousWithinAt b (Set.Icc 0 y) 0)
  (b0 : 0 < b 0) (hb : ∀ t ∈ Set.Icc 0 y, 0 ≤ b t) (hk : ∀ t ∈ Set.Icc 0 y, 0 ≤ k t) (hk' : ∀ t ∈ Set.Ioo 0 y, 0 < k t) : d 0 < d y := by
 have hc : ∀ᶠ z in 𝓝[Set.Icc 0 y] (0:ℝ), 0 < b z := cb.eventually (lt_mem_nhds b0)
 rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
 obtain ⟨ε, hε, H⟩ := hc
 have hδ0 : 0 < min (ε / 2) y := lt_min (by linarith) hy
 have hδt : min (ε / 2) y ≤ y := min_le_right _ _
 have s1 := smono1 (f := d) (f' := fun y => k y * b y) hδ0
  (fun z hz => (dd z ⟨hz.1, hz.2.trans hδt⟩).mono (Set.Icc_subset_Icc le_rfl hδt))
  (fun z hz => by
   have h1 : z < ε := by linarith [hz.2, min_le_left (ε / 2) y]
   have h2 := H (y := z) (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact h1) ⟨hz.1.le, by linarith [hz.2]⟩
   exact mul_pos (hk' z ⟨hz.1, by linarith [hz.2]⟩) h2)
 have s2 := mono1 (f := d) (f' := fun y => k y * b y) hδt
  (fun z hz => (dd z ⟨hδ0.le.trans hz.1, hz.2⟩).mono (Set.Icc_subset_Icc hδ0.le le_rfl))
  (fun z hz => mul_nonneg (hk z ⟨hδ0.le.trans hz.1, hz.2⟩) (hb z ⟨hδ0.le.trans hz.1, hz.2⟩))
 linarith
structure NF (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ) : Prop where
 P : Pk B c s p q Th I Ix
 F : Fr B s c p q a b d g
 hb : ∀ y, 0 ≤ y → y < 1 → 0 < b 1 1 y
 hb1 : b 1 1 1 = 0
theorem exists_NF : ∃ (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ), NF B c s p q Th I Ix a b d g := by
 obtain ⟨B, c, s, p, q, Th, I, Ix, P, a1, b1, d1, g1, S1, h1, h2, h3, h4, h5, h6⟩ := exists_pk
 obtain ⟨a0, b0, d0, g0, S0, i1, i2, i3, i4⟩ := P.frN 1 0 0
 obtain ⟨a2, b2, d2, g2, S2, j1, j2, j3, j4⟩ := P.frN 0 0 1
 refine ⟨B, c, s, p, q, Th, I, Ix, ![a0, a1, a2], ![b0, b1, b2], ![d0, d1, d2], ![g0, g1, g2], P,
  ⟨fun k => ?_, i1, h1, j1, i2, h2, j2, i3, h3, j3⟩, h5, h6⟩
 fin_cases k
 ·exact S0
 ·exact S1
 ·exact S2
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ}
abbrev n3 : Fin 3 → ℝ := ![1/2, 0, -(√3/2)]
lemma cmb_n3 (a : Fin 3 → ℝ → ℝ → ℝ) (x y : ℝ) : cmb n3 a x y = 1/2 * a 0 x y - √3/2 * a 2 x y := by
 simp only [cmb, n3, Matrix.cons_val]; ring
namespace NF
variable (K : NF B c s p q Th I Ix a b d g)
include K
lemma Bpos : 0 < B := lt_of_lt_of_le one_pos K.P.hB
lemma s1 {x y : ℝ} (hr : Rgn x y) : 0 ≤ s x y ∧ s x y ≤ c x y := ⟨K.P.s_nn _ _ hr, K.P.s_le _ _ hr⟩
lemma c1 {x y : ℝ} (hr : Rgn x y) : 0 ≤ c x y ∧ c x y ≤ c x y := ⟨(K.P.c_pos _ _ hr).le, le_rfl⟩
lemma z {x y : ℝ} (hr : Rgn x y) : 0 ≤ b 1 x y ∧ a 1 x y ≤ 0 ∧ 0 ≤ d 1 x y := by
 have := K.F.step1 K.P (fun x y hr => (K.c1 hr).1) K.P.lc K.hb1.ge (Or.inr K.P.c_pos) (fun y hy => by
  rcases hy.2.lt_or_eq with h | h
  ·exact (K.hb y hy.1 h).le
  ·rw [h, K.hb1]) x y hr
 rwa [K.hb1] at this
lemma dz0 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : b 1 x 0 = 1 ∧ a 1 x 0 = 0 ∧ d 1 x 0 = 0 ∧ b 0 x 0 = 0 ∧ b 2 x 0 = 0 := by
 have e := ((K.F.sol 1).side_y0 K.P.q_zero h0 h1).trans K.F.b10
 have z := sq_zero3 (a := a 1 x 0) (b := b 1 x 0) (d := d 1 x 0) (by linear_combination (K.F.rot (rgn_x0 h0 h1)).r11) e
 exact ⟨e, z.1, z.2, ((K.F.sol 0).side_y0 K.P.q_zero h0 h1).trans K.F.b00, ((K.F.sol 2).side_y0 K.P.q_zero h0 h1).trans K.F.b20⟩
lemma dz_pos {x y : ℝ} (hr : Rgn x y) (hy : 0 < y) : 0 < d 1 x y := by
 have h0 := K.dz0 hr.1 hr.2.1
 have := pos_start (d := fun y => d 1 x y) (b := fun y => b 1 x y) (k := fun y => B * c x y) hy
  (fun t ht => (((K.F.sol 1).td.dy (hr.down ht.1 ht.2)).mono (ss01 le_rfl hr.2.2.2.1)).congr_deriv (by ring))
  (((K.F.sol 1).tb.dy (hr.down le_rfl hy.le)).continuousWithinAt.mono (ss01 le_rfl hr.2.2.2.1))
  (by rw [h0.1]; exact one_pos) (fun t ht => (K.z (hr.down ht.1 ht.2)).1)
  (fun t ht => mul_nonneg K.Bpos.le (K.c1 (hr.down ht.1 ht.2)).1)
  (fun t ht => mul_pos K.Bpos (K.P.c_pos _ _ (hr.down ht.1.le ht.2.le)))
 simpa only [h0.2.2.1] using this
lemma bz_pos {x y : ℝ} (hr : Rgn x y) (hy : y < 1) : 0 < b 1 x y := by
 have e1 : y < (1 + y) / 2 := by linarith
 have hr2 : Rgn x ((1 + y) / 2) := rgn_lt hr.1 hr.2.1 (by linarith [hr.2.2.1]) (by linarith)
 have := smono1 (f := fun y => - b 1 x y) (f' := fun y => B * (p x y * a 1 x y + c x y * d 1 x y)) e1
  (fun t ht => (((K.F.sol 1).tb.dy (hr2.down (hr.2.2.1.trans ht.1) ht.2)).neg.mono (ss01 hr.2.2.1 (by linarith))).congr_deriv (by ring))
  (fun t ht => by
   have hr' := hr2.down (hr.2.2.1.trans ht.1.le) ht.2.le
   have h1 := mul_nonneg_of_nonpos_of_nonpos (K.P.p_np _ _ hr') (K.z hr').2.1
   have h2 := mul_pos (K.P.c_pos _ _ hr') (K.dz_pos hr' (lt_of_le_of_lt hr.2.2.1 ht.1))
   exact mul_pos K.Bpos (by linarith))
 have := (K.z hr2).1
 linarith
lemma corner : (∀ x, 0 < x → x ≤ 1 → b 0 x 1 = 1/2 ∧ b 1 x 1 = 0 ∧ b 2 x 1 = - (√3/2)) ∧
   Filter.Tendsto (fun x => a 0 x 1) (𝓝[>] 0) (𝓝 (√3/2)) ∧
   Filter.Tendsto (fun x => a 1 x 1) (𝓝[>] 0) (𝓝 0) ∧
   Filter.Tendsto (fun x => a 2 x 1) (𝓝[>] 0) (𝓝 (1/2)) ∧
   ∃ (Lg : Fin 3 → ℝ) (C : ℝ), 0 < C ∧ ∀ x y, Rgn x y →
    |d 0 x y - 0| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |d 1 x y - 1| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |d 2 x y - 0| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    ∀ k, |g k x y - Lg k| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) := by
 have s3 : 0 < √3 := by positivity
 have s33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
 obtain ⟨γ, h0, h1, h2, h3, h4, h5, Lg, C, hC, H⟩ := K.F.step2 K.P (fun x y hr => K.s1 hr) (fun x y hr => K.c1 hr)
  (fun y y0 y1 => (K.z (rgn_0y y0 y1)).2.2)
 rw [K.hb1] at h1 h2 h4
 have hγ : γ = √3/2 := by
  have : (γ - √3/2) * (γ + √3/2) = 0 := by linear_combination h1 - (1/4) * s33
  rcases mul_eq_zero.1 this with h | h
  ·linarith
  ·linarith
 subst hγ
 have e1 : 2 * (√3/2) / √3 = 1 := by field_simp
 have e2 : √3/2 / √3 = 1/2 := by field_simp
 rw [e2] at h5
 rw [zero_div, neg_zero] at h4
 refine ⟨h2, h3, h4, h5, Lg, C, hC, fun x y hr => ?_⟩
 have := H x y hr
 rw [K.hb1, e1] at this
 simpa using this
lemma base3 {t y : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (hy0 : 0 ≤ y) (hy : y ≤ t) :
  0 ≤ b 0 1 t * b 0 1 y + b 1 1 t * b 1 1 y + b 2 1 t * b 2 1 y := by
 have rg : ∀ y, 0 ≤ y → y ≤ 1 → Rgn 1 y := fun y h0 h1 => rgn_pos one_pos le_rfl h0 h1
 have mm : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ τ ∈ Set.Icc (0:ℝ) 1, 0 ≤ t * (1 - τ) ∧ t * (1 - τ) ≤ 1 := by
  intro t ht τ hτ
  have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  exact ⟨mul_nonneg ht.1 h1, by nlinarith [ht.1, ht.2, hτ.1]⟩
 have dr : ∀ {f fx fy : ℝ → ℝ → ℝ}, T1 f fx fy → ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ τ ∈ Set.Icc (0:ℝ) 1,
   HasDerivWithinAt (fun τ => f 1 (t * (1 - τ))) (-t * fy 1 (t * (1 - τ))) (Set.Icc 0 1) τ := by
  intro f fx fy h t ht τ hτ
  have h1 : HasDerivWithinAt (fun τ : ℝ => t * (1 - τ)) (-t) (Set.Icc 0 1) τ := by
   have := ((hasDerivWithinAt_id τ (Set.Icc 0 1)).const_sub 1).const_mul t
   simpa using this
  have := (h.dy (rg _ (mm t ht τ hτ).1 (mm t ht τ hτ).2)).comp τ h1 (fun z hz => mm t ht z hz)
  exact this.congr_deriv (by ring)
 have cr : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2} →
   ContinuousOn (fun z : ℝ × ℝ => f 1 (z.1 * (1 - z.2))) (Set.Ico (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  intro f hf
  refine hf.comp (f := fun z : ℝ × ℝ => (1, z.1 * (1 - z.2))) (by fun_prop) (fun z hz => ?_)
  have := mm z.1 hz.1 z.2 hz.2
  exact rg _ this.1 this.2
 have cl : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2} →
   ContinuousOn (fun z : ℝ × ℝ => f 1 z.1) (Set.Ico (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  intro f hf
  refine hf.comp (f := fun z : ℝ × ℝ => (1, z.1)) (by fun_prop) (fun z hz => ?_)
  exact rg _ hz.1.1 hz.1.2.le
 have ca := fun k => cr (K.F.sol k).ta.cont
 have cb := fun k => cr (K.F.sol k).tb.cont
 have cd := fun k => cr (K.F.sol k).td.cont
 have cT := fun k => cl (K.F.sol k).tb.cont
 have ct : ContinuousOn (fun z : ℝ × ℝ => z.1) (Set.Ico (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by fun_prop
 have hp := Cn.param (J := Set.Ico 0 1) isPreconnected_Ico
  (A := fun t τ => b 0 1 t * a 0 1 (t * (1 - τ)) + b 1 1 t * a 1 1 (t * (1 - τ)) + b 2 1 t * a 2 1 (t * (1 - τ)))
  (b := fun t τ => b 0 1 t * b 0 1 (t * (1 - τ)) + b 1 1 t * b 1 1 (t * (1 - τ)) + b 2 1 t * b 2 1 (t * (1 - τ)))
  (d := fun t τ => -(b 0 1 t * d 0 1 (t * (1 - τ)) + b 1 1 t * d 1 1 (t * (1 - τ)) + b 2 1 t * d 2 1 (t * (1 - τ))))
  (w := fun t τ => -(t * B * p 1 (t * (1 - τ)))) (k := fun t τ => t * B * c 1 (t * (1 - τ)))
  (fun t ht => by
   have R := K.F.rot (rg t ht.1 ht.2.le)
   refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_, ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
   ·exact ((((dr (K.F.sol 0).ta t ht τ hτ).const_mul _).add ((dr (K.F.sol 1).ta t ht τ hτ).const_mul _)).add
     ((dr (K.F.sol 2).ta t ht τ hτ).const_mul _)).congr_deriv (by ring)
   ·exact ((((dr (K.F.sol 0).tb t ht τ hτ).const_mul _).add ((dr (K.F.sol 1).tb t ht τ hτ).const_mul _)).add
     ((dr (K.F.sol 2).tb t ht τ hτ).const_mul _)).congr_deriv (by ring)
   ·exact ((((dr (K.F.sol 0).td t ht τ hτ).const_mul _).add ((dr (K.F.sol 1).td t ht τ hτ).const_mul _)).add
     ((dr (K.F.sol 2).td t ht τ hτ).const_mul _)).neg.congr_deriv (by ring)
   ·simp only [sub_zero, mul_one]; linear_combination R.cab
   ·simp only [sub_zero, mul_one]; linear_combination -R.cbd
   ·simp only [sub_zero, mul_one]; rw [R.cbb]; exact one_pos
   ·have h1 := K.P.p_np _ _ (rg _ (mm t ht τ hτ).1 (mm t ht τ hτ).2)
    have h2 := mul_nonneg (mul_nonneg ht.1 K.Bpos.le) (neg_nonneg.2 h1)
    linarith
   ·exact mul_nonneg (mul_nonneg ht.1 K.Bpos.le) (K.c1 (rg _ (mm t ht τ hτ).1 (mm t ht τ hτ).2)).1)
  ((((cT 0).mul (cb 0)).add ((cT 1).mul (cb 1))).add ((cT 2).mul (cb 2)))
  ((((ct.mul continuousOn_const).mul (cr K.P.lp.cont)).neg.mul ((((cT 0).mul (ca 0)).add ((cT 1).mul (ca 1))).add ((cT 2).mul (ca 2)))).add
   (((ct.mul continuousOn_const).mul (cr K.P.lc.cont)).mul ((((cT 0).mul (cd 0)).add ((cT 1).mul (cd 1))).add ((cT 2).mul (cd 2))).neg))
  (fun t ht => by
   have h0 := K.dz0 zero_le_one (le_refl (1:ℝ))
   have h1 := K.hb t ht.1 ht.2
   simp only [sub_self, mul_zero, h0.1, h0.2.2.2.1, h0.2.2.2.2]
   exact ⟨by linarith, Or.inl (by linarith)⟩)
  (x0 := 0) ⟨le_rfl, one_pos⟩ (fun τ hτ => by
   have h0 := K.dz0 zero_le_one (le_refl (1:ℝ))
   simp only [zero_mul, h0.1, h0.2.2.2.1, h0.2.2.2.2]
   norm_num)
 rcases ht0.lt_or_eq with h | h
 ·have := hp t ⟨ht0, ht⟩ (1 - y / t) ⟨by rw [sub_nonneg, div_le_one h]; exact hy, by linarith [div_nonneg hy0 h.le]⟩
  have e : t * (1 - (1 - y / t)) = y := by field_simp; ring
  simpa only [e] using this
 ·subst h
  have : y = 0 := le_antisymm hy hy0
  subst this
  nlinarith [sq_nonneg (b 0 1 0), sq_nonneg (b 1 1 0), sq_nonneg (b 2 1 0)]
lemma t {x y : ℝ} (hr : Rgn x y) : 0 ≤ cmb n3 b x y ∧ 0 ≤ cmb n3 a x y ∧ cmb n3 d x y ≤ 0 := by
 have s33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
 have hc := K.corner.1
 have := K.F.step3 K.P (fun x y hr => (K.c1 hr).1) K.P.lc K.hb1.ge (Or.inr K.P.c_pos) (γ := √3/2)
  (by rw [K.hb1]; linear_combination (1/4) * s33) (fun x h0 h1 => by rw [K.hb1]; exact hc x h0 h1) (fun y hy => ?_) x y hr
 ·simpa only [K.hb1] using this
 ·have h1 := hc 1 one_pos le_rfl
  simp only [K.hb1]
  rcases hy.2.lt_or_eq with h | h
  ·have hcont : Filter.Tendsto (fun t => b 0 1 t * b 0 1 y + b 1 1 t * b 1 1 y + b 2 1 t * b 2 1 y) (𝓝[<] 1)
     (𝓝 (b 0 1 1 * b 0 1 y + b 1 1 1 * b 1 1 y + b 2 1 1 * b 2 1 y)) := by
    have ct : ∀ k, Filter.Tendsto (fun t => b k 1 t) (𝓝[<] 1) (𝓝 (b k 1 1)) := by
     intro k
     refine ((K.F.sol k).tb.dy (rgn_pos one_pos le_rfl zero_le_one le_rfl)).continuousWithinAt.tendsto.mono_left ?_
     rw [nhdsWithin_le_iff]
     filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x hx using ⟨hx.1, hx.2.le⟩
    exact (((ct 0).mul_const _).add ((ct 1).mul_const _)).add ((ct 2).mul_const _)
   have := ge_of_tendsto hcont (b := 0) (by
    filter_upwards [Ioo_mem_nhdsLT h] with t ht
    exact K.base3 (hy.1.trans ht.1.le) ht.2 hy.1 ht.1.le)
   rw [h1.1, h1.2.1, h1.2.2] at this
   rw [cmb_n3]; linarith
  ·rw [h, cmb_n3, h1.1, h1.2.2]; nlinarith
lemma t_y1 {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : cmb n3 b x 1 = 1 ∧ cmb n3 a x 1 = 0 ∧ cmb n3 d x 1 = 0 := by
 have s33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
 have hc := K.corner.1 x h0 h1
 have e : cmb n3 b x 1 = 1 := by rw [cmb_n3, hc.1, hc.2.2]; linear_combination (1/4) * s33
 have z := K.F.sc_norm n3 (rgn_pos h0 h1 zero_le_one le_rfl)
 have z := sq_zero3 (a := cmb n3 a x 1) (b := cmb n3 b x 1) (d := cmb n3 d x 1)
   (by rw [z]; simp only [n3, Matrix.cons_val]; linear_combination (1/4) * s33) e
 exact ⟨e, z⟩
lemma dt_neg {x y : ℝ} (hr : Rgn x y) (hy : y < 1) : cmb n3 d x y < 0 := by
 have S := K.F.sc n3
 have s3 : 0 < √3 := by positivity
 rcases hr.1.lt_or_eq with h | h
 ·have rg : ∀ t ∈ Set.Icc 0 (1 - y), Rgn x (1 - t) := fun t ht => rgn_pos h hr.2.1 (by linarith [ht.2, hr.2.2.1]) (by linarith [ht.1])
  have h1 := K.t_y1 h hr.2.1
  have := pos_start (d := fun t => - cmb n3 d x (1 - t)) (b := fun t => cmb n3 b x (1 - t)) (k := fun t => B * c x (1 - t)) (y := 1 - y) (by linarith)
   (fun t ht => ((rev (S.td.dy (rg t ht))).neg.mono (ss01 le_rfl (by linarith [hr.2.2.1]))).congr_deriv (by ring))
   ((rev (S.tb.dy (rg 0 ⟨le_rfl, by linarith⟩))).continuousWithinAt.mono (ss01 le_rfl (by linarith [hr.2.2.1])))
   (by simp only [sub_zero, h1.1]; exact one_pos) (fun t ht => (K.t (rg t ht)).1)
   (fun t ht => mul_nonneg K.Bpos.le (K.c1 (rg t ht)).1)
   (fun t ht => mul_pos K.Bpos (K.P.c_pos _ _ (rg t ⟨ht.1.le, ht.2.le⟩)))
  simp only [sub_zero, sub_sub_cancel, h1.2.2] at this
  linarith
 ·subst h
  have e := K.F.side0 K.P hr.2.2.1 hy
  have := K.bz_pos hr hy
  rw [cmb_n3, e.2.2.1, e.2.2.2.2.2.2]
  nlinarith
end NF
end
noncomputable section
open Topology Finset
lemma inj_core {H L : ℝ → ℝ → ℝ} {S : ℝ → ℝ → Prop} (hS : ∀ x y x' y', S x y → S x' y' → y ≤ y' → S x' y)
  (H1 : ∀ x y y', S x y → S x y' → y < y' → H x y < H x y') (H2 : ∀ x x' y, S x y → S x' y → x ≤ x' → H x' y ≤ H x y)
  (L1 : ∀ x x' y, S x y → S x' y → x < x' → L x y < L x' y) (L2 : ∀ x y y', S x y → S x y' → y ≤ y' → L x y ≤ L x y')
  {x y x' y' : ℝ} (h : S x y) (h' : S x' y') (e1 : H x y = H x' y') (e2 : L x y = L x' y') : x = x' ∧ y = y' := by
 have key : ∀ x y x' y', S x y → S x' y' → y ≤ y' → H x y = H x' y' → L x y = L x' y' → x = x' ∧ y = y' := by
  intro x y x' y' h h' hy e1 e2
  have hm := hS x y x' y' h h' hy
  rcases hy.lt_or_eq with hy | hy
  ·exfalso
   rcases le_or_gt x' x with hx | hx
   ·have := H2 x' x y hm h hx
    have := H1 x' y y' hm h' hy
    linarith
   ·have := L1 x x' y h hm hx
    have := L2 x' y y' hm h' hy.le
    linarith
  ·subst hy
   refine ⟨?_, rfl⟩
   rcases lt_trichotomy x x' with hx | hx | hx
   ·have := L1 x x' y h h' hx; linarith
   ·exact hx
   ·have := L1 x' x y h' h hx; linarith
 rcases le_total y y' with hy | hy
 ·exact key x y x' y' h h' hy e1 e2
 ·have := key x' y' x y h' h hy e1.symm e2.symm
  exact ⟨this.1.symm, this.2.symm⟩
lemma ge_y1 {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) {r : ℝ} (H : ∀ y, 0 ≤ y → y < 1 → r ≤ f x y) :
  r ≤ f x 1 := by
 have hc := (h.dy (rgn_pos x0 x1 zero_le_one le_rfl)).continuousWithinAt
 have h2 : Filter.Tendsto (fun y => f x y) (𝓝[<] 1) (𝓝 (f x 1)) := by
  refine hc.tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with y hy using ⟨hy.1, hy.2.le⟩
 refine ge_of_tendsto h2 ?_
 filter_upwards [Ico_mem_nhdsLT zero_lt_one] with y hy using H y hy.1 hy.2
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ}
namespace NF
variable (K : NF B c s p q Th I Ix a b d g)
include K
lemma Hy {x y y' : ℝ} (hr : Rgn x y) (hr' : Rgn x y') (h : y < y') : d 1 x y < d 1 x y' :=
 smono1 h (fun t ht => ((K.F.sol 1).td.dy (hr'.down (hr.2.2.1.trans ht.1) ht.2)).mono (ss01 hr.2.2.1 hr'.2.2.2.1))
  (fun t ht => by
   have r := hr'.down (hr.2.2.1.trans ht.1.le) ht.2.le
   exact mul_pos K.Bpos (mul_pos (K.P.c_pos _ _ r) (K.bz_pos r (ht.2.trans_le hr'.2.2.2.1))))
lemma Hx {x x' y : ℝ} (hr : Rgn x y) (hr' : Rgn x' y) (h : x ≤ x') : d 1 x' y ≤ d 1 x y := by
 have := mono1 (f := fun x => - d 1 x y) (f' := fun x => -(s x y * a 1 x y)) h
  (fun t ht => ((K.F.sol 1).td.dx (hr.right ht.1 (ht.2.trans hr'.2.1))).neg.mono (ss01 hr.1 hr'.2.1))
  (fun t ht => by
   have r := hr.right ht.1 (ht.2.trans hr'.2.1)
   have := mul_nonneg (K.s1 r).1 (neg_nonneg.2 (K.z r).2.1)
   linarith)
 linarith
lemma a1_neg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : a 1 x 1 < 0 := by
 have hh : x / 2 < x := by linarith
 have rg : ∀ t ∈ Set.Icc (x/2) x, Rgn t 1 := fun t ht => rgn_pos (by linarith [ht.1]) (ht.2.trans h1) zero_le_one le_rfl
 have := smono1 (f := fun x => - a 1 x 1) (f' := fun x => (q x 1 * b 1 x 1 + s x 1 * d 1 x 1)) hh
  (fun t ht => (((K.F.sol 1).ta.dx (rg t ht)).neg.mono (ss01 (by linarith) h1)).congr_deriv (by ring))
  (fun t ht => by
   have r := rg t ⟨ht.1.le, ht.2.le⟩
   rw [K.P.q_one t (by linarith [ht.1]) (by linarith [ht.2]), zero_mul, zero_add]
   exact mul_pos (K.P.s_pos _ _ r (by linarith [ht.2])) (K.dz_pos r one_pos))
 have h2 := (K.z (rg (x/2) ⟨le_rfl, hh.le⟩)).2.1
 linarith
lemma Hx1 {x x' : ℝ} (h0 : 0 < x) (h : x < x') (h1 : x' ≤ 1) : d 1 x' 1 < d 1 x 1 := by
 have rg : ∀ t ∈ Set.Icc x x', Rgn t 1 := fun t ht => rgn_pos (by linarith [ht.1]) (ht.2.trans h1) zero_le_one le_rfl
 have := smono1 (f := fun x => - d 1 x 1) (f' := fun x => -(s x 1 * a 1 x 1)) h
  (fun t ht => ((K.F.sol 1).td.dx (rg t ht)).neg.mono (ss01 h0.le h1))
  (fun t ht => by
   have := mul_pos (K.P.s_pos _ _ (rg t ⟨ht.1.le, ht.2.le⟩) (by linarith [ht.2])) (neg_pos.2 (K.a1_neg (x := t) (by linarith [ht.1]) (by linarith [ht.2])))
   linarith)
 linarith
lemma Lx {x y : ℝ} (hr : Rgn x y) (hy : y < 1) :
  HasDerivWithinAt (fun x => d 0 x y / (- cmb n3 d x y)) (s x y * (√3/2 * b 1 x y) / (- cmb n3 d x y)^2) (Set.Icc 0 1) x := by
 have hd := K.dt_neg hr hy
 have R := K.F.rot hr
 have hT : HasDerivWithinAt (fun x => - cmb n3 d x y) (-(s x y * cmb n3 a x y)) (Set.Icc 0 1) x := ((K.F.sc n3).td.dx hr).neg
 have hne : - cmb n3 d x y ≠ 0 := by linarith
 refine (((K.F.sol 0).td.dx hr).div hT hne).congr_deriv ?_
 congr 1
 rw [← R.cb1, cmb_n3, cmb_n3]; ring
lemma Ly {x y : ℝ} (hr : Rgn x y) (hy : y < 1) :
  HasDerivWithinAt (fun y => d 0 x y / (- cmb n3 d x y)) (B * (c x y * (√3/2 * (- a 1 x y))) / (- cmb n3 d x y)^2) (Set.Icc 0 1) y := by
 have hd := K.dt_neg hr hy
 have R := K.F.rot hr
 have hT : HasDerivWithinAt (fun y => - cmb n3 d x y) (-(B * (c x y * cmb n3 b x y))) (Set.Icc 0 1) y := ((K.F.sc n3).td.dy hr).neg
 have hne : - cmb n3 d x y ≠ 0 := by linarith
 refine (((K.F.sol 0).td.dy hr).div hT hne).congr_deriv ?_
 congr 1
 rw [← R.ca1, cmb_n3, cmb_n3]; ring
lemma L1 {x x' y : ℝ} (hr : Rgn x y) (hy : y < 1) (h : x < x') (h1 : x' ≤ 1) :
  d 0 x y / (- cmb n3 d x y) < d 0 x' y / (- cmb n3 d x' y) := by
 have s3 : 0 < √3 := by positivity
 refine smono1 (f := fun x => d 0 x y / (- cmb n3 d x y)) h (fun t ht => (K.Lx (hr.right ht.1 (ht.2.trans h1)) hy).mono (ss01 hr.1 h1)) (fun t ht => ?_)
 have r := hr.right ht.1.le (ht.2.le.trans h1)
 have h2 := K.dt_neg r hy
 have h3 := K.bz_pos r hy
 have h4 := K.P.s_pos _ _ r (by linarith [ht.2])
 have h5 : 0 < - cmb n3 d t y := by linarith
 positivity
lemma L2 {x y y' : ℝ} (hr : Rgn x y) (h : y ≤ y') (h1 : y' < 1) :
  d 0 x y / (- cmb n3 d x y) ≤ d 0 x y' / (- cmb n3 d x y') := by
 have s3 : 0 < √3 := by positivity
 have rg : ∀ t ∈ Set.Icc y y', Rgn x t := fun t ht => rgn_lt hr.1 hr.2.1 (hr.2.2.1.trans ht.1) (by linarith [ht.2])
 refine mono1 (f := fun y => d 0 x y / (- cmb n3 d x y)) h (fun t ht => (K.Ly (rg t ht) (by linarith [ht.2])).mono (ss01 hr.2.2.1 h1.le)) (fun t ht => ?_)
 have r := rg t ht
 have h2 := K.dt_neg r (by linarith [ht.2])
 have h3 : 0 ≤ - a 1 x t := neg_nonneg.2 (K.z r).2.1
 have h4 := (K.P.c_pos _ _ r)
 have h5 : 0 < - cmb n3 d x t := by linarith
 have := K.Bpos
 positivity
lemma d0_nn {x y : ℝ} (hr : Rgn x y) : 0 ≤ d 0 x y := by
 have key : ∀ x y, Rgn x y → y < 1 → 0 ≤ d 0 x y := by
  intro x y hr hy
  have h5 := K.dt_neg hr hy
  have r0 := rgn_0y hr.2.2.1 hy
  have e := (K.F.side0 K.P hr.2.2.1 hy).2.2.1
  have : 0 ≤ d 0 x y / (- cmb n3 d x y) := by
   rcases hr.1.lt_or_eq with h | h
   ·have := K.L1 r0 hy h hr.2.1
    rw [e, zero_div] at this
    exact this.le
   ·rw [← h, e, zero_div]
  by_contra hh
  push Not at hh
  have := div_neg_of_neg_of_pos hh (by linarith : 0 < - cmb n3 d x y)
  linarith
 rcases hr.2.2.2.1.lt_or_eq with h | h
 ·exact key x y hr h
 ·subst h
  have x0 : 0 < x := by rcases hr.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
  exact ge_y1 (K.F.sol 0).td x0 hr.2.1 (fun y y0 y1 => key x y (rgn_pos x0 hr.2.1 y0 y1.le) y1)
theorem inj {x y x' y' : ℝ} (hr : Rgn x y) (hr' : Rgn x' y') (e0 : d 0 x y = d 0 x' y') (e1 : d 1 x y = d 1 x' y')
  (e2 : d 2 x y = d 2 x' y') : x = x' ∧ y = y' := by
 have eT : cmb n3 d x y = cmb n3 d x' y' := by rw [cmb_n3, cmb_n3, e0, e2]
 have px : ∀ {x : ℝ}, Rgn x 1 → 0 < x := fun h => by rcases h.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
 rcases hr.2.2.2.1.lt_or_eq with h | h
 ·rcases hr'.2.2.2.1.lt_or_eq with h' | h'
  ·exact inj_core (H := d 1) (L := fun x y => d 0 x y / (- cmb n3 d x y)) (S := fun x y => Rgn x y ∧ y < 1)
    (fun x y x' y' h h' hy => ⟨h'.1.down h.1.2.2.1 hy, h.2⟩)
    (fun x y y' h h' hy => K.Hy h.1 h'.1 hy) (fun x x' y h h' hy => K.Hx h.1 h'.1 hy)
    (fun x x' y h h' hx => K.L1 h.1 h.2 hx h'.1.2.1) (fun x y y' h h' hy => K.L2 h.1 hy h'.2)
    ⟨hr, h⟩ ⟨hr', h'⟩ e1 (by simp only [e0, eT])
  ·subst h'
   have := K.dt_neg hr h
   rw [eT, (K.t_y1 (px hr') hr'.2.1).2.2] at this
   exact absurd this (lt_irrefl _)
 ·subst h
  rcases hr'.2.2.2.1.lt_or_eq with h' | h'
  ·have := K.dt_neg hr' h'
   rw [← eT, (K.t_y1 (px hr) hr.2.1).2.2] at this
   exact absurd this (lt_irrefl _)
  ·subst h'
   refine ⟨?_, rfl⟩
   rcases lt_trichotomy x x' with hx | hx | hx
   ·have := K.Hx1 (px hr) hx hr'.2.1; linarith
   ·exact hx
   ·have := K.Hx1 (px hr') hx hr.2.1; linarith
lemma ne_corner {x y : ℝ} (hr : Rgn x y) (e0 : d 0 x y = 0) (e1 : d 1 x y = 1) (e2 : d 2 x y = 0) : False := by
 rcases hr.2.2.2.1.lt_or_eq with h | h
 ·have := K.dt_neg hr h
  rw [cmb_n3, e0, e2] at this
  norm_num at this
 ·subst h
  have x0 : 0 < x := by rcases hr.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
  have h1 := K.Hx1 (x := x / 2) (x' := x) (by linarith) (by linarith) hr.2.1
  have h2 := (K.F.rot (rgn_pos (x := x / 2) (y := 1) (by linarith) (by linarith [hr.2.1]) zero_le_one le_rfl)).r11
  nlinarith [sq_nonneg (a 1 (x/2) 1), sq_nonneg (b 1 (x/2) 1)]
end NF
abbrev QQ : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
open Classical in
def ext (f : ℝ → ℝ → ℝ) (L : ℝ) (x y : ℝ) : ℝ := if x = 0 ∧ y = 1 then L else f x y
lemma ext_rgn {f : ℝ → ℝ → ℝ} {L x y : ℝ} (hr : Rgn x y) : ext f L x y = f x y := by
 rw [ext, if_neg]
 rintro ⟨h1, h2⟩
 rcases hr.2.2.2.2 with h | h <;> linarith
lemma ext_corner {f : ℝ → ℝ → ℝ} {L : ℝ} : ext f L 0 1 = L := by rw [ext, if_pos ⟨rfl, rfl⟩]
lemma qq_cases {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Rgn x y ∨ (x = 0 ∧ y = 1) := by
 rcases hx0.lt_or_eq with h | h
 ·exact Or.inl (rgn_pos h hx1 hy0 hy1)
 ·rcases hy1.lt_or_eq with h' | h'
  ·exact Or.inl (rgn_lt hx0 hx1 hy0 h')
  ·exact Or.inr ⟨h.symm, h'⟩
lemma ext_cont {f : ℝ → ℝ → ℝ} {L C : ℝ} (h : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2}) (hC : 0 < C)
  (hL : ∀ x y, Rgn x y → |f x y - L| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ)) :
  ContinuousOn (fun z : ℝ × ℝ => ext f L z.1 z.2) QQ := by
 rintro ⟨x, y⟩ ⟨hx, hy⟩
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with hr | ⟨rfl, rfl⟩
 ·have h1 : ContinuousWithinAt (fun z : ℝ × ℝ => f z.1 z.2) QQ (x, y) := by
   refine (h (x, y) hr).mono_of_mem_nhdsWithin ?_
   have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝[QQ] (x, y), dist z (x, y) < max x (1 - y) / 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2 ⟨_, half_pos hr.pos, fun _ h => h⟩)
   filter_upwards [e1, self_mem_nhdsWithin] with z hz hz2
   rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
   exact (near_reg hr hz2.1.1 hz2.1.2 hz2.2.1 hz2.2.2 hz.1 hz.2).rgn (half_pos hr.pos)
  refine h1.congr_of_eventuallyEq ?_ (ext_rgn hr)
  have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝[QQ] (x, y), dist z (x, y) < max x (1 - y) / 2 :=
   Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2 ⟨_, half_pos hr.pos, fun _ h => h⟩)
  filter_upwards [e1, self_mem_nhdsWithin] with z hz hz2
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
  exact ext_rgn ((near_reg hr hz2.1.1 hz2.1.2 hz2.2.1 hz2.2.2 hz.1 hz.2).rgn (half_pos hr.pos))
 ·rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun z : ℝ × ℝ => C * (max z.1 (1 - z.2)) ^ (1/10 : ℝ)) :=
   continuous_const.mul ((by fun_prop : Continuous fun z : ℝ × ℝ => max z.1 (1 - z.2)).rpow_const (fun x => Or.inr (by norm_num)))
  have key := (hc.tendsto (0, 1)).mono_left (nhdsWithin_le_nhds (s := QQ))
  simp only [sub_self, max_self] at key
  rw [Real.zero_rpow (by norm_num), mul_zero] at key
  refine squeeze_zero' (Filter.Eventually.of_forall fun z => dist_nonneg) ?_ key
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [ext_corner, Real.dist_eq]
  rcases qq_cases hz.1.1 hz.1.2 hz.2.1 hz.2.2 with hr | ⟨h1, h2⟩
  ·rw [ext_rgn hr]; exact hL _ _ hr
  ·rw [h1, h2, ext_corner, sub_self, abs_zero, sub_self, max_self, Real.zero_rpow (by norm_num), mul_zero]
end
noncomputable section
open Topology Finset
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ}
structure DF (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ) : Prop where
 P : Pk B c s p q Th I Ix
 F : Fr B c s p q a b d g
theorem Pk.exists_DF (P : Pk B c s p q Th I Ix) : ∃ (a b d g : Fin 3 → ℝ → ℝ → ℝ), DF B c s p q Th I Ix a b d g := by
 obtain ⟨a0, b0, d0, g0, S0, i1, i2, i3, i4⟩ := P.frD 1 0 0
 obtain ⟨a1, b1, d1, g1, S1, h1, h2, h3, h4⟩ := P.frD 0 1 0
 obtain ⟨a2, b2, d2, g2, S2, j1, j2, j3, j4⟩ := P.frD 0 0 1
 refine ⟨![a0, a1, a2], ![b0, b1, b2], ![d0, d1, d2], ![g0, g1, g2], P,
  ⟨fun k => ?_, i1, h1, j1, i2, h2, j2, i3, h3, j3⟩⟩
 fin_cases k
 ·exact S0
 ·exact S1
 ·exact S2
lemma Pk.th1 (P : Pk B c s p q Th I Ix) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ Th 1 y ∧ Th 1 y ≤ Real.pi / 4 := by
 have rg : ∀ y, 0 ≤ y → y ≤ 1 → Rgn 1 y := fun y h0 h1 => rgn_pos one_pos le_rfl h0 h1
 have hB : 0 < B := lt_of_lt_of_le one_pos P.hB
 constructor
 ·rw [← P.Tx0 1 zero_le_one le_rfl]
  exact mono1 (f := fun y => Th 1 y) h0 (fun t ht => (P.tT.dy (rg t ht.1 (ht.2.trans h1))).mono (ss01 le_rfl h1))
   (fun t ht => by
    have := mul_nonneg hB.le (neg_nonneg.2 (P.p_np _ _ (rg t ht.1 (ht.2.trans h1)))); linarith)
 ·rw [← P.T11]
  exact mono1 (f := fun y => Th 1 y) h1 (fun t ht => (P.tT.dy (rg t (h0.trans ht.1) ht.2)).mono (ss01 h0 le_rfl))
   (fun t ht => by
    have := mul_nonneg hB.le (neg_nonneg.2 (P.p_np _ _ (rg t (h0.trans ht.1) ht.2))); linarith)
lemma Pk.turn (P : Pk B c s p q Th I Ix) {a b d g : ℝ → ℝ → ℝ} (S : Sol B c s p q a b d g) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
  a 1 y = a 1 0 * Real.cos (Th 1 y) - b 1 0 * Real.sin (Th 1 y) ∧ b 1 y = b 1 0 * Real.cos (Th 1 y) + a 1 0 * Real.sin (Th 1 y) ∧
  d 1 y = d 1 0 := by
 have rg : ∀ t ∈ Set.Icc 0 y, Rgn 1 t := fun y hy => rgn_pos one_pos le_rfl hy.1 (hy.2.trans h1)
 have s0 : ∀ t ∈ Set.Icc 0 y, s 1 t = 0 := fun t ht => P.s_side t ht.1 (ht.2.trans h1)
 have e1 := const1 (f := fun y => a 1 y * Real.cos (Th 1 y) + b 1 y * Real.sin (Th 1 y)) h0
  (fun t ht => ((((S.ta.dy (rg t ht)).mul (P.tT.dy (rg t ht)).cos).add ((S.tb.dy (rg t ht)).mul (P.tT.dy (rg t ht)).sin)).mono (ss01 le_rfl h1)).congr_deriv
   (by rw [s0 t ht]; ring))
 have e2 := const1 (f := fun y => b 1 y * Real.cos (Th 1 y) - a 1 y * Real.sin (Th 1 y)) h0
  (fun t ht => ((((S.tb.dy (rg t ht)).mul (P.tT.dy (rg t ht)).cos).sub ((S.ta.dy (rg t ht)).mul (P.tT.dy (rg t ht)).sin)).mono (ss01 le_rfl h1)).congr_deriv
   (by rw [s0 t ht]; ring))
 have e3 := const1 (f := fun y => d 1 y) h0
  (fun t ht => ((S.td.dy (rg t ht)).mono (ss01 le_rfl h1)).congr_deriv (by rw [s0 t ht]; ring))
 rw [P.Tx0 1 zero_le_one le_rfl, Real.cos_zero, Real.sin_zero] at e1 e2
 have cs := Real.sin_sq_add_cos_sq (Th 1 y)
 refine ⟨?_, ?_, e3⟩
 ·linear_combination Real.cos (Th 1 y) * e1 - Real.sin (Th 1 y) * e2 - a 1 y * cs
 ·linear_combination Real.sin (Th 1 y) * e1 + Real.cos (Th 1 y) * e2 - b 1 y * cs
abbrev nD : Fin 3 → ℝ := ![1/2, √2/2, -(1/2)]
lemma cmb_nD (a : Fin 3 → ℝ → ℝ → ℝ) (x y : ℝ) : cmb nD a x y = 1/2 * a 0 x y + √2/2 * a 1 x y - 1/2 * a 2 x y := by
 simp only [cmb, nD, Matrix.cons_val]; ring
lemma s22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s2p : 0 < √2 := by positivity
namespace DF
variable (K : DF B c s p q Th I Ix a b d g)
include K
lemma Bpos : 0 < B := lt_of_lt_of_le one_pos K.P.hB
lemma s1 {x y : ℝ} (hr : Rgn x y) : 0 ≤ s x y ∧ s x y ≤ c x y := ⟨K.P.s_nn _ _ hr, K.P.s_le _ _ hr⟩
lemma c1 {x y : ℝ} (hr : Rgn x y) : 0 ≤ c x y ∧ c x y ≤ c x y := ⟨(K.P.c_pos _ _ hr).le, le_rfl⟩
lemma dz0 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : b 1 x 0 = 1 ∧ a 1 x 0 = 0 ∧ d 1 x 0 = 0 ∧ b 0 x 0 = 0 ∧ b 2 x 0 = 0 := by
 have e := ((K.F.sol 1).side_y0 K.P.q_zero h0 h1).trans K.F.b10
 have z := sq_zero3 (a := a 1 x 0) (b := b 1 x 0) (d := d 1 x 0) (by linear_combination (K.F.rot (rgn_x0 h0 h1)).r11) e
 exact ⟨e, z.1, z.2, ((K.F.sol 0).side_y0 K.P.q_zero h0 h1).trans K.F.b00, ((K.F.sol 2).side_y0 K.P.q_zero h0 h1).trans K.F.b20⟩
lemma b11 : b 1 1 1 = √2/2 := by
 have h0 := K.dz0 zero_le_one (le_refl (1:ℝ))
 have := (K.P.turn (K.F.sol 1) zero_le_one le_rfl).2.1
 rw [h0.1, h0.2.1, K.P.T11, Real.cos_pi_div_four] at this
 linarith
lemma z {x y : ℝ} (hr : Rgn x y) : √2/2 ≤ b 1 x y ∧ a 1 x y ≤ 0 ∧ 0 ≤ d 1 x y := by
 have hp := s2p
 have := K.F.step1 K.P (fun x y hr => (K.s1 hr).1) K.P.ls (by rw [K.b11]; positivity) (Or.inl (by rw [K.b11]; positivity)) (fun y hy => by
  have h0 := K.dz0 zero_le_one (le_refl (1:ℝ))
  have := (K.P.turn (K.F.sol 1) hy.1 hy.2).2.1
  rw [h0.1, h0.2.1] at this
  have h2 := K.P.th1 hy.1 hy.2
  have h3 := Real.cos_nonneg_of_mem_Icc (x := Th 1 y) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith) x y hr
 rwa [K.b11] at this
lemma corner : (∀ x, 0 < x → x ≤ 1 → b 0 x 1 = 1/2 ∧ b 1 x 1 = √2/2 ∧ b 2 x 1 = - (1/2)) ∧
   ∃ (C : ℝ), 0 < C ∧ ∀ x y, Rgn x y →
    |d 0 x y - 0| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |d 1 x y - 1/√3| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) ∧
    |d 2 x y - √2/√3| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) := by
 obtain ⟨γ, h0, h1, h2, h3, h4, h5, Lg, C, hC, H⟩ := K.F.step2 K.P (fun x y hr => K.c1 hr) (fun x y hr => K.s1 hr)
  (fun y y0 y1 => (K.z (rgn_0y y0 y1)).2.2)
 rw [K.b11] at h1 h2 h4
 have hγ : γ = 1/2 := by
  have : (γ - 1/2) * (γ + 1/2) = 0 := by linear_combination h1 - (1/4) * s22
  rcases mul_eq_zero.1 this with h | h
  ·linarith
  ·linarith
 subst hγ
 refine ⟨h2, C, hC, fun x y hr => ?_⟩
 have := H x y hr
 rw [K.b11, show 2 * (1/2 : ℝ) = 1 by norm_num, show 2 * (√2/2) = √2 by ring] at this
 exact ⟨this.1, this.2.1, this.2.2.1⟩
lemma t {x y : ℝ} (hr : Rgn x y) : 0 ≤ cmb nD b x y ∧ 0 ≤ cmb nD a x y ∧ cmb nD d x y ≤ 0 := by
 have hp := s2p
 have hs := s22
 have hc := K.corner.1
 have := K.F.step3 K.P (fun x y hr => (K.s1 hr).1) K.P.ls (by rw [K.b11]; positivity) (Or.inl (by rw [K.b11]; positivity)) (γ := 1/2)
  (by rw [K.b11]; linear_combination (1/4) * s22) (fun x h0 h1 => by rw [K.b11]; exact hc x h0 h1) (fun y hy => ?_) x y hr
 ·simp only [K.b11] at this
  exact ⟨by linarith [this.1], this.2⟩
 ·have h1 := hc 1 one_pos le_rfl
  simp only [K.b11]
  have r1 := rgn_pos one_pos le_rfl zero_le_one (le_refl (1:ℝ))
  have e : cmb nD b 1 1 = 1 := by rw [cmb_nD, h1.1, h1.2.1, h1.2.2]; linear_combination (1/4) * s22
  have z := K.F.sc_norm nD r1
  have z := sq_zero3 (a := cmb nD a 1 1) (b := cmb nD b 1 1) (d := cmb nD d 1 1)
   (by rw [z]; simp only [nD, Matrix.cons_val]; linear_combination (1/4) * s22) e
  have t1 := K.P.turn (K.F.sc nD) zero_le_one le_rfl
  have t2 := (K.P.turn (K.F.sc nD) hy.1 hy.2).2.1
  rw [K.P.T11, Real.cos_pi_div_four, Real.sin_pi_div_four, z.1, e] at t1
  have e1 : cmb nD a 1 0 = √2/2 := by linear_combination (√2/2) * (-t1.1) - (√2/2) * t1.2.1 - (1/2 * cmb nD a 1 0) * s22
  have e2 : cmb nD b 1 0 = √2/2 := by linear_combination (√2/2) * t1.1 - (√2/2) * t1.2.1 - (1/2 * cmb nD b 1 0) * s22
  rw [e1, e2] at t2
  change 0 ≤ cmb nD b 1 y
  rw [t2]
  have h2 := K.P.th1 hy.1 hy.2
  have h3 := Real.cos_nonneg_of_mem_Icc (x := Th 1 y) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Th 1 y) h2.1 (by linarith [Real.pi_pos])
  positivity
lemma a0_side {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1/2 ≤ a 0 1 y := by
 have hp := s2p
 have hs := s22
 have hc := (K.corner.1 1 one_pos le_rfl).1
 have z0 := K.dz0 zero_le_one (le_refl (1:ℝ))
 have t1 := (K.P.turn (K.F.sol 0) zero_le_one le_rfl).2.1
 have t2 := (K.P.turn (K.F.sol 0) h0 h1).1
 rw [hc, z0.2.2.2.1, K.P.T11, Real.sin_pi_div_four] at t1
 have e : a 0 1 0 = √2/2 := by linear_combination (-√2) * t1 - (1/2 * a 0 1 0) * s22
 rw [e, z0.2.2.2.1] at t2
 have h2 := K.P.th1 h0 h1
 have h3 : √2/2 ≤ Real.cos (Th 1 y) := by
  rw [← Real.cos_pi_div_four]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h2.1 (by linarith [Real.pi_pos]) h2.2
 rw [t2]
 nlinarith
lemma base0 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ a 0 x 0 := by
 have rg : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ τ ∈ Set.Icc (0:ℝ) 1, 0 ≤ t * τ ∧ t * τ ≤ 1 := fun t ht τ hτ => ⟨mul_nonneg ht.1 hτ.1, mul_le_one₀ ht.2 hτ.1 hτ.2⟩
 have hc : ContinuousOn (fun z : ℝ × ℝ => a 0 (z.1 * z.2) 0) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  refine (K.F.sol 0).ta.cont.comp (f := fun z : ℝ × ℝ => (z.1 * z.2, (0:ℝ))) (by fun_prop) (fun z hz => ?_)
  have := rg z.1 hz.1 z.2 hz.2
  exact rgn_x0 this.1 this.2
 have main : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ τ ∈ Set.Icc (0:ℝ) 1, 0 ≤ a 0 (t * τ) 0) → ∀ τ ∈ Set.Icc (0:ℝ) 1, 0 < a 0 (t * τ) 0 := by
  intro t ht H τ hτ
  have h2 := rg t ht τ hτ
  have hx : ∀ x ∈ Set.Icc 0 (t * τ), 0 ≤ a 0 x 0 := by
   intro x hx
   rcases ht.1.lt_or_eq with h | h
   ·have hxt : x ≤ t := hx.2.trans (mul_le_of_le_one_right ht.1 hτ.2)
    have := H (x / t) ⟨div_nonneg hx.1 h.le, (div_le_one h).2 hxt⟩
    rwa [mul_div_cancel₀ _ h.ne'] at this
   ·rw [← h, zero_mul] at hx
    have : x = 0 := le_antisymm hx.2 hx.1
    rw [this, K.F.a00]; exact zero_le_one
  have dm : d 0 0 0 ≤ d 0 (t * τ) 0 := mono1 (f := fun x => d 0 x 0) h2.1
   (fun z hz => ((K.F.sol 0).td.dx (rgn_x0 hz.1 (hz.2.trans h2.2))).mono (ss01 le_rfl h2.2))
   (fun z hz => mul_nonneg (K.c1 (rgn_x0 hz.1 (hz.2.trans h2.2))).1 (hx z hz))
  rw [K.F.d00] at dm
  have r := rgn_x0 h2.1 h2.2
  have R := K.F.rot r
  have z0 := K.dz0 h2.1 h2.2
  have hT := (K.t r).2.2
  have e1 := R.ca0
  have e2 := R.r00
  rw [z0.1, z0.2.2.1] at e1
  rw [z0.2.2.2.1] at e2
  rw [cmb_nD, z0.2.2.1] at hT
  have h3 : d 0 (t * τ) 0 ≤ a 0 (t * τ) 0 := by linarith
  rcases (dm.trans h3).lt_or_eq with h | h
  ·exact h
  ·rw [← h] at h3 e2
   nlinarith
 have := clopen2 (J := Set.Icc (0:ℝ) 1) isPreconnected_Icc (φ := fun t τ => a 0 (t * τ) 0) (ψ := fun t τ => a 0 (t * τ) 0) hc hc
  (fun t ht H τ hτ => (H τ hτ).le) main (t0 := 0) ⟨le_rfl, zero_le_one⟩ (fun τ hτ => by
   simp only [zero_mul]; rw [K.F.a00]; exact zero_le_one) x ⟨h0, h1⟩ 1 ⟨zero_le_one, le_rfl⟩
 simpa using this
lemma w {x y : ℝ} (hr : Rgn x y) : 1/2 ≤ a 0 x y ∧ 0 ≤ b 0 x y ∧ 0 ≤ d 0 x y := by
 have cn : ∀ y ∈ Set.Ico (0:ℝ) 1, Cn (fun x => b 0 x y) (fun x => a 0 x y) (fun x => d 0 x y) (fun x => q x y) (fun x => c x y) := by
  intro y hy
  have rg : ∀ t ∈ Set.Icc (0:ℝ) 1, Rgn t y := fun t ht => rgn_lt ht.1 ht.2 hy.1 hy.2
  have z := K.F.side0 K.P hy.1 hy.2
  refine ⟨fun t ht => (K.F.sol 0).tb.dx (rg t ht), fun t ht => ((K.F.sol 0).ta.dx (rg t ht)).congr_deriv (by ring),
   fun t ht => (K.F.sol 0).td.dx (rg t ht), z.2.1, z.2.2.1, by rw [z.1]; exact one_pos, fun t ht => K.P.q_nn _ _ (rg t ht), fun t ht => (K.c1 (rg t ht)).1⟩
 have cr : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) {z | Rgn z.1 z.2} →
   ContinuousOn (fun z : ℝ × ℝ => f z.2 z.1) (Set.Ico (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  intro f hf
  refine hf.comp (f := fun z : ℝ × ℝ => (z.2, z.1)) (by fun_prop) (fun z hz => ?_)
  exact rgn_lt hz.2.1 hz.2.2 hz.1.1 hz.1.2
 have hp := Cn.param (J := Set.Ico 0 1) isPreconnected_Ico cn (cr (K.F.sol 0).ta.cont)
  (((cr K.P.lq.cont).mul (cr (K.F.sol 0).tb.cont)).add ((cr K.P.lc.cont).mul (cr (K.F.sol 0).td.cont)))
  (fun y hy => by
   have := K.a0_side hy.1 hy.2.le
   exact ⟨by linarith, Or.inl (by linarith)⟩)
  (x0 := 0) ⟨le_rfl, one_pos⟩ (fun x hx => K.base0 hx.1 hx.2)
 have key : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y < 1 → 1/2 ≤ a 0 x y ∧ 0 ≤ b 0 x y ∧ 0 ≤ d 0 x y := by
  intro x y x0 x1 y0 y1
  have h1 := (cn y ⟨y0, y1⟩).anti (hp y ⟨y0, y1⟩) x0 x1 le_rfl
  have h2 := (cn y ⟨y0, y1⟩).signs (hp y ⟨y0, y1⟩) ⟨x0, x1⟩
  exact ⟨(K.a0_side y0 y1.le).trans h1, h2.1, h2.2⟩
 rcases hr.2.2.2.1.lt_or_eq with h | h
 ·exact key x y hr.1 hr.2.1 hr.2.2.1 h
 ·subst h
  have x0 : 0 < x := by rcases hr.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
  exact ⟨ge_y1 (K.F.sol 0).ta x0 hr.2.1 (fun y y0 y1 => (key x y x0.le hr.2.1 y0 y1).1),
   ge_y1 (K.F.sol 0).tb x0 hr.2.1 (fun y y0 y1 => (key x y x0.le hr.2.1 y0 y1).2.1),
   ge_y1 (K.F.sol 0).td x0 hr.2.1 (fun y y0 y1 => (key x y x0.le hr.2.1 y0 y1).2.2)⟩
lemma d2_pos {x y : ℝ} (hr : Rgn x y) : 0 < d 2 x y := by
 have hp := s2p
 have h1 := (K.t hr).2.2
 have h2 := (K.w hr).2.2
 have h3 := (K.z hr).2.2
 rw [cmb_nD] at h1
 have h4 : 0 ≤ √2/2 * d 1 x y := by positivity
 have h5 : 0 ≤ d 2 x y := by linarith
 rcases h5.lt_or_eq with h | h
 ·exact h
 ·have e0 : d 0 x y = 0 := by linarith
  have e1 : √2/2 * d 1 x y = 0 := by linarith
  have e1 : d 1 x y = 0 := by rcases mul_eq_zero.1 e1 with h | h; exacts [by linarith, h]
  have := (K.F.rot hr).cdd
  rw [e0, e1, ← h] at this
  norm_num at this
lemma Hy {x y y' : ℝ} (hr : Rgn x y) (hr' : Rgn x y') (hx : x < 1) (h : y < y') : d 1 x y < d 1 x y' :=
 smono1 h (fun t ht => ((K.F.sol 1).td.dy (hr'.down (hr.2.2.1.trans ht.1) ht.2)).mono (ss01 hr.2.2.1 hr'.2.2.2.1))
  (fun t ht => by
   have r := hr'.down (hr.2.2.1.trans ht.1.le) ht.2.le
   exact mul_pos K.Bpos (mul_pos (K.P.s_pos _ _ r hx) (by have := (K.z r).1; have := s2p; linarith)))
lemma Hx {x x' y : ℝ} (hr : Rgn x y) (hr' : Rgn x' y) (h : x ≤ x') : d 1 x' y ≤ d 1 x y := by
 have := mono1 (f := fun x => - d 1 x y) (f' := fun x => -(c x y * a 1 x y)) h
  (fun t ht => ((K.F.sol 1).td.dx (hr.right ht.1 (ht.2.trans hr'.2.1))).neg.mono (ss01 hr.1 hr'.2.1))
  (fun t ht => by
   have r := hr.right ht.1 (ht.2.trans hr'.2.1)
   have := mul_nonneg (K.c1 r).1 (neg_nonneg.2 (K.z r).2.1)
   linarith)
 linarith
lemma L1 {x x' y : ℝ} (hr : Rgn x y) (h : x < x') (h1 : x' ≤ 1) : d 0 x y / d 2 x y < d 0 x' y / d 2 x' y := by
 refine smono1 (f := fun x => d 0 x y / d 2 x y) (f' := fun x => c x y * b 1 x y / d 2 x y ^ 2) h (fun t ht => ?_) (fun t ht => ?_)
 ·have r := hr.right ht.1 (ht.2.trans h1)
  have R := K.F.rot r
  refine ((((K.F.sol 0).td.dx r).div ((K.F.sol 2).td.dx r) (K.d2_pos r).ne').congr_deriv ?_).mono (ss01 hr.1 h1)
  congr 1
  rw [← R.cb1]; ring
 ·have r := hr.right ht.1.le (ht.2.le.trans h1)
  have := K.d2_pos r
  have := K.P.c_pos _ _ r
  have := (K.z r).1
  have := s2p
  have : 0 < b 1 t y := by linarith
  positivity
lemma L2 {x y y' : ℝ} (hr : Rgn x y) (hr' : Rgn x y') (h : y ≤ y') : d 0 x y / d 2 x y ≤ d 0 x y' / d 2 x y' := by
 refine mono1 (f := fun y => d 0 x y / d 2 x y) (f' := fun y => B * (s x y * (-a 1 x y)) / d 2 x y ^ 2) h (fun t ht => ?_) (fun t ht => ?_)
 ·have r := hr'.down (hr.2.2.1.trans ht.1) ht.2
  have R := K.F.rot r
  refine ((((K.F.sol 0).td.dy r).div ((K.F.sol 2).td.dy r) (K.d2_pos r).ne').congr_deriv ?_).mono (ss01 hr.2.2.1 hr'.2.2.2.1)
  congr 1
  rw [← R.ca1]; ring
 ·have r := hr'.down (hr.2.2.1.trans ht.1) ht.2
  have := K.d2_pos r
  have := (K.s1 r).1
  have : 0 ≤ -a 1 x t := neg_nonneg.2 (K.z r).2.1
  have := K.Bpos
  positivity
lemma vertex {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : d 0 1 y = √2/2 ∧ d 1 1 y = 0 ∧ d 2 1 y = √2/2 := by
 have hp := s2p
 have hs := s22
 have z0 := K.dz0 zero_le_one (le_refl (1:ℝ))
 have r := rgn_x0 zero_le_one (le_refl (1:ℝ))
 have R := K.F.rot r
 have hc := (K.corner.1 1 one_pos le_rfl).1
 have t1 := (K.P.turn (K.F.sol 0) zero_le_one le_rfl).2.1
 rw [hc, z0.2.2.2.1, K.P.T11, Real.sin_pi_div_four] at t1
 have e : a 0 1 0 = √2/2 := by linear_combination (-√2) * t1 - (1/2 * a 0 1 0) * s22
 have e2 := R.ca0
 rw [z0.1, z0.2.2.1, e] at e2
 have e3 := R.r00
 rw [e, z0.2.2.2.1] at e3
 have h3 := (K.w r).2.2
 have e4 : d 0 1 0 = √2/2 := by
  have : (d 0 1 0 - √2/2) * (d 0 1 0 + √2/2) = 0 := by linear_combination e3 - (1/2) * s22
  rcases mul_eq_zero.1 this with h | h <;> linarith
 refine ⟨((K.P.turn (K.F.sol 0) h0 h1).2.2).trans e4, ((K.P.turn (K.F.sol 1) h0 h1).2.2).trans z0.2.2.1, ((K.P.turn (K.F.sol 2) h0 h1).2.2).trans (by linarith)⟩
theorem inj {x y x' y' : ℝ} (hr : Rgn x y) (hr' : Rgn x' y') (e0 : d 0 x y = d 0 x' y') (e1 : d 1 x y = d 1 x' y')
  (e2 : d 2 x y = d 2 x' y') : (x = x' ∧ y = y') ∨ (x = 1 ∧ x' = 1) := by
 have key : ∀ {x y x' y' : ℝ}, Rgn x y → Rgn x' y' → d 0 x y = d 0 x' y' → d 2 x y = d 2 x' y' → x' = 1 → x = 1 := by
  intro x y x' y' hr hr' e0 e2 hx'
  by_contra hx
  have h1 := K.L1 hr (lt_of_le_of_ne hr.2.1 hx) le_rfl
  have v1 := K.vertex hr.2.2.1 hr.2.2.2.1
  have v2 := K.vertex hr'.2.2.1 hr'.2.2.2.1
  rw [e0, e2, hx', v2.1, v2.2.2, v1.1, v1.2.2] at h1
  exact lt_irrefl _ h1
 by_cases h' : x' = 1
 ·exact Or.inr ⟨key hr hr' e0 e2 h', h'⟩
 by_cases h : x = 1
 ·exact absurd (key hr' hr e0.symm e2.symm h) h'
 left
 exact inj_core (H := d 1) (L := fun x y => d 0 x y / d 2 x y) (S := fun x y => Rgn x y ∧ x < 1)
  (fun x y x' y' h h' hy => ⟨h'.1.down h.1.2.2.1 hy, h'.2⟩)
  (fun x y y' h h' hy => K.Hy h.1 h'.1 h.2 hy) (fun x x' y h h' hy => K.Hx h.1 h'.1 hy)
  (fun x x' y h h' hx => K.L1 h.1 hx h'.1.2.1) (fun x y y' h h' hy => K.L2 h.1 h'.1 hy)
  ⟨hr, lt_of_le_of_ne hr.2.1 h⟩ ⟨hr', lt_of_le_of_ne hr'.2.1 h'⟩ e1 (by simp only [e0, e2])
lemma ne_corner {x y : ℝ} (hr : Rgn x y) (e0 : d 0 x y = 0) (e1 : d 1 x y = 1/√3) : False := by
 rcases hr.1.lt_or_eq with h | h
 ·have r0 : Rgn (x/2) y := rgn_pos (by linarith) (by linarith [hr.2.1]) hr.2.2.1 hr.2.2.2.1
  have h1 := K.L1 r0 (by linarith : x / 2 < x) hr.2.1
  rw [e0, zero_div] at h1
  have := div_nonneg (K.w r0).2.2 (K.d2_pos r0).le
  linarith
 ·subst h
  have y1 : y < 1 := by rcases hr.2.2.2.2 with h | h; exacts [absurd h (lt_irrefl _), h]
  obtain ⟨C, hC, H⟩ := K.corner.2
  have tl : Filter.Tendsto (fun y => d 1 0 y) (𝓝[<] 1) (𝓝 (1/√3)) := by
   refine lim_y (C := C) (fun y y0 y1 => ?_)
   have := (H 0 y (rgn_0y y0 y1)).2.1
   rwa [max_eq_right (by linarith : (0:ℝ) ≤ 1 - y)] at this
  have rm : Rgn 0 ((1 + y) / 2) := rgn_0y (by linarith [hr.2.2.1]) (by linarith)
  have h2 := K.Hy hr rm one_pos (by linarith)
  have h3 : d 1 0 ((1 + y) / 2) ≤ 1/√3 := by
   refine ge_of_tendsto tl ?_
   filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 + y) / 2 < 1)] with t ht
   exact (K.Hy rm (rgn_0y (by linarith [ht.1, hr.2.2.1]) ht.2) one_pos ht.1).le
  linarith
end DF
end
noncomputable section
open Topology Finset
lemma ext_dx {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) (L : ℝ) {x y : ℝ} (hr : Rgn x y) :
  HasDerivWithinAt (fun x => ext f L x y) (fx x y) (Set.Icc 0 1) x := by
 refine (h.dx hr).congr_of_eventuallyEq ?_ (ext_rgn hr)
 rcases hr.2.2.2.2 with h0 | h0
 ·have : ∀ᶠ z in 𝓝[Set.Icc 0 1] x, 0 < z := Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds h0)
  filter_upwards [this, self_mem_nhdsWithin] with z hz hz2 using ext_rgn (rgn_pos hz hz2.2 hr.2.2.1 hr.2.2.2.1)
 ·filter_upwards [self_mem_nhdsWithin] with z hz2 using ext_rgn (rgn_lt hz2.1 hz2.2 hr.2.2.1 h0)
lemma ext_dy {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) (L : ℝ) {x y : ℝ} (hr : Rgn x y) :
  HasDerivWithinAt (fun y => ext f L x y) (fy x y) (Set.Icc 0 1) y := by
 refine (h.dy hr).congr_of_eventuallyEq ?_ (ext_rgn hr)
 rcases hr.2.2.2.2 with h0 | h0
 ·filter_upwards [self_mem_nhdsWithin] with z hz2 using ext_rgn (rgn_pos h0 hr.2.1 hz2.1 hz2.2)
 ·have : ∀ᶠ z in 𝓝[Set.Icc 0 1] y, z < 1 := Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds h0)
  filter_upwards [this, self_mem_nhdsWithin] with z hz hz2 using ext_rgn (rgn_lt hr.1 hr.2.1 hz2.1 hz)
lemma max_deriv {φ : ℝ → ℝ} {φ' x z : ℝ} (hd : HasDerivWithinAt φ φ' (Set.Icc 0 1) x) (hx : x ∈ Set.Icc (0:ℝ) 1)
  (hm : ∀ z ∈ Set.Icc (0:ℝ) 1, φ z ≤ φ x) (hz : z ∈ Set.Icc (0:ℝ) 1) : (z - x) * φ' ≤ 0 := by
 have h1 : IsLocalMaxOn φ (Set.Icc 0 1) x := by
  filter_upwards [self_mem_nhdsWithin] with z hz using hm z hz
 have h2 := h1.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
  (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0:ℝ) 1).segment_subset hx hz))
 simpa using h2
lemma max_deriv0 {φ : ℝ → ℝ} {φ' x : ℝ} (hd : HasDerivWithinAt φ φ' (Set.Icc 0 1) x) (hx0 : 0 < x) (hx1 : x < 1)
  (hm : ∀ z ∈ Set.Icc (0:ℝ) 1, φ z ≤ φ x) : φ' = 0 := by
 have h0 := max_deriv hd ⟨hx0.le, hx1.le⟩ hm (z := 0) ⟨le_rfl, zero_le_one⟩
 have h1 := max_deriv hd ⟨hx0.le, hx1.le⟩ hm (z := 1) ⟨zero_le_one, le_rfl⟩
 apply le_antisymm
 ·by_contra hh; push Not at hh; nlinarith
 ·by_contra hh; push Not at hh; nlinarith
lemma T1.shift {f fx fy : ℝ → ℝ → ℝ} (h : T1 f fx fy) (κ : ℝ) : T1 (fun x y => f x y + κ) fx fy := by
 intro r hr
 obtain ⟨C, hC, H⟩ := h r hr
 refine ⟨C, hC, fun x y x' y' h1 h2 => ?_⟩
 have := H x y x' y' h1 h2
 rwa [show f x' y' + κ - (f x y + κ) = f x' y' - f x y by ring]
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ}
structure NG (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ) : Prop where
 K : NF B c s p q Th I Ix a b d g
 g0 : g 0 0 0 = 0
 g1 : g 1 0 0 = 0
 g3 : cmb n3 g 1 1 = 0
theorem exists_NG : ∃ (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ), NG B c s p q Th I Ix a b d g := by
 obtain ⟨B, c, s, p, q, Th, I, Ix, a, b, d, g, K⟩ := exists_NF
 have s3 : 0 < √3 := by positivity
 let κ : Fin 3 → ℝ := ![-g 0 0 0, -g 1 0 0, (g 0 1 1 - g 0 0 0) / √3 - g 2 1 1]
 refine ⟨B, c, s, p, q, Th, I, Ix, a, b, d, fun k x y => g k x y + κ k, ⟨K.P, ⟨fun k => ?_, K.F.a00, K.F.a10, K.F.a20, K.F.b00, K.F.b10, K.F.b20,
  K.F.d00, K.F.d10, K.F.d20⟩, K.hb, K.hb1⟩, ?_, ?_, ?_⟩
 ·exact ⟨(K.F.sol k).ta, (K.F.sol k).tb, (K.F.sol k).td, (K.F.sol k).tg.shift _⟩
 ·simp [κ]
 ·simp [κ]
 ·rw [cmb_n3]
  simp only [κ, Matrix.cons_val]
  field_simp
  ring
namespace NG
variable (H : NG B c s p q Th I Ix a b d g)
include H
lemma g0_x0 {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) : g 0 0 y = 0 := by
 refine Eq.trans ?_ H.g0
 exact const1 (f := fun y => g 0 0 y) y0 (fun z hz => (((H.K.F.sol 0).tg.dy (rgn_0y hz.1 (lt_of_le_of_lt hz.2 y1))).mono (ss01 le_rfl y1.le)).congr_deriv
  (by rw [(H.K.F.side0 H.K.P hz.1 (lt_of_le_of_lt hz.2 y1)).2.1]; ring))
lemma g1_y0 {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : g 1 x 0 = 0 := by
 refine Eq.trans ?_ H.g1
 exact const1 (f := fun x => g 1 x 0) x0 (fun z hz => (((H.K.F.sol 1).tg.dx (rgn_x0 hz.1 (hz.2.trans x1))).mono (ss01 le_rfl x1)).congr_deriv
  (by rw [(H.K.dz0 hz.1 (hz.2.trans x1)).2.1]; ring))
lemma gT_y1 {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) : cmb n3 g x 1 = 0 := by
 refine Eq.trans ?_ H.g3
 exact (const1 (f := fun x => cmb n3 g x 1) x1 (fun z hz => (((H.K.F.sc n3).tg.dx (rgn_pos (x0.trans_le hz.1) hz.2 zero_le_one le_rfl)).mono (ss01 x0.le le_rfl)).congr_deriv
  (by rw [(H.K.t_y1 (x0.trans_le hz.1) hz.2).2.1]; ring))).symm
lemma g_x1 (k : Fin 3) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : g k 1 y = g k 1 0 :=
 const1 (f := fun y => g k 1 y) y0 (fun z hz => (((H.K.F.sol k).tg.dy (rgn_pos one_pos le_rfl hz.1 (hz.2.trans y1))).mono (ss01 le_rfl y1)).congr_deriv
  (by rw [H.K.P.s_side z hz.1 (hz.2.trans y1)]; ring))
lemma v1 : g 1 1 0 = 0 := H.g1_y0 zero_le_one le_rfl
lemma v2 : cmb n3 g 1 0 = 0 := by
 have := H.g3
 rw [cmb_n3, H.g_x1 0 zero_le_one le_rfl, H.g_x1 2 zero_le_one le_rfl] at this
 rw [cmb_n3]; exact this
lemma g1_nn {x y : ℝ} (hr : Rgn x y) : 0 ≤ g 1 x y := by
 refine le_of_eq_of_le (H.g1_y0 hr.1 hr.2.1).symm ?_
 exact mono1 (f := fun y => g 1 x y) hr.2.2.1 (fun t ht => ((H.K.F.sol 1).tg.dy (hr.down ht.1 ht.2)).mono (ss01 le_rfl hr.2.2.2.1))
  (fun t ht => mul_nonneg H.K.Bpos.le (mul_nonneg (H.K.s1 (hr.down ht.1 ht.2)).1 (H.K.z (hr.down ht.1 ht.2)).1))
lemma g1_pos {y : ℝ} (y0 : 0 < y) (y1 : y < 1) : 0 < g 1 0 y := by
 refine lt_of_eq_of_lt (H.g1_y0 le_rfl zero_le_one).symm ?_
 have rg : ∀ t ∈ Set.Icc 0 y, Rgn 0 t := fun t ht => rgn_0y ht.1 (lt_of_le_of_lt ht.2 y1)
 exact smono1 (f := fun y => g 1 0 y) y0 (fun t ht => ((H.K.F.sol 1).tg.dy (rg t ht)).mono (ss01 le_rfl y1.le))
  (fun t ht => mul_pos H.K.Bpos (mul_pos (H.K.P.s_pos _ _ (rg t ⟨ht.1.le, ht.2.le⟩) one_pos) (H.K.bz_pos (rg t ⟨ht.1.le, ht.2.le⟩) (ht.2.trans y1))))
lemma gT_np {x y : ℝ} (hr : Rgn x y) : cmb n3 g x y ≤ 0 := by
 have key : ∀ x y, 0 < x → x ≤ 1 → 0 ≤ y → y ≤ 1 → cmb n3 g x y ≤ 0 := by
  intro x y x0 x1 y0 y1
  refine le_of_le_of_eq ?_ (H.gT_y1 x0 x1)
  have rg : ∀ t ∈ Set.Icc y 1, Rgn x t := fun t ht => rgn_pos x0 x1 (y0.trans ht.1) ht.2
  exact mono1 (f := fun y => cmb n3 g x y) y1 (fun t ht => ((H.K.F.sc n3).tg.dy (rg t ht)).mono (ss01 y0 le_rfl))
   (fun t ht => mul_nonneg H.K.Bpos.le (mul_nonneg (H.K.s1 (rg t ht)).1 (H.K.t (rg t ht)).1))
 rcases hr.1.lt_or_eq with h | h
 ·exact key x y h hr.2.1 hr.2.2.1 hr.2.2.2.1
 ·subst h
  have y1 : y < 1 := by rcases hr.2.2.2.2 with h | h; exacts [absurd h (lt_irrefl _), h]
  have := ge_x0 (H.K.F.sc (fun k => - n3 k)).tg hr.2.2.1 y1 (r := 0) (fun x x0 x1 => by
   have := key x y x0 x1 hr.2.2.1 y1.le
   simp only [cmb] at this ⊢; linarith)
  simp only [cmb] at this ⊢; linarith
lemma a_y1 {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) : a 0 x 1 = √3/2 * d 1 x 1 := by
 have R := (H.K.F.rot (rgn_pos x0 x1 zero_le_one le_rfl)).ca0
 have hc := H.K.corner.1 x x0 x1
 rw [hc.2.1, hc.2.2] at R
 linear_combination -R
lemma gcorner : ∃ L1 C : ℝ, 0 < L1 ∧ 0 < C ∧ ∀ x y, Rgn x y → ∀ k, |g k x y - ![0, L1, 0] k| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ) := by
 have s3 : 0 < √3 := by positivity
 obtain ⟨_, _, _, _, Lg, C, hC, h⟩ := H.K.corner
 have ev : ∀ᶠ y : ℝ in 𝓝[<] 1, 0 ≤ y ∧ y < 1 := by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with y hy using hy
 have t0 : ∀ k, Filter.Tendsto (fun y => g k 0 y) (𝓝[<] 1) (𝓝 (Lg k)) := by
  intro k
  refine lim_y (C := C) (fun y y0 y1 => ?_)
  have := (h 0 y (rgn_0y y0 y1)).2.2.2 k
  rwa [max_eq_right (by linarith : (0:ℝ) ≤ 1 - y)] at this
 have t1 : ∀ k, Filter.Tendsto (fun x => g k x 1) (𝓝[>] 0) (𝓝 (Lg k)) := by
  intro k
  refine lim_x (C := C) (fun x x0 x1 => ?_)
  have := (h x 1 (rgn_pos x0 x1 zero_le_one le_rfl)).2.2.2 k
  rwa [sub_self, max_eq_left x0.le] at this
 have e0 : Lg 0 = 0 := tendsto_nhds_unique (t0 0) (tendsto_const_nhds.congr' (by
  filter_upwards [ev] with y hy using (H.g0_x0 hy.1 hy.2).symm))
 have eT : 1/2 * Lg 0 - √3/2 * Lg 2 = 0 := by
  refine tendsto_nhds_unique (((t1 0).const_mul (1/2)).sub ((t1 2).const_mul (√3/2))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  have := H.gT_y1 hx.1 hx.2
  rw [cmb_n3] at this; exact this.symm
 have e2 : Lg 2 = 0 := by
  rw [e0] at eT
  have : √3/2 * Lg 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  ·linarith
  ·exact h
 have p1 : 0 < Lg 1 := by
  have h1 := H.g1_pos (y := 1/2) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le h1 (ge_of_tendsto (t0 1) ?_)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ) < 1)] with t ht
  have rg : ∀ z ∈ Set.Icc (1/2) t, Rgn 0 z := fun z hz => rgn_0y (by linarith [hz.1]) (lt_of_le_of_lt hz.2 ht.2)
  exact mono1 (f := fun y => g 1 0 y) ht.1.le (fun z hz => ((H.K.F.sol 1).tg.dy (rg z hz)).mono (ss01 (by norm_num) ht.2.le))
   (fun z hz => mul_nonneg H.K.Bpos.le (mul_nonneg (H.K.s1 (rg z hz)).1 (H.K.z (rg z hz)).1))
 refine ⟨Lg 1, C, p1, hC, fun x y hr k => ?_⟩
 have := (h x y hr).2.2.2 k
 fin_cases k
 ·simpa [e0] using this
 ·simpa using this
 ·simpa [e2] using this
lemma g0_y1 {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) : 0 < g 0 x 1 := by
 have s3 : 0 < √3 := by positivity
 obtain ⟨L1, C, hL, hC, h⟩ := H.gcorner
 have rg : ∀ t, 0 < t → t ≤ x → Rgn t 1 := fun t h0 h1 => rgn_pos h0 (h1.trans x1) zero_le_one le_rfl
 have mon : ∀ u v, 0 < u → u < v → v ≤ x → g 0 u 1 < g 0 v 1 := by
  intro u v hu huv hv
  refine smono1 (f := fun x => g 0 x 1) huv (fun t ht => ((H.K.F.sol 0).tg.dx (rg t (hu.trans_le ht.1) (ht.2.trans hv))).mono (ss01 hu.le (hv.trans x1))) (fun t ht => ?_)
  have r := rg t (hu.trans ht.1) (ht.2.le.trans hv)
  rw [H.a_y1 (hu.trans ht.1) r.2.1]
  have := H.K.dz_pos r one_pos
  have := H.K.P.c_pos _ _ r
  positivity
 have t1 : Filter.Tendsto (fun x => g 0 x 1) (𝓝[>] 0) (𝓝 0) := by
  refine lim_x (C := C) (fun x x0 x1 => ?_)
  have := h x 1 (rgn_pos x0 x1 zero_le_one le_rfl) 0
  rw [sub_self, max_eq_left x0.le] at this
  simpa using this
 have h2 := mon (x/2) x (by linarith) (by linarith) le_rfl
 have h3 : 0 ≤ g 0 (x/2) 1 := by
  refine le_of_tendsto t1 ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < x / 2)] with t ht using (mon t (x/2) ht.1 ht.2 (by linarith)).le
 linarith
lemma v0_pos : 0 < g 0 1 0 := by
 have := H.g0_y1 one_pos le_rfl
 rwa [H.g_x1 0 zero_le_one le_rfl] at this
lemma g0_nn {x y : ℝ} (hr : Rgn x y) : 0 ≤ g 0 x y := by
 obtain ⟨L1, C, hL, hC, h⟩ := H.gcorner
 have hc := ext_cont (L := 0) (H.K.F.sol 0).tg.cont hC (fun x y hr => by simpa using h x y hr 0)
 obtain ⟨⟨u, v⟩, hm, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (⟨(0,0), ⟨by simp, by simp⟩⟩ : (QQ).Nonempty) hc
 have hmin' : ∀ x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → ext (g 0) 0 u v ≤ ext (g 0) 0 x y := fun x y hx hy => hmin (Set.mk_mem_prod hx hy)
 have goal : 0 ≤ ext (g 0) 0 u v := by
  by_contra hneg
  push Not at hneg
  rcases qq_cases hm.1.1 hm.1.2 hm.2.1 hm.2.2 with r | ⟨e1, e2⟩
  swap
  ·simp only at e1 e2; rw [e1, e2, ext_corner] at hneg; exact lt_irrefl _ hneg
  simp only at r
  have hmu : u ∈ Set.Icc (0:ℝ) 1 := hm.1
  have hmv : v ∈ Set.Icc (0:ℝ) 1 := hm.2
  have hneg' := hneg
  rw [ext_rgn r] at hneg'
  have v1 : v < 1 := by
   rcases r.2.2.2.1.lt_or_eq with h | h
   ·exact h
   ·subst h
    have x0 : 0 < u := by rcases r.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
    have := H.g0_y1 x0 r.2.1; linarith
  have u0 : 0 < u := by
   rcases r.1.lt_or_eq with h | h
   ·exact h
   ·rw [← h, H.g0_x0 r.2.2.1 v1] at hneg'; exact absurd hneg' (lt_irrefl _)
  have u1 : u < 1 := by
   rcases r.2.1.lt_or_eq with h | h
   ·exact h
   ·rw [h, H.g_x1 0 r.2.2.1 r.2.2.2.1] at hneg'; linarith [H.v0_pos]
  have da : a 0 u v = 0 := by
   have := max_deriv0 (ext_dx (H.K.F.sol 0).tg 0 r).neg u0 u1 (fun z hz => neg_le_neg (hmin' z v hz hmv))
   have hc := H.K.P.c_pos _ _ r
   rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h | h
   ·linarith
   ·exact h
  have db : b 0 u v = 0 := by
   rcases r.2.2.1.lt_or_eq with v0 | v0
   ·have := max_deriv0 (ext_dy (H.K.F.sol 0).tg 0 r).neg v0 v1 (fun z hz => neg_le_neg (hmin' u z hmu hz))
    have hc := H.K.P.s_pos _ _ r u1
    have hB := H.K.Bpos
    rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h | h
    ·linarith
    rcases mul_eq_zero.1 h with h | h
    ·linarith
    ·exact h
   ·rw [← v0]; exact (H.K.dz0 r.1 r.2.1).2.2.2.1
  have R := H.K.F.rot r
  have h1 := R.r00
  have h2 := H.K.d0_nn r
  have h3 := R.cdd
  have h4 := H.K.dt_neg r v1
  rw [cmb_n3] at h4
  rw [da, db] at h1
  have e0 : d 0 u v = 1 := by nlinarith
  rw [e0] at h3 h4
  have e2 : d 2 u v = 0 := by nlinarith [sq_nonneg (d 1 u v), sq_nonneg (d 2 u v)]
  rw [e2] at h4
  linarith
 have := hmin' x y ⟨hr.1, hr.2.1⟩ ⟨hr.2.2.1, hr.2.2.2.1⟩
 rw [ext_rgn hr] at this
 linarith
end NG
end
noncomputable section
open Topology Finset
def cG (L : ℝ) : Fin 3 → ℝ := ![0, L, 0]
def gE (g : Fin 3 → ℝ → ℝ → ℝ) (L : ℝ) (k : Fin 3) (x y : ℝ) : ℝ := ext (g k) (cG L k) x y
lemma gE_rgn {g : Fin 3 → ℝ → ℝ → ℝ} {L : ℝ} {x y : ℝ} (hr : Rgn x y) (k : Fin 3) : gE g L k x y = g k x y := ext_rgn hr
lemma gE_c0 (g : Fin 3 → ℝ → ℝ → ℝ) (L : ℝ) : gE g L 0 0 1 = 0 := by simp [gE, ext_corner, cG]
lemma gE_c1 (g : Fin 3 → ℝ → ℝ → ℝ) (L : ℝ) : gE g L 1 0 1 = L := by simp [gE, ext_corner, cG]
lemma gE_c2 (g : Fin 3 → ℝ → ℝ → ℝ) (L : ℝ) : gE g L 2 0 1 = 0 := by simp [gE, ext_corner, cG]
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ} {L C : ℝ}
structure NE (B : ℝ) (c s p q Th I Ix : ℝ → ℝ → ℝ) (a b d g : Fin 3 → ℝ → ℝ → ℝ) (L C : ℝ) : Prop where
 H : NG B c s p q Th I Ix a b d g
 L0 : 0 < L
 C0 : 0 < C
 hg : ∀ x y, Rgn x y → ∀ k, |g k x y - cG L k| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ)
 hd : ∀ x y, Rgn x y → ∀ k, |d k x y - cG 1 k| ≤ C * (max x (1 - y)) ^ (1/10 : ℝ)
lemma NG.exists_NE (H : NG B c s p q Th I Ix a b d g) : ∃ L C, NE B c s p q Th I Ix a b d g L C := by
 obtain ⟨L, C, hL, hC, h⟩ := H.gcorner
 obtain ⟨_, _, _, _, Lg, C', hC', h'⟩ := H.K.corner
 have hp : ∀ x y, Rgn x y → 0 ≤ (max x (1 - y)) ^ (1/10 : ℝ) := fun x y hr => Real.rpow_nonneg hr.pos.le _
 refine ⟨L, C + C', H, hL, by positivity, fun x y hr k => ?_, fun x y hr k => ?_⟩
 ·refine (h x y hr k).trans ?_
  have := hp x y hr
  nlinarith
 ·have h2 := hp x y hr
  have h3 : C' * (max x (1 - y)) ^ (1/10 : ℝ) ≤ (C + C') * (max x (1 - y)) ^ (1/10 : ℝ) := by nlinarith
  obtain ⟨u0, u1, u2, _⟩ := h' x y hr
  fin_cases k
  ·simpa [cG] using u0.trans h3
  ·simpa [cG] using u1.trans h3
  ·simpa [cG] using u2.trans h3
namespace NE
variable (E : NE B c s p q Th I Ix a b d g L C)
include E
lemma gc (k : Fin 3) : ContinuousOn (fun z : ℝ × ℝ => gE g L k z.1 z.2) QQ :=
 ext_cont (E.H.K.F.sol k).tg.cont E.C0 (fun x y hr => E.hg x y hr k)
lemma dc (k : Fin 3) : ContinuousOn (fun z : ℝ × ℝ => gE d 1 k z.1 z.2) QQ :=
 ext_cont (E.H.K.F.sol k).td.cont E.C0 (fun x y hr => E.hd x y hr k)
lemma d2_nn {x y : ℝ} (hr : Rgn x y) : 0 ≤ d 2 x y := by
 have h1 := E.H.K.d0_nn hr
 have h2 := (E.H.K.t hr).2.2
 rw [cmb_n3] at h2
 have s3 : 0 < √3 := by positivity
 by_contra h; push Not at h; nlinarith
lemma zeta {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
  0 ≤ (gE g L 0 x y - g 0 1 0) * gE d 1 0 x y + (gE g L 1 x y - g 1 1 0) * gE d 1 1 x y
   + (gE g L 2 x y - g 2 1 0) * gE d 1 2 x y := by
 set Z : ℝ → ℝ → ℝ := fun x y => (gE g L 0 x y - g 0 1 0) * gE d 1 0 x y + (gE g L 1 x y - g 1 1 0) * gE d 1 1 x y
   + (gE g L 2 x y - g 2 1 0) * gE d 1 2 x y with hZ
 have H := E.H
 have hc : ContinuousOn (fun z : ℝ × ℝ => Z z.1 z.2) QQ :=
  ((((E.gc 0).sub continuousOn_const).mul (E.dc 0)).add (((E.gc 1).sub continuousOn_const).mul (E.dc 1))).add
   (((E.gc 2).sub continuousOn_const).mul (E.dc 2))
 obtain ⟨⟨u, v⟩, hm, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (⟨(0,0), ⟨by simp, by simp⟩⟩ : (QQ).Nonempty) hc
 have hmin' : ∀ x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → Z u v ≤ Z x y := fun x y hx hy => hmin (Set.mk_mem_prod hx hy)
 suffices 0 ≤ Z u v from this.trans (hmin' x y hx hy)
 by_contra hneg
 push Not at hneg
 have hmu : u ∈ Set.Icc (0:ℝ) 1 := hm.1
 have hmv : v ∈ Set.Icc (0:ℝ) 1 := hm.2
 rcases qq_cases hmu.1 hmu.2 hmv.1 hmv.2 with r | ⟨e1, e2⟩
 swap
 ·have : Z 0 1 = L := by
   simp only [hZ, gE_c0, gE_c1, gE_c2, H.v1]; ring
  rw [e1, e2, this] at hneg
  linarith [E.L0]
 have val : ∀ {x y}, Rgn x y → Z x y = (g 0 x y - g 0 1 0) * d 0 x y + (g 1 x y - g 1 1 0) * d 1 x y + (g 2 x y - g 2 1 0) * d 2 x y := by
  intro x y hr; simp only [hZ, gE_rgn hr]
 have u1 : u < 1 := by
  rcases r.2.1.lt_or_eq with h | h
  ·exact h
  ·rw [val r, h, H.g_x1 0 hmv.1 hmv.2, H.g_x1 1 hmv.1 hmv.2, H.g_x1 2 hmv.1 hmv.2] at hneg
   simp at hneg
 have R := H.K.F.rot r
 have hs := H.K.P.s_pos _ _ r u1
 have hc := H.K.P.c_pos _ _ r
 have hB := H.K.Bpos
 have dx : HasDerivWithinAt (fun x => Z x v) (s u v * ((g 0 u v - g 0 1 0) * a 0 u v + (g 1 u v - g 1 1 0) * a 1 u v + (g 2 u v - g 2 1 0) * a 2 u v))
   (Set.Icc 0 1) u := by
  have h := ((((ext_dx (H.K.F.sol 0).tg (cG L 0) r).sub_const (g 0 1 0)).mul (ext_dx (H.K.F.sol 0).td (cG 1 0) r)).add
   (((ext_dx (H.K.F.sol 1).tg (cG L 1) r).sub_const (g 1 1 0)).mul (ext_dx (H.K.F.sol 1).td (cG 1 1) r))).add
   (((ext_dx (H.K.F.sol 2).tg (cG L 2) r).sub_const (g 2 1 0)).mul (ext_dx (H.K.F.sol 2).td (cG 1 2) r))
  refine h.congr_deriv ?_
  simp only [ext_rgn r]
  linear_combination c u v * R.cad
 have dy : HasDerivWithinAt (fun y => Z u y) (B * c u v * ((g 0 u v - g 0 1 0) * b 0 u v + (g 1 u v - g 1 1 0) * b 1 u v + (g 2 u v - g 2 1 0) * b 2 u v))
   (Set.Icc 0 1) v := by
  have h := ((((ext_dy (H.K.F.sol 0).tg (cG L 0) r).sub_const (g 0 1 0)).mul (ext_dy (H.K.F.sol 0).td (cG 1 0) r)).add
   (((ext_dy (H.K.F.sol 1).tg (cG L 1) r).sub_const (g 1 1 0)).mul (ext_dy (H.K.F.sol 1).td (cG 1 1) r))).add
   (((ext_dy (H.K.F.sol 2).tg (cG L 2) r).sub_const (g 2 1 0)).mul (ext_dy (H.K.F.sol 2).td (cG 1 2) r))
  refine h.congr_deriv ?_
  simp only [ext_rgn r]
  linear_combination B * s u v * R.cbd
 have mx : ∀ z ∈ Set.Icc (0:ℝ) 1, (fun x => -Z x v) z ≤ (fun x => -Z x v) u := fun z hz => neg_le_neg (hmin' z v hz hmv)
 have my : ∀ z ∈ Set.Icc (0:ℝ) 1, (fun y => -Z u y) z ≤ (fun y => -Z u y) v := fun z hz => neg_le_neg (hmin' u z hmu hz)
 rcases r.1.lt_or_eq with u0 | u0
 swap
 ·have v1 : v < 1 := by rcases r.2.2.2.2 with h | h; exacts [absurd h (by rw [← u0]; exact lt_irrefl _), h]
  have h := max_deriv dx.neg hmu mx (z := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨h1, _, _, h2, h3, _⟩ := H.K.F.side0 H.K.P hmv.1 v1
  have h4 := H.g0_x0 hmv.1 v1
  rw [← u0] at h hs
  rw [h1, h2, h3, h4] at h
  have := H.v0_pos
  have := mul_pos hs this
  nlinarith
 have ea : (g 0 u v - g 0 1 0) * a 0 u v + (g 1 u v - g 1 1 0) * a 1 u v + (g 2 u v - g 2 1 0) * a 2 u v = 0 := by
  have := max_deriv0 dx.neg u0 u1 mx
  rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h | h
  ·linarith
  ·exact h
 have eb : (g 0 u v - g 0 1 0) * b 0 u v + (g 1 u v - g 1 1 0) * b 1 u v + (g 2 u v - g 2 1 0) * b 2 u v = 0 := by
  rcases hmv.1.lt_or_eq with v0 | v0
  ·rcases hmv.2.lt_or_eq with v1 | v1
   ·have := max_deriv0 dy.neg v0 v1 my
    rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h | h
    ·have := mul_pos hB hc; linarith
    ·exact h
   ·subst v1
    obtain ⟨h1, h2, h3⟩ := H.K.corner.1 u u0 hmu.2
    have h4 := H.gT_y1 u0 hmu.2
    have h5 := H.v2
    rw [cmb_n3] at h4 h5
    rw [h1, h2, h3]
    linear_combination h4 - h5
  ·obtain ⟨h1, _, _, h2, h3⟩ := H.K.dz0 hmu.1 hmu.2
   have h4 := H.g1_y0 hmu.1 hmu.2
   rw [← v0, h1, h2, h3, h4, H.v1]; ring
 have hZv := val r
 set w0 := g 0 u v - g 0 1 0
 set w1 := g 1 u v - g 1 1 0 with hw1
 set w2 := g 2 u v - g 2 1 0
 rw [hZv] at hneg
 have k0 : w0 = (w0 * d 0 u v + w1 * d 1 u v + w2 * d 2 u v) * d 0 u v := by
  linear_combination (-w0) * R.r00 - w1 * R.r01 - w2 * R.r02 + a 0 u v * ea + b 0 u v * eb
 have k1 : w1 = (w0 * d 0 u v + w1 * d 1 u v + w2 * d 2 u v) * d 1 u v := by
  linear_combination (-w0) * R.r01 - w1 * R.r11 - w2 * R.r12 + a 1 u v * ea + b 1 u v * eb
 have k2 : w2 = (w0 * d 0 u v + w1 * d 1 u v + w2 * d 2 u v) * d 2 u v := by
  linear_combination (-w0) * R.r02 - w1 * R.r12 - w2 * R.r22 + a 2 u v * ea + b 2 u v * eb
 set ζ := w0 * d 0 u v + w1 * d 1 u v + w2 * d 2 u v
 rcases hmv.1.lt_or_eq with v0 | v0
 ·have h1 := H.K.dz_pos r v0
  have h2 := H.g1_nn r
  have h3 := mul_neg_of_neg_of_pos hneg h1
  rw [← k1, hw1, H.v1] at h3
  linarith
 ·have h1 := H.K.dt_neg r (by rw [← v0]; exact zero_lt_one)
  have h2 := H.gT_np r
  have h3 := mul_pos_of_neg_of_neg hneg h1
  have h4 := H.v2
  rw [cmb_n3] at h2 h3 h4
  have : ζ * (1/2 * d 0 u v - √3/2 * d 2 u v) = 1/2 * w0 - √3/2 * w2 := by linear_combination (-1/2) * k0 + √3/2 * k2
  rw [this] at h3
  simp only [w0, w2] at h3
  linarith
end NE
end
noncomputable section
open Topology Finset
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ} {L C : ℝ}
namespace NE
variable (E : NE B c s p q Th I Ix a b d g L C)
include E
lemma chN {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
  0 ≤ gE d 1 0 x y ∧ 0 ≤ gE d 1 1 x y ∧ 0 ≤ gE d 1 2 x y ∧ 1/2 * gE d 1 0 x y - √3/2 * gE d 1 2 x y ≤ 0 ∧
   gE d 1 0 x y ^ 2 + gE d 1 1 x y ^ 2 + gE d 1 2 x y ^ 2 = 1 := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 ·simp only [gE_rgn r]
  have := (E.H.K.t r).2.2
  rw [cmb_n3] at this
  exact ⟨E.H.K.d0_nn r, (E.H.K.z r).2.2, E.d2_nn r, this, by linear_combination (E.H.K.F.rot r).cdd⟩
 ·rw [e1, e2, gE_c0, gE_c1, gE_c2]; norm_num
lemma chG {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
  0 ≤ gE g L 0 x y ∧ 0 ≤ gE g L 1 x y ∧ 1/2 * gE g L 0 x y - √3/2 * gE g L 2 x y ≤ 0 := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 ·simp only [gE_rgn r]
  have := E.H.gT_np r
  rw [cmb_n3] at this
  exact ⟨E.H.g0_nn r, E.H.g1_nn r, this⟩
 ·rw [e1, e2, gE_c0, gE_c1, gE_c2]; exact ⟨le_rfl, E.L0.le, by norm_num⟩
lemma injN {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
  (h : ∀ k, gE d 1 k x y = gE d 1 k x' y') : x = x' ∧ y = y' := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩ <;> rcases qq_cases hx'.1 hx'.2 hy'.1 hy'.2 with r' | ⟨e1', e2'⟩
 ·simp only [gE_rgn r, gE_rgn r'] at h
  exact E.H.K.inj r r' (h 0) (h 1) (h 2)
 ·subst e1' e2'
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [gE_rgn r, gE_c0] at h0
  rw [gE_rgn r, gE_c1] at h1
  rw [gE_rgn r, gE_c2] at h2
  exact (E.H.K.ne_corner r h0 h1 h2).elim
 ·subst e1 e2
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [gE_rgn r', gE_c0] at h0
  rw [gE_rgn r', gE_c1] at h1
  rw [gE_rgn r', gE_c2] at h2
  exact (E.H.K.ne_corner r' h0.symm h1.symm h2.symm).elim
 ·exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
lemma crit {n0 n1 n2 : ℝ} (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn3 : 1/2 * n0 - √3/2 * n2 ≤ 0) (hn : n0^2 + n1^2 + n2^2 = 1)
  {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
  (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, gE g L 0 x y * n0 + gE g L 1 x y * n1 + gE g L 2 x y * n2
   ≤ gE g L 0 u v * n0 + gE g L 1 u v * n1 + gE g L 2 u v * n2) :
  u = 1 ∨ (n0 = gE d 1 0 u v ∧ n1 = gE d 1 1 u v ∧ n2 = gE d 1 2 u v) := by
 have s3 : 0 < √3 := by positivity
 have H := E.H
 have hn2 : 0 ≤ n2 := by by_contra h; push Not at h; nlinarith
 rcases hu.2.eq_or_lt with u1 | u1
 ·exact Or.inl u1
 right
 have hB := H.K.Bpos
 rcases qq_cases hu.1 hu.2 hv.1 hv.2 with r | ⟨e1, e2⟩
 swap
 ·subst e1 e2
  rw [gE_c0, gE_c1, gE_c2]
  obtain ⟨_, l0, l1, l2, _⟩ := H.K.corner
  have hl : Filter.Tendsto (fun x => a 0 x 1 * n0 + a 1 x 1 * n1 + a 2 x 1 * n2) (𝓝[>] 0) (𝓝 (√3/2 * n0 + 0 * n1 + 1/2 * n2)) :=
   ((l0.mul_const n0).add (l1.mul_const n1)).add (l2.mul_const n2)
  have hz : √3/2 * n0 + 0 * n1 + 1/2 * n2 = 0 := by
   by_contra hne
   have hpos : 0 < √3/2 * n0 + 0 * n1 + 1/2 * n2 := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne)
    have := mul_nonneg s3.le hn0
    linarith
   have ev := hl.eventually (lt_mem_nhds hpos)
   obtain ⟨δ, hδ, hδ2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
   set δ' := min δ 1
   have d0 : 0 < δ' := lt_min hδ one_pos
   have d1 : δ' ≤ 1 := min_le_right _ _
   have sub : ∀ z ∈ Set.Icc 0 δ', (z, (1:ℝ)) ∈ QQ := fun z hz => Set.mk_mem_prod ⟨hz.1, hz.2.trans d1⟩ ⟨zero_le_one, le_rfl⟩
   have hcm : ContinuousOn (fun z : ℝ => (z, (1:ℝ))) (Set.Icc 0 δ') := by fun_prop
   have key := smono2 (f := fun x => gE g L 0 x 1 * n0 + gE g L 1 x 1 * n1 + gE g L 2 x 1 * n2)
    (f' := fun x => c x 1 * (a 0 x 1 * n0 + a 1 x 1 * n1 + a 2 x 1 * n2)) d0
    ((((((E.gc 0).comp hcm sub)).mul continuousOn_const).add (((E.gc 1).comp hcm sub).mul continuousOn_const)).add (((E.gc 2).comp hcm sub).mul continuousOn_const))
    (fun x hx => by
     have r : Rgn x 1 := rgn_pos hx.1 (hx.2.le.trans d1) zero_le_one le_rfl
     have h := (((ext_dx (H.K.F.sol 0).tg (cG L 0) r).mul_const n0).add ((ext_dx (H.K.F.sol 1).tg (cG L 1) r).mul_const n1)).add
      ((ext_dx (H.K.F.sol 2).tg (cG L 2) r).mul_const n2)
     exact (h.congr_deriv (by ring)).mono (ss01 le_rfl d1))
    (fun x hx => mul_pos (H.K.P.c_pos _ _ (rgn_pos hx.1 (hx.2.le.trans d1) zero_le_one le_rfl)) (hδ2 ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩))
   exact absurd (hm δ' ⟨d0.le, d1⟩ 1 ⟨zero_le_one, le_rfl⟩) (not_le.2 key)
  have e2 : n2 = 0 := by nlinarith [mul_nonneg s3.le hn0]
  have e0 : n0 = 0 := by
   rw [e2] at hz
   have : √3 * n0 = 0 := by linarith
   rcases mul_eq_zero.1 this with h | h
   ·linarith
   ·exact h
  rw [e0, e2] at hn
  refine ⟨e0, ?_, e2⟩
  nlinarith
 have R := H.K.F.rot r
 have hs := H.K.P.s_pos _ _ r u1
 have hc := H.K.P.c_pos _ _ r
 have dx : HasDerivWithinAt (fun x => gE g L 0 x v * n0 + gE g L 1 x v * n1 + gE g L 2 x v * n2) (c u v * (a 0 u v * n0 + a 1 u v * n1 + a 2 u v * n2))
   (Set.Icc 0 1) u :=
  ((((ext_dx (H.K.F.sol 0).tg (cG L 0) r).mul_const n0).add ((ext_dx (H.K.F.sol 1).tg (cG L 1) r).mul_const n1)).add
      ((ext_dx (H.K.F.sol 2).tg (cG L 2) r).mul_const n2)).congr_deriv (by ring)
 have dy : HasDerivWithinAt (fun y => gE g L 0 u y * n0 + gE g L 1 u y * n1 + gE g L 2 u y * n2) (B * s u v * (b 0 u v * n0 + b 1 u v * n1 + b 2 u v * n2))
   (Set.Icc 0 1) v :=
  ((((ext_dy (H.K.F.sol 0).tg (cG L 0) r).mul_const n0).add ((ext_dy (H.K.F.sol 1).tg (cG L 1) r).mul_const n1)).add
      ((ext_dy (H.K.F.sol 2).tg (cG L 2) r).mul_const n2)).congr_deriv (by ring)
 have mx := fun z (hz : z ∈ Set.Icc (0:ℝ) 1) => hm z hz v hv
 have my := fun z (hz : z ∈ Set.Icc (0:ℝ) 1) => hm u hu z hz
 have ea : a 0 u v * n0 + a 1 u v * n1 + a 2 u v * n2 = 0 := by
  rcases hu.1.lt_or_eq with u0 | u0
  ·rcases mul_eq_zero.1 (max_deriv0 dx u0 u1 mx) with h | h
   ·linarith
   ·exact h
  ·have v1 : v < 1 := by rcases r.2.2.2.2 with h | h; exacts [absurd h (by rw [← u0]; exact lt_irrefl _), h]
   have h := max_deriv dx hu mx (z := 1) ⟨zero_le_one, le_rfl⟩
   obtain ⟨h1, _, _, h2, h3, _⟩ := H.K.F.side0 H.K.P hv.1 v1
   rw [← u0] at h hc ⊢
   rw [h1, h2, h3] at h ⊢
   have : c 0 v * n0 ≤ 0 := by linarith
   nlinarith
 have eb : b 0 u v * n0 + b 1 u v * n1 + b 2 u v * n2 = 0 := by
  have hBs := mul_pos hB hs
  rcases hv.1.lt_or_eq with v0 | v0
  ·rcases hv.2.lt_or_eq with v1 | v1
   ·rcases mul_eq_zero.1 (max_deriv0 dy v0 v1 my) with h | h
    ·linarith
    ·exact h
   ·subst v1
    have u0 : 0 < u := by rcases r.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
    have h := max_deriv dy hv my (z := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨h1, h2, h3⟩ := H.K.corner.1 u u0 hu.2
    rw [h1, h2, h3] at h ⊢
    apply le_antisymm
    ·linarith
    ·by_contra hh; push Not at hh
     have := mul_neg_of_pos_of_neg hBs hh
     linarith
  ·have h := max_deriv dy hv my (z := 1) ⟨zero_le_one, le_rfl⟩
   obtain ⟨h1, _, _, h2, h3⟩ := H.K.dz0 hu.1 hu.2
   rw [← v0] at h hBs ⊢
   rw [h1, h2, h3] at h ⊢
   have : B * s u 0 * n1 ≤ 0 := by linarith
   nlinarith
 rw [gE_rgn r, gE_rgn r, gE_rgn r]
 set t := n0 * d 0 u v + n1 * d 1 u v + n2 * d 2 u v with ht
 have k0 : n0 = t * d 0 u v := by
  linear_combination (-n0) * R.r00 - n1 * R.r01 - n2 * R.r02 + a 0 u v * ea + b 0 u v * eb
 have k1 : n1 = t * d 1 u v := by
  linear_combination (-n0) * R.r01 - n1 * R.r11 - n2 * R.r12 + a 1 u v * ea + b 1 u v * eb
 have k2 : n2 = t * d 2 u v := by
  linear_combination (-n0) * R.r02 - n1 * R.r12 - n2 * R.r22 + a 2 u v * ea + b 2 u v * eb
 have t0 : 0 ≤ t := by
  have h0 := mul_nonneg hn0 (H.K.d0_nn r)
  have h1 := mul_nonneg hn1 (H.K.z r).2.2
  have h2 := mul_nonneg hn2 (E.d2_nn r)
  linarith
 have t1 : t = 1 := by
  have : t^2 = 1 := by
   have h := R.cdd
   calc t^2 = t^2 * (d 0 u v * d 0 u v + d 1 u v * d 1 u v + d 2 u v * d 2 u v) := by rw [h, mul_one]
    _ = (t * d 0 u v)^2 + (t * d 1 u v)^2 + (t * d 2 u v)^2 := by ring
    _ = 1 := by rw [← k0, ← k1, ← k2]; exact hn
  nlinarith
 rw [t1, one_mul] at k0 k1 k2
 exact ⟨k0, k1, k2⟩
lemma gE_x1 (k : Fin 3) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) : gE g L k 1 y = g k 1 0 := by
 rw [gE_rgn (rgn_pos one_pos le_rfl hy.1 hy.2), E.H.g_x1 k hy.1 hy.2]
theorem support {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1) :
  gE g L 0 x' y' * gE d 1 0 x y + gE g L 1 x' y' * gE d 1 1 x y + gE g L 2 x' y' * gE d 1 2 x y
   ≤ gE g L 0 x y * gE d 1 0 x y + gE g L 1 x y * gE d 1 1 x y + gE g L 2 x y * gE d 1 2 x y ∧
  (gE g L 0 x' y' * gE d 1 0 x y + gE g L 1 x' y' * gE d 1 1 x y + gE g L 2 x' y' * gE d 1 2 x y
   = gE g L 0 x y * gE d 1 0 x y + gE g L 1 x y * gE d 1 1 x y + gE g L 2 x y * gE d 1 2 x y → x' = 1 ∨ (x' = x ∧ y' = y)) := by
 obtain ⟨n0, n1, n2, n3, n4⟩ := E.chN hx hy
 have hz := E.zeta hx hy
 set N0 := gE d 1 0 x y with hN0
 set N1 := gE d 1 1 x y with hN1
 set N2 := gE d 1 2 x y with hN2
 have hc : ContinuousOn (fun z : ℝ × ℝ => gE g L 0 z.1 z.2 * N0 + gE g L 1 z.1 z.2 * N1 + gE g L 2 z.1 z.2 * N2) QQ :=
  (((E.gc 0).mul continuousOn_const).add ((E.gc 1).mul continuousOn_const)).add ((E.gc 2).mul continuousOn_const)
 obtain ⟨⟨u, v⟩, hm, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (⟨(0,0), ⟨by simp, by simp⟩⟩ : (QQ).Nonempty) hc
 have hmu : u ∈ Set.Icc (0:ℝ) 1 := hm.1
 have hmv : v ∈ Set.Icc (0:ℝ) 1 := hm.2
 have le1 : ∀ x' ∈ Set.Icc (0:ℝ) 1, ∀ y' ∈ Set.Icc (0:ℝ) 1, gE g L 0 x' y' * N0 + gE g L 1 x' y' * N1 + gE g L 2 x' y' * N2
   ≤ gE g L 0 x y * N0 + gE g L 1 x y * N1 + gE g L 2 x y * N2 := by
  intro x' hx' y' hy'
  have h1 : gE g L 0 x' y' * N0 + gE g L 1 x' y' * N1 + gE g L 2 x' y' * N2 ≤ gE g L 0 u v * N0 + gE g L 1 u v * N1 + gE g L 2 u v * N2 :=
   hmax (Set.mk_mem_prod hx' hy')
  refine h1.trans ?_
  rcases E.crit n0 n1 n3 n4 hmu hmv (fun x hx y hy => hmax (Set.mk_mem_prod hx hy)) with h | ⟨h0, h1, h2⟩
  ·rw [h, E.gE_x1 0 hmv, E.gE_x1 1 hmv, E.gE_x1 2 hmv]; linarith
  ·obtain ⟨e1, e2⟩ := E.injN hx hy hmu hmv (fun k => by fin_cases k; exacts [h0, h1, h2])
   rw [e1, e2]
 refine ⟨le1 x' hx' y' hy', fun heq => ?_⟩
 rcases E.crit n0 n1 n3 n4 hx' hy' (fun u hu v hv => by rw [heq]; exact le1 u hu v hv) with h | ⟨h0, h1, h2⟩
 ·exact Or.inl h
 ·obtain ⟨e1, e2⟩ := E.injN hx hy hx' hy' (fun k => by fin_cases k; exacts [h0, h1, h2])
  exact Or.inr ⟨e1.symm, e2.symm⟩
theorem injG {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
  (h : ∀ k, gE g L k x y = gE g L k x' y') : (x = 1 ∧ x' = 1) ∨ (x = x' ∧ y = y') := by
 rcases (E.support hx hy hx' hy').2 (by rw [h 0, h 1, h 2]) with h1 | ⟨h1, h2⟩
 ·rcases (E.support hx' hy' hx hy).2 (by rw [h 0, h 1, h 2]) with h3 | ⟨h3, h4⟩
  ·exact Or.inl ⟨h3, h1⟩
  ·exact Or.inr ⟨h3, h4⟩
 ·exact Or.inr ⟨h1.symm, h2.symm⟩
lemma v2_eq : g 2 1 0 = g 0 1 0 / √3 := by
 have s3 : 0 < √3 := by positivity
 have := E.H.v2
 rw [cmb_n3] at this
 field_simp; linarith
theorem hpos {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
  0 < gE g L 0 x y * gE d 1 0 x y + gE g L 1 x y * gE d 1 1 x y + gE g L 2 x y * gE d 1 2 x y := by
 have s3 : 0 < √3 := by positivity
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 swap
 ·subst e1 e2; rw [gE_c0, gE_c1, gE_c2, gE_c0, gE_c1, gE_c2]; linarith [E.L0]
 obtain ⟨n0, n1, n2, n3, n4⟩ := E.chN hx hy
 have hz := E.zeta hx hy
 have h0 := E.H.v0_pos
 have h2 : 0 < g 2 1 0 := by rw [E.v2_eq]; positivity
 rw [E.H.v1] at hz
 have : 0 < g 0 1 0 * gE d 1 0 x y + g 2 1 0 * gE d 1 2 x y := by
  have k0 := mul_nonneg h0.le n0
  have k2 := mul_nonneg h2.le n2
  rcases n0.lt_or_eq with e | e
  ·have := mul_pos h0 e; linarith
  rcases n2.lt_or_eq with e' | e'
  ·have := mul_pos h2 e'; linarith
  exfalso
  rw [← e, ← e'] at n4
  rw [gE_rgn r] at n4 n1 e e'
  exact E.H.K.ne_corner r e.symm (by nlinarith) e'.symm
 linarith
end NE
end
noncomputable section
open Topology Finset
abbrev Sp := EuclideanSpace ℝ (Fin 3)
lemma pm {g1 g2 : ℝ × ℝ → ℝ} (h1 : ContinuousOn g1 QQ) (h2 : ContinuousOn g2 QQ)
  (a0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ g1 (x, 0)) (a1 : ∀ x ∈ Set.Icc (0:ℝ) 1, g1 (x, 1) ≤ 0)
  (b0 : ∀ y ∈ Set.Icc (0:ℝ) 1, g2 (0, y) ≤ 0) (b1 : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ g2 (1, y)) :
  ∃ z ∈ QQ, g1 z = 0 ∧ g2 z = 0 := by
 let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
 have cl_c : Continuous cl := by fun_prop
 have cl_m : ∀ t, cl t ∈ Set.Icc (0:ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
 let P : (Fin 2 → ℝ) → ℝ × ℝ := fun z => (cl (z 0), cl (z 1))
 have hP : Continuous P := by fun_prop
 have hPm : ∀ z, P z ∈ QQ := fun z => Set.mk_mem_prod (cl_m _) (cl_m _)
 have hg1 : Continuous fun z => g1 (P z) := h1.comp_continuous hP hPm
 have hg2 : Continuous fun z => g2 (P z) := h2.comp_continuous hP hPm
 let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z => ![cl ((P z).1 - g2 (P z)), cl ((P z).2 + g1 (P z))]
 have hf : Continuous f := by
  refine continuous_pi fun i => ?_
  fin_cases i
  ·exact cl_c.comp ((continuous_fst.comp hP).sub hg2)
  ·exact cl_c.comp ((continuous_snd.comp hP).add hg1)
 obtain ⟨z, hz⟩ := exists_fixed_of_bounded f hf 1 (fun x i => by
  have : f x i ∈ Set.Icc (0:ℝ) 1 := by fin_cases i <;> exact cl_m _
  exact abs_le.2 ⟨by linarith [this.1], this.2⟩)
 have z0 : cl ((P z).1 - g2 (P z)) = z 0 := congrFun hz 0
 have z1 : cl ((P z).2 + g1 (P z)) = z 1 := congrFun hz 1
 have m0 : z 0 ∈ Set.Icc (0:ℝ) 1 := z0 ▸ cl_m _
 have m1 : z 1 ∈ Set.Icc (0:ℝ) 1 := z1 ▸ cl_m _
 have cl_id : ∀ t ∈ Set.Icc (0:ℝ) 1, cl t = t := fun t ht => by simp [cl, ht.1, ht.2]
 have hPz : P z = (z 0, z 1) := by simp only [P, cl_id _ m0, cl_id _ m1]
 rw [hPz] at z0 z1
 simp only at z0 z1
 refine ⟨(z 0, z 1), Set.mk_mem_prod m0 m1, ?_, ?_⟩
 ·by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  ·have hz1 : z 1 = 0 := by
    by_contra h0
    have h0 : 0 < z 1 := lt_of_le_of_ne m1.1 (Ne.symm h0)
    have : cl (z 1 + g1 (z 0, z 1)) < z 1 := max_lt h0 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith
   rw [hz1] at h
   linarith [a0 (z 0) m0]
  ·have hz1 : z 1 = 1 := by
    by_contra h0
    have h0 : z 1 < 1 := lt_of_le_of_ne m1.2 h0
    have : z 1 < cl (z 1 + g1 (z 0, z 1)) := lt_max_of_lt_right (lt_min h0 (by linarith))
    linarith
   rw [hz1] at h
   linarith [a1 (z 0) m0]
 ·by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  ·have hz1 : z 0 = 1 := by
    by_contra h0
    have h0 : z 0 < 1 := lt_of_le_of_ne m0.2 h0
    have : z 0 < cl (z 0 - g2 (z 0, z 1)) := lt_max_of_lt_right (lt_min h0 (by linarith))
    linarith
   rw [hz1] at h
   linarith [b1 (z 1) m1]
  ·have hz1 : z 0 = 0 := by
    by_contra h0
    have h0 : 0 < z 0 := lt_of_le_of_ne m0.1 (Ne.symm h0)
    have : cl (z 0 - g2 (z 0, z 1)) < z 0 := max_lt h0 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith
   rw [hz1] at h
   linarith [b0 (z 1) m1]
lemma surj_core {l1 l2 l3 : ℝ × ℝ → ℝ} (h1 : ContinuousOn l1 QQ) (h2 : ContinuousOn l2 QQ) (h3 : ContinuousOn l3 QQ)
  (p1 : ∀ z ∈ QQ, 0 ≤ l1 z) (p2 : ∀ z ∈ QQ, 0 ≤ l2 z) (p3 : ∀ z ∈ QQ, 0 ≤ l3 z)
  (e1 : ∀ y ∈ Set.Icc (0:ℝ) 1, l1 (0, y) = 0) (e2 : ∀ x ∈ Set.Icc (0:ℝ) 1, l2 (x, 0) = 0)
  (e3 : ∀ x ∈ Set.Icc (0:ℝ) 1, l3 (x, 1) = 0) (f2 : ∀ y ∈ Set.Icc (0:ℝ) 1, l2 (1, y) = 0)
  (f3 : ∀ y ∈ Set.Icc (0:ℝ) 1, l3 (1, y) = 0) (hne : ∀ z ∈ QQ, ¬ (l1 z = 0 ∧ l2 z = 0 ∧ l3 z = 0))
  {u1 u2 u3 : ℝ} (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu : 0 < u1 + u2 + u3) :
  ∃ z ∈ QQ, ∃ t : ℝ, 0 < t ∧ l1 z = t * u1 ∧ l2 z = t * u2 ∧ l3 z = t * u3 := by
 rcases (add_nonneg hu2 hu3).lt_or_eq with h | h
 ·obtain ⟨z, hz, k1, k2⟩ := pm (g1 := fun z => u2 * l3 z - u3 * l2 z) (g2 := fun z => l1 z * (u2 + u3) - u1 * (l2 z + l3 z))
   ((continuousOn_const.mul h3).sub (continuousOn_const.mul h2))
   ((h1.mul continuousOn_const).sub (continuousOn_const.mul (h2.add h3)))
   (fun x hx => by
    have m : (x, (0:ℝ)) ∈ QQ := Set.mk_mem_prod hx ⟨le_rfl, zero_le_one⟩
    have := mul_nonneg hu2 (p3 _ m)
    simp only [e2 x hx]; linarith)
   (fun x hx => by
    have m : (x, (1:ℝ)) ∈ QQ := Set.mk_mem_prod hx ⟨zero_le_one, le_rfl⟩
    have := mul_nonneg hu3 (p2 _ m)
    simp only [e3 x hx]; linarith)
   (fun y hy => by
    have m : ((0:ℝ), y) ∈ QQ := Set.mk_mem_prod ⟨le_rfl, zero_le_one⟩ hy
    have := mul_nonneg hu1 (add_nonneg (p2 _ m) (p3 _ m))
    simp only [e1 y hy]; linarith)
   (fun y hy => by
    have m : ((1:ℝ), y) ∈ QQ := Set.mk_mem_prod ⟨zero_le_one, le_rfl⟩ hy
    have := mul_nonneg (p1 _ m) h.le
    simp only [f2 y hy, f3 y hy]; linarith)
  have m2 : l2 z = (l2 z + l3 z) / (u2 + u3) * u2 := by field_simp; linear_combination -k1
  have m3 : l3 z = (l2 z + l3 z) / (u2 + u3) * u3 := by field_simp; linear_combination k1
  have m1 : l1 z = (l2 z + l3 z) / (u2 + u3) * u1 := by field_simp; linear_combination k2
  refine ⟨z, hz, (l2 z + l3 z) / (u2 + u3), ?_, m1, m2, m3⟩
  refine lt_of_le_of_ne (div_nonneg (add_nonneg (p2 _ hz) (p3 _ hz)) h.le) (fun h0 => hne z hz ?_)
  rw [← h0] at m1 m2 m3
  exact ⟨by rw [m1]; ring, by rw [m2]; ring, by rw [m3]; ring⟩
 ·have z2 : u2 = 0 := by linarith
  have z3 : u3 = 0 := by linarith
  have hu1' : 0 < u1 := by linarith
  have m : ((1:ℝ), (0:ℝ)) ∈ QQ := Set.mk_mem_prod ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have k2 := f2 0 ⟨le_rfl, zero_le_one⟩
  have k3 := f3 0 ⟨le_rfl, zero_le_one⟩
  have k1 : 0 < l1 (1, 0) := lt_of_le_of_ne (p1 _ m) (fun h => hne _ m ⟨h.symm, k2, k3⟩)
  exact ⟨(1, 0), m, l1 (1,0) / u1, by positivity, by field_simp, by rw [k2, z2]; ring, by rw [k3, z3]; ring⟩
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g : Fin 3 → ℝ → ℝ → ℝ} {L C : ℝ}
namespace NE
variable (E : NE B c s p q Th I Ix a b d g L C)
include E
lemma g1_ne {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (h : gE g L 1 x y = 0) : y = 0 ∨ x = 1 := by
 by_contra hc
 push Not at hc
 have y0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hc.1)
 have x1 : x < 1 := lt_of_le_of_ne hx.2 hc.2
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 ·rw [gE_rgn r] at h
  have H := E.H
  have : g 1 x 0 < g 1 x y := smono1 (f := fun y => g 1 x y) y0 (fun t ht => ((H.K.F.sol 1).tg.dy (r.down ht.1 ht.2)).mono (ss01 le_rfl hy.2))
   (fun t ht => mul_pos H.K.Bpos (mul_pos (H.K.P.s_pos _ _ (r.down ht.1.le ht.2.le) x1) (H.K.bz_pos (r.down ht.1.le ht.2.le) (ht.2.trans_le hy.2))))
  rw [H.g1_y0 hx.1 hx.2] at this
  linarith
 ·rw [e1, e2, gE_c1] at h; linarith [E.L0]
lemma lin_dx (n0 n1 n2 : ℝ) {u v : ℝ} (r : Rgn u v) :
  HasDerivWithinAt (fun x => gE g L 0 x v * n0 + gE g L 1 x v * n1 + gE g L 2 x v * n2) (c u v * (a 0 u v * n0 + a 1 u v * n1 + a 2 u v * n2))
   (Set.Icc 0 1) u :=
  ((((ext_dx (E.H.K.F.sol 0).tg (cG L 0) r).mul_const n0).add ((ext_dx (E.H.K.F.sol 1).tg (cG L 1) r).mul_const n1)).add
      ((ext_dx (E.H.K.F.sol 2).tg (cG L 2) r).mul_const n2)).congr_deriv (by ring)
lemma lin_dy (n0 n1 n2 : ℝ) {u v : ℝ} (r : Rgn u v) :
  HasDerivWithinAt (fun y => gE g L 0 u y * n0 + gE g L 1 u y * n1 + gE g L 2 u y * n2) (B * s u v * (b 0 u v * n0 + b 1 u v * n1 + b 2 u v * n2))
   (Set.Icc 0 1) v :=
  ((((ext_dy (E.H.K.F.sol 0).tg (cG L 0) r).mul_const n0).add ((ext_dy (E.H.K.F.sol 1).tg (cG L 1) r).mul_const n1)).add
      ((ext_dy (E.H.K.F.sol 2).tg (cG L 2) r).mul_const n2)).congr_deriv (by ring)
lemma gT_ne {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (h : 1/2 * gE g L 0 x y - √3/2 * gE g L 2 x y = 0) :
  y = 1 ∨ x = 1 := by
 by_contra hc
 push Not at hc
 have y1 : y < 1 := lt_of_le_of_ne hy.2 hc.1
 have x1 : x < 1 := lt_of_le_of_ne hx.2 hc.2
 have r := rgn_lt hx.1 hx.2 hy.1 y1
 have H := E.H
 have hx' := max_deriv (E.lin_dx (1/2) 0 (-(√3/2)) r) hx (fun z hz => by
  have := (E.chG hz hy).2.2
  linarith) (z := 1) ⟨zero_le_one, le_rfl⟩
 have hy' := max_deriv (E.lin_dy (1/2) 0 (-(√3/2)) r) hy (fun z hz => by
  have := (E.chG hx hz).2.2
  linarith) (z := 1) ⟨zero_le_one, le_rfl⟩
 have hc' := H.K.P.c_pos _ _ r
 have hs' := mul_pos H.K.Bpos (H.K.P.s_pos _ _ r x1)
 obtain ⟨t1, t2, t3⟩ := H.K.t r
 rw [cmb_n3] at t1 t2 t3
 have ea : 1/2 * a 0 x y - √3/2 * a 2 x y = 0 := by
  refine le_antisymm ?_ t2
  by_contra hh; push Not at hh
  have := mul_pos (mul_pos (sub_pos.2 x1) hc') hh
  linarith
 have eb : 1/2 * b 0 x y - √3/2 * b 2 x y = 0 := by
  refine le_antisymm ?_ t1
  by_contra hh; push Not at hh
  have := mul_pos (mul_pos (sub_pos.2 y1) hs') hh
  linarith
 have R := H.K.F.rot r
 have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
 set t := 1/2 * d 0 x y - √3/2 * d 2 x y with ht
 have e0 : 1/2 = t * d 0 x y := by linear_combination (-1/2) * R.r00 + √3/2 * R.r02 + a 0 x y * ea + b 0 x y * eb
 have := mul_nonpos_of_nonpos_of_nonneg t3 (H.K.d0_nn r)
 linarith
lemma g0_ne {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (h : gE g L 0 x y = 0) : x = 0 := by
 by_contra hc
 have x0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hc)
 have r := rgn_pos x0 hx.2 hy.1 hy.2
 have H := E.H
 have x1 : x < 1 := by
  refine lt_of_le_of_ne hx.2 (fun h1 => ?_)
  rw [h1, E.gE_x1 0 hy] at h; linarith [H.v0_pos]
 have y1 : y < 1 := by
  refine lt_of_le_of_ne hy.2 (fun h1 => ?_)
  rw [gE_rgn r, h1] at h; linarith [H.g0_y1 x0 hx.2]
 have da : a 0 x y = 0 := by
  have := max_deriv0 (E.lin_dx (-1) 0 0 r) x0 x1 (fun z hz => by
   have := (E.chG hz hy).1
   simp only [h]; linarith)
  rcases mul_eq_zero.1 this with h | h
  ·linarith [H.K.P.c_pos _ _ r]
  ·linarith
 have db : b 0 x y = 0 := by
  rcases hy.1.lt_or_eq with y0 | y0
  ·have := max_deriv0 (E.lin_dy (-1) 0 0 r) y0 y1 (fun z hz => by
    have := (E.chG hx hz).1
    simp only [h]; linarith)
   rcases mul_eq_zero.1 this with h | h
   ·linarith [mul_pos H.K.Bpos (H.K.P.s_pos _ _ r x1)]
   ·linarith
  ·rw [← y0]; exact (H.K.dz0 hx.1 hx.2).2.2.2.1
 have R := H.K.F.rot r
 have h1 := R.r00
 have h2 := H.K.d0_nn r
 have h3 := R.cdd
 have h4 := H.K.dt_neg r y1
 rw [cmb_n3] at h4
 rw [da, db] at h1
 have e0 : d 0 x y = 1 := by nlinarith
 rw [e0] at h3 h4
 have e2 : d 2 x y = 0 := by nlinarith [sq_nonneg (d 1 x y), sq_nonneg (d 2 x y)]
 rw [e2] at h4
 linarith
end NE
end
noncomputable section
open Topology Finset
def dK : Fin 3 → ℝ := ![0, 1/√3, √2/√3]
def eD (d : Fin 3 → ℝ → ℝ → ℝ) (k : Fin 3) (x y : ℝ) : ℝ := ext (d k) (dK k) x y
lemma eD_rgn {d : Fin 3 → ℝ → ℝ → ℝ} {x y : ℝ} (hr : Rgn x y) (k : Fin 3) : eD d k x y = d k x y := ext_rgn hr
lemma eD_c0 (d : Fin 3 → ℝ → ℝ → ℝ) : eD d 0 0 1 = 0 := by simp [eD, ext_corner, dK]
lemma eD_c1 (d : Fin 3 → ℝ → ℝ → ℝ) : eD d 1 0 1 = 1/√3 := by simp [eD, ext_corner, dK]
lemma eD_c2 (d : Fin 3 → ℝ → ℝ → ℝ) : eD d 2 0 1 = √2/√3 := by simp [eD, ext_corner, dK]
lemma s33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma s3p : 0 < √3 := by positivity
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g a' b' d' g' : Fin 3 → ℝ → ℝ → ℝ} {L C : ℝ}
namespace DF
variable (K : DF B c s p q Th I Ix a b d g)
include K
lemma ec (k : Fin 3) : ContinuousOn (fun z : ℝ × ℝ => eD d k z.1 z.2) QQ := by
 obtain ⟨C, hC, h⟩ := K.corner.2
 refine ext_cont (K.F.sol k).td.cont hC (fun x y hr => ?_)
 obtain ⟨h0, h1, h2⟩ := h x y hr
 fin_cases k
 ·simpa [dK] using h0
 ·simpa [dK] using h1
 ·simpa [dK] using h2
lemma ch {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
  0 ≤ eD d 0 x y ∧ 0 ≤ eD d 1 x y ∧ 1/2 * eD d 0 x y + √2/2 * eD d 1 x y - 1/2 * eD d 2 x y ≤ 0 ∧
   eD d 0 x y ^ 2 + eD d 1 x y ^ 2 + eD d 2 x y ^ 2 = 1 := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 ·simp only [eD_rgn r]
  have := (K.t r).2.2
  rw [cmb_nD] at this
  exact ⟨(K.w r).2.2, (K.z r).2.2, this, by linear_combination (K.F.rot r).cdd⟩
 ·rw [e1, e2, eD_c0, eD_c1, eD_c2]
  have := s33; have := s22; have := s3p
  refine ⟨le_rfl, by positivity, le_of_eq (by ring), ?_⟩
  field_simp
  nlinarith
lemma e0_iff {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) : eD d 0 x y = 0 ↔ x = 0 := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 ·rw [eD_rgn r]
  constructor
  ·intro h
   by_contra hc
   have x0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hc)
   have r0 : Rgn (x/2) y := rgn_pos (by linarith) (by linarith [hx.2]) hy.1 hy.2
   have h1 := K.L1 r0 (by linarith : x / 2 < x) hx.2
   rw [h, zero_div] at h1
   have := div_nonneg (K.w r0).2.2 (K.d2_pos r0).le
   linarith
  ·rintro rfl
   have y1 : y < 1 := by rcases r.2.2.2.2 with h | h; exacts [absurd h (lt_irrefl _), h]
   exact (K.F.side0 K.P hy.1 y1).2.2.1
 ·subst e1 e2; simp [eD_c0]
lemma e1_iff {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) : eD d 1 x y = 0 ↔ (y = 0 ∨ x = 1) := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 ·rw [eD_rgn r]
  constructor
  ·intro h
   by_contra hc
   push Not at hc
   have := K.Hy (rgn_x0 hx.1 hx.2) r (lt_of_le_of_ne hx.2 hc.2) (lt_of_le_of_ne hy.1 (Ne.symm hc.1))
   rw [(K.dz0 hx.1 hx.2).2.2.1, h] at this
   exact lt_irrefl _ this
  ·rintro (rfl | rfl)
   ·exact (K.dz0 hx.1 hx.2).2.2.1
   ·exact (K.vertex hy.1 hy.2).2.1
 ·subst e1 e2
  rw [eD_c1]
  have := s3p
  constructor
  ·intro h; have : 0 < 1/√3 := by positivity
   linarith
  ·rintro (h | h) <;> norm_num at h
lemma eT_iff {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
  1/2 * eD d 0 x y + √2/2 * eD d 1 x y - 1/2 * eD d 2 x y = 0 ↔ (y = 1 ∨ x = 1) := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩
 swap
 ·subst e1 e2
  rw [eD_c0, eD_c1, eD_c2]
  exact ⟨fun _ => Or.inl rfl, fun _ => by ring⟩
 constructor
 ·intro h
  by_contra hc
  push Not at hc
  have y1 : y < 1 := lt_of_le_of_ne hy.2 hc.1
  have x1 : x < 1 := lt_of_le_of_ne hx.2 hc.2
  have dx : HasDerivWithinAt (fun x => 1/2 * eD d 0 x y + √2/2 * eD d 1 x y - 1/2 * eD d 2 x y) (c x y * (1/2 * a 0 x y + √2/2 * a 1 x y - 1/2 * a 2 x y)) (Set.Icc 0 1) x :=
   ((((ext_dx (K.F.sol 0).td (dK 0) r).const_mul (1/2)).add ((ext_dx (K.F.sol 1).td (dK 1) r).const_mul (√2/2))).sub
    ((ext_dx (K.F.sol 2).td (dK 2) r).const_mul (1/2))).congr_deriv (by ring)
  have dy : HasDerivWithinAt (fun y => 1/2 * eD d 0 x y + √2/2 * eD d 1 x y - 1/2 * eD d 2 x y) (B * s x y * (1/2 * b 0 x y + √2/2 * b 1 x y - 1/2 * b 2 x y)) (Set.Icc 0 1) y :=
   ((((ext_dy (K.F.sol 0).td (dK 0) r).const_mul (1/2)).add ((ext_dy (K.F.sol 1).td (dK 1) r).const_mul (√2/2))).sub
    ((ext_dy (K.F.sol 2).td (dK 2) r).const_mul (1/2))).congr_deriv (by ring)
  have hx' := max_deriv dx hx (fun z hz => by rw [h]; exact (K.ch hz hy).2.2.1) (z := 1) ⟨zero_le_one, le_rfl⟩
  have hy' := max_deriv dy hy (fun z hz => by rw [h]; exact (K.ch hx hz).2.2.1) (z := 1) ⟨zero_le_one, le_rfl⟩
  have hc' := K.P.c_pos _ _ r
  have hs' := mul_pos K.Bpos (K.P.s_pos _ _ r x1)
  obtain ⟨t1, t2, t3⟩ := K.t r
  have hd := h
  simp only [eD_rgn r] at hd
  have nn := K.F.sc_norm nD r
  rw [cmb_nD] at t1 t2
  rw [cmb_nD, cmb_nD, cmb_nD] at nn
  have ea : 1/2 * a 0 x y + √2/2 * a 1 x y - 1/2 * a 2 x y = 0 := by
   refine le_antisymm ?_ t2
   by_contra hh; push Not at hh
   have := mul_pos (mul_pos (sub_pos.2 x1) hc') hh
   linarith
  have eb : 1/2 * b 0 x y + √2/2 * b 1 x y - 1/2 * b 2 x y = 0 := by
   refine le_antisymm ?_ t1
   by_contra hh; push Not at hh
   have := mul_pos (mul_pos (sub_pos.2 y1) hs') hh
   linarith
  rw [ea, eb, hd] at nn
  simp [nD] at nn
  have := s22
  nlinarith
 ·simp only [eD_rgn r]
  have := s22
  rintro (rfl | rfl)
  ·have x0 : 0 < x := by rcases r.2.2.2.2 with h | h; exacts [h, absurd h (lt_irrefl _)]
   obtain ⟨h0, h1, h2⟩ := K.corner.1 x x0 hx.2
   have R := (K.F.rot r).cbd
   rw [h0, h1, h2] at R
   linear_combination R
  ·obtain ⟨h0, h1, h2⟩ := K.vertex hy.1 hy.2
   rw [h0, h1, h2]; ring
lemma ev {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) : eD d 0 1 y = √2/2 ∧ eD d 1 1 y = 0 ∧ eD d 2 1 y = √2/2 := by
 have r := rgn_pos one_pos le_rfl hy.1 hy.2
 rw [eD_rgn r, eD_rgn r, eD_rgn r]
 exact K.vertex hy.1 hy.2
lemma injD {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
  (h : ∀ k, eD d k x y = eD d k x' y') : (x = 1 ∧ x' = 1) ∨ (x = x' ∧ y = y') := by
 rcases qq_cases hx.1 hx.2 hy.1 hy.2 with r | ⟨e1, e2⟩ <;> rcases qq_cases hx'.1 hx'.2 hy'.1 hy'.2 with r' | ⟨e1', e2'⟩
 ·simp only [eD_rgn r, eD_rgn r'] at h
  exact (K.inj r r' (h 0) (h 1) (h 2)).symm
 ·subst e1' e2'
  have h0 := h 0; have h1 := h 1
  rw [eD_rgn r, eD_c0] at h0
  rw [eD_rgn r, eD_c1] at h1
  exact (K.ne_corner r h0 h1).elim
 ·subst e1 e2
  have h0 := h 0; have h1 := h 1
  rw [eD_rgn r', eD_c0] at h0
  rw [eD_rgn r', eD_c1] at h1
  exact (K.ne_corner r' h0.symm h1.symm).elim
 ·exact Or.inr ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
end DF
lemma sq_cmp {a0 a1 a2 b0 b1 b2 X Y D0 D1 D2 e : ℝ} (haa : a0*a0+a1*a1+a2*a2 = 1) (hbb : b0*b0+b1*b1+b2*b2 = 1)
  (hab : a0*b0+a1*b1+a2*b2 = 0) (h0 : |D0 - X*a0 - Y*b0| ≤ e) (h1 : |D1 - X*a1 - Y*b1| ≤ e) (h2 : |D2 - X*a2 - Y*b2| ≤ e) :
  |√(D0^2+D1^2+D2^2) - √(X^2+Y^2)| ≤ 2*e := by
 have he : 0 ≤ e := (abs_nonneg _).trans h0
 let v : Sp := !₂[D0, D1, D2]
 let w : Sp := !₂[X*a0+Y*b0, X*a1+Y*b1, X*a2+Y*b2]
 have hv : ‖v‖ = √(D0^2+D1^2+D2^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [v]
 have hw : ‖w‖ = √(X^2+Y^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp only [w, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination X^2 * haa + Y^2 * hbb + 2*X*Y*hab
 have hd : ‖v - w‖ ≤ 2*e := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [v, w, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val]
  have k0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have k1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have k2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [sq_nonneg e]
 rw [← hv, ← hw]
 exact (abs_norm_sub_norm_le v w).trans hd
end
noncomputable section
open Topology Finset
variable {B : ℝ} {c s p q Th I Ix : ℝ → ℝ → ℝ} {a b d g a' b' d' g' : Fin 3 → ℝ → ℝ → ℝ} {L C : ℝ}
lemma T1.three {f fx fy : Fin 3 → ℝ → ℝ → ℝ} (h : ∀ k, T1 (f k) (fx k) (fy k)) {r : ℝ} (hr : 0 < r) :
  ∃ C : ℝ, 0 < C ∧ ∀ x y x' y', Reg r x y → Reg r x' y' → ∀ k,
   |f k x' y' - f k x y - (x'-x)*fx k x y - (y'-y)*fy k x y| ≤ C*(|x'-x|+|y'-y|)^2 := by
 choose C hC H using fun k => h k r hr
 refine ⟨C 0 + C 1 + C 2, by linarith [hC 0, hC 1, hC 2], fun x y x' y' h1 h2 k => (H k x y x' y' h1 h2).trans ?_⟩
 have : 0 ≤ (|x'-x|+|y'-y|)^2 := by positivity
 refine mul_le_mul_of_nonneg_right ?_ this
 fin_cases k <;> simp <;> linarith [hC 0, hC 1, hC 2]
lemma QQ_compact : IsCompact QQ := isCompact_Icc.prod isCompact_Icc
theorem loc_cmp (E : NE B c s p q Th I Ix a b d g L C) (K : DF B c s p q Th I Ix a' b' d' g') {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
  ∃ δ > 0, ∀ x y x' y', Reg r x y → x ≤ 1 - r → Reg r x' y' → |x' - x| + |y' - y| < δ →
   √((g 0 x' y' - g 0 x y)^2 + (g 1 x' y' - g 1 x y)^2 + (g 2 x' y' - g 2 x y)^2) ≤
    (1+ε) * √((d' 0 x' y' - d' 0 x y)^2 + (d' 1 x' y' - d' 1 x y)^2 + (d' 2 x' y' - d' 2 x y)^2) ∧
   √((d' 0 x' y' - d' 0 x y)^2 + (d' 1 x' y' - d' 1 x y)^2 + (d' 2 x' y' - d' 2 x y)^2) ≤
    (1+ε) * √((g 0 x' y' - g 0 x y)^2 + (g 1 x' y' - g 1 x y)^2 + (g 2 x' y' - g 2 x y)^2) := by
 obtain ⟨C1, hC1, H1⟩ := T1.three (fun k => (K.F.sol k).td) hr
 obtain ⟨C2, hC2, H2⟩ := T1.three (fun k => (E.H.K.F.sol k).tg) hr
 have hB := K.Bpos
 set A : Set (ℝ × ℝ) := {z | z ∈ QQ ∧ z.1 ≤ 1 - r ∧ r ≤ max z.1 (1 - z.2)} with hA
 have hAc : IsCompact A := by
  refine QQ_compact.of_isClosed_subset ?_ (fun z hz => hz.1)
  refine IsClosed.inter (isClosed_Icc.prod isClosed_Icc) (IsClosed.inter ?_ ?_)
  ·exact isClosed_le continuous_fst continuous_const
  ·exact isClosed_le continuous_const (continuous_fst.max (continuous_const.sub continuous_snd))
 have rgA : ∀ z ∈ A, Rgn z.1 z.2 := fun z hz =>
  Reg.rgn (r := r) ⟨(Set.mem_prod.1 hz.1).1.1, (Set.mem_prod.1 hz.1).1.2, (Set.mem_prod.1 hz.1).2.1, (Set.mem_prod.1 hz.1).2.2, hz.2.2⟩ hr
 have hcont : ContinuousOn (fun z : ℝ × ℝ => min (c z.1 z.2) (B * s z.1 z.2)) A :=
  ((K.P.lc.cont).mono rgA).inf (continuousOn_const.mul ((K.P.ls.cont).mono rgA))
 obtain ⟨m, hm, hmin⟩ := hAc.exists_forall_le' hcont (a := 0) (fun z hz => by
  have r1 := rgA z hz
  exact lt_min (K.P.c_pos _ _ r1) (mul_pos hB (K.P.s_pos _ _ r1 (by linarith [hz.2.1]))))
 set κ := ε / (2 + ε) with hκ
 have κ0 : 0 < κ := by positivity
 have κ1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; linarith
 have κe : (1+ε) * (1-κ) = 1 + κ := by rw [hκ]; field_simp; ring
 set C := C1 + C2
 have hC : 0 < C := by positivity
 refine ⟨κ * m / (4 * C), by positivity, fun x y x' y' h1 h2 h3 h4 => ?_⟩
 have r1 : Rgn x y := h1.rgn hr
 have hz := hmin (x, y) ⟨Set.mk_mem_prod ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2.1⟩, h2, h1.2.2.2.2⟩
 have mc : m ≤ c x y := hz.trans (min_le_left _ _)
 have ms : m ≤ B * s x y := hz.trans (min_le_right _ _)
 set t := |x' - x| + |y' - y| with ht
 have t0 : 0 ≤ t := by positivity
 set X := (x' - x) * c x y
 set Y := (y' - y) * (B * s x y)
 have q1 : m / 2 * t ≤ √(X^2+Y^2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have k1 : m^2 * (x'-x)^2 ≤ X^2 := by
   have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le mc 2) (sq_nonneg (x'-x))
   simp only [X]; nlinarith
  have k2 : m^2 * (y'-y)^2 ≤ Y^2 := by
   have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le ms 2) (sq_nonneg (y'-y))
   simp only [Y]; nlinarith
  have k3 : t^2 ≤ 2 * ((x'-x)^2 + (y'-y)^2) := by
   rw [ht, ← sq_abs (x'-x), ← sq_abs (y'-y)]
   nlinarith [sq_nonneg (|x'-x| - |y'-y|)]
  have k4 := mul_le_mul_of_nonneg_left k3 (sq_nonneg m)
  have k5 : 0 ≤ X^2+Y^2 := by positivity
  nlinarith
 have q0 : 0 ≤ √(X^2+Y^2) := Real.sqrt_nonneg _
 have small : 2 * (C * t^2) ≤ κ * √(X^2+Y^2) := by
  have k1 : t * (4 * C) ≤ κ * m := by
   have := h4.le
   rwa [le_div_iff₀ (by positivity)] at this
  have k2 := mul_le_mul_of_nonneg_right k1 t0
  have k3 := mul_le_mul_of_nonneg_left q1 κ0.le
  nlinarith
 have sq0 : 0 ≤ t^2 := by positivity
 have RD := K.F.rot r1
 have RF := E.H.K.F.rot r1
 have e1 := H1 x y x' y' h1 h3
 have e2 := H2 x y x' y' h1 h3
 have c1 : C1 * t^2 ≤ C * t^2 := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) sq0
 have c2 : C2 * t^2 ≤ C * t^2 := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) sq0
 have nD := sq_cmp (X := X) (Y := Y) (e := C * t^2) (D0 := d' 0 x' y' - d' 0 x y) (D1 := d' 1 x' y' - d' 1 x y) (D2 := d' 2 x' y' - d' 2 x y)
  RD.caa RD.cbb RD.cab
  (by refine le_trans (le_of_eq ?_) ((e1 0).trans c1); congr 1; simp only [X, Y]; ring)
  (by refine le_trans (le_of_eq ?_) ((e1 1).trans c1); congr 1; simp only [X, Y]; ring)
  (by refine le_trans (le_of_eq ?_) ((e1 2).trans c1); congr 1; simp only [X, Y]; ring)
 have nF := sq_cmp (X := X) (Y := Y) (e := C * t^2) (D0 := g 0 x' y' - g 0 x y) (D1 := g 1 x' y' - g 1 x y) (D2 := g 2 x' y' - g 2 x y)
  RF.caa RF.cbb RF.cab
  (by refine le_trans (le_of_eq ?_) ((e2 0).trans c2); congr 1; simp only [X, Y]; ring)
  (by refine le_trans (le_of_eq ?_) ((e2 1).trans c2); congr 1; simp only [X, Y]; ring)
  (by refine le_trans (le_of_eq ?_) ((e2 2).trans c2); congr 1; simp only [X, Y]; ring)
 have nD' := abs_le.1 (nD.trans small)
 have nF' := abs_le.1 (nF.trans small)
 set q := √(X^2+Y^2)
 have fin : ∀ u v : ℝ, u ≤ (1 + κ) * q → (1 - κ) * q ≤ v → u ≤ (1+ε) * v := by
  intro u v hu hv
  have := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1 + ε)
  rw [← mul_assoc, κe] at this
  linarith
 exact ⟨fin _ _ (by linarith [nF'.2]) (by linarith [nD'.1]), fin _ _ (by linarith [nD'.2]) (by linarith [nF'.1])⟩
theorem li_core {U V : ℝ × ℝ → Sp} (hU : ContinuousOn U QQ)
  (loc : ∀ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ QQ, ∀ w ∈ QQ, z.1 ≤ 1 - r → r ≤ max z.1 (1 - z.2) → w.1 ≤ 1 - r → r ≤ max w.1 (1 - w.2) →
   |w.1 - z.1| + |w.2 - z.2| < δ → ‖V w - V z‖ ≤ (1+ε) * ‖U w - U z‖)
  (inj : ∀ z ∈ QQ, ∀ w ∈ QQ, U z = U w → (z.1 = 1 ∧ w.1 = 1) ∨ z = w)
  (hx1 : ∀ z ∈ QQ, z.1 = 1 → U z = U (1, 0)) {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
  ∃ δ > 0, ∀ z ∈ QQ, ∀ w ∈ QQ, η ≤ ‖U z - U (1, 0)‖ → η ≤ ‖U z - U (0, 1)‖ → η ≤ ‖U w - U (1, 0)‖ → η ≤ ‖U w - U (0, 1)‖ →
   ‖U w - U z‖ < δ → ‖V w - V z‖ ≤ (1+ε) * ‖U w - U z‖ := by
 set A : Set (ℝ × ℝ) := QQ ∩ {z | η ≤ min ‖U z - U (1, 0)‖ ‖U z - U (0, 1)‖} with hA
 have QQc : IsClosed QQ := isClosed_Icc.prod isClosed_Icc
 have hAc : IsCompact A := by
  refine QQ_compact.of_isClosed_subset ?_ Set.inter_subset_left
  exact ((hU.sub continuousOn_const).norm.inf (hU.sub continuousOn_const).norm).preimage_isClosed_of_isClosed QQc isClosed_Ici
 have nx1 : ∀ z ∈ A, z.1 < 1 := fun z hz => by
  refine lt_of_le_of_ne (Set.mem_prod.1 hz.1).1.2 (fun h => ?_)
  have := (show η ≤ min ‖U z - U (1, 0)‖ ‖U z - U (0, 1)‖ from hz.2).trans (min_le_left _ _)
  rw [hx1 z hz.1 h, sub_self, norm_zero] at this
  linarith
 obtain ⟨r, hr, hrA⟩ := hAc.exists_forall_le' (f := fun z : ℝ × ℝ => min (1 - z.1) (max z.1 (1 - z.2))) (by fun_prop) (a := 0) (fun z hz => by
  refine lt_min (by linarith [nx1 z hz]) ?_
  by_contra hh; push Not at hh
  have h1 := (le_max_left _ _).trans hh
  have h2 := (le_max_right _ _).trans hh
  have m := Set.mem_prod.1 hz.1
  have : z = (0, 1) := Prod.ext (le_antisymm h1 m.1.1) (le_antisymm m.2.2 (by linarith))
  have h3 := (show η ≤ min ‖U z - U (1, 0)‖ ‖U z - U (0, 1)‖ from hz.2).trans (min_le_right _ _)
  rw [this, sub_self, norm_zero] at h3
  linarith)
 obtain ⟨δ1, hδ1, H⟩ := loc r hr ε hε
 set A2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (A ×ˢ A) ∩ {w | δ1 ≤ |w.2.1 - w.1.1| + |w.2.2 - w.1.2|} with hA2
 have hA2c : IsCompact A2 := (hAc.prod hAc).inter_right (isClosed_le continuous_const (by fun_prop))
 have hUA : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ‖U w.2 - U w.1‖) A2 := by
  refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
  ·exact hU.comp continuousOn_snd (fun w hw => (Set.mem_prod.1 hw.1).2.1)
  ·exact hU.comp continuousOn_fst (fun w hw => (Set.mem_prod.1 hw.1).1.1)
 obtain ⟨δ, hδ, hδA⟩ := hA2c.exists_forall_le' hUA (a := 0) (fun w hw => by
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  obtain ⟨m1, m2⟩ := Set.mem_prod.1 hw.1
  rcases inj _ m2.1 _ m1.1 h with h1 | h1
  ·exact absurd h1.1 (nx1 _ m2).ne
  ·have := hw.2
   simp only [Set.mem_setOf_eq, h1, sub_self, abs_zero, add_zero] at this
   linarith)
 refine ⟨δ, hδ, fun z hz w hw h1 h2 h3 h4 h5 => ?_⟩
 have zA : z ∈ A := ⟨hz, le_min h1 h2⟩
 have wA : w ∈ A := ⟨hw, le_min h3 h4⟩
 have rz := hrA z zA
 have rw' := hrA w wA
 refine H z hz w hw ?_ (rz.trans (min_le_right _ _)) ?_ (rw'.trans (min_le_right _ _)) ?_
 ·linarith [rz.trans (min_le_left _ _)]
 ·linarith [rw'.trans (min_le_left _ _)]
 ·by_contra hh
  push Not at hh
  have := hδA (z, w) ⟨Set.mk_mem_prod zA wA, hh⟩
  simp only at this
  linarith
end
noncomputable section
open Topology Finset
def vD (u0 u1 u2 : ℝ) : Sp := !₂[(u0+u2)*(√2/2), (u2-u0)*(√2/2), u1]
def vF (u0 u1 u2 : ℝ) : Sp := !₂[u0*(√2/2)+u1*(√3/3)+u2*(√2*√3/6), -(u0*(√2/2))+u1*(√3/3)+u2*(√2*√3/6), u1*(√3/3)-2*(u2*(√2*√3/6))]
lemma vD_0 (u0 u1 u2 : ℝ) : vD u0 u1 u2 0 = (u0+u2)*(√2/2) := by simp [vD]
lemma vD_1 (u0 u1 u2 : ℝ) : vD u0 u1 u2 1 = (u2-u0)*(√2/2) := by simp [vD]
lemma vD_2 (u0 u1 u2 : ℝ) : vD u0 u1 u2 2 = u1 := by simp [vD]
lemma vF_0 (u0 u1 u2 : ℝ) : vF u0 u1 u2 0 = u0*(√2/2)+u1*(√3/3)+u2*(√2*√3/6) := by simp [vF]
lemma vF_1 (u0 u1 u2 : ℝ) : vF u0 u1 u2 1 = -(u0*(√2/2))+u1*(√3/3)+u2*(√2*√3/6) := by simp [vF]
lemma vF_2 (u0 u1 u2 : ℝ) : vF u0 u1 u2 2 = u1*(√3/3)-2*(u2*(√2*√3/6)) := by simp [vF]
lemma sp_ext {u v : Sp} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
 ext k; fin_cases k; exacts [h0, h1, h2]
lemma sp_nsq (u : Sp) : ‖u‖^2 = u 0^2 + u 1^2 + u 2^2 := by
 rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
lemma sp_n (u : Sp) : ‖u‖ = √(u 0^2 + u 1^2 + u 2^2) := by rw [← sp_nsq, Real.sqrt_sq (norm_nonneg _)]
lemma sp_inner (u v : Sp) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
 rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
lemma vD_sub (u0 u1 u2 v0 v1 v2 : ℝ) : ‖vD u0 u1 u2 - vD v0 v1 v2‖ = √((u0-v0)^2+(u1-v1)^2+(u2-v2)^2) := by
 rw [sp_n]; congr 1
 simp only [PiLp.sub_apply, vD_0, vD_1, vD_2]
 have := s22
 linear_combination ((u0-v0)^2+(u2-v2)^2)/2 * this
lemma vD_norm (u0 u1 u2 : ℝ) : ‖vD u0 u1 u2‖ = √(u0^2+u1^2+u2^2) := by
 rw [sp_n]; congr 1
 simp only [vD_0, vD_1, vD_2]
 linear_combination (u0^2+u2^2)/2 * s22
lemma vF_inner (u0 u1 u2 v0 v1 v2 : ℝ) : inner ℝ (vF u0 u1 u2) (vF v0 v1 v2) = u0*v0+u1*v1+u2*v2 := by
 rw [sp_inner]
 simp only [vF_0, vF_1, vF_2]
 linear_combination (u0*v0/2 + u2*v2*√3*√3/6) * s22 + (u1*v1/3 + u2*v2/3) * s33
lemma vF_norm (u0 u1 u2 : ℝ) : ‖vF u0 u1 u2‖ = √(u0^2+u1^2+u2^2) := by
 rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, vF_inner]; congr 1; ring
lemma vF_sub' (u0 u1 u2 v0 v1 v2 : ℝ) : vF u0 u1 u2 - vF v0 v1 v2 = vF (u0-v0) (u1-v1) (u2-v2) := by
 apply sp_ext <;> simp only [PiLp.sub_apply, vF_0, vF_1, vF_2] <;> ring
lemma vF_sub (u0 u1 u2 v0 v1 v2 : ℝ) : ‖vF u0 u1 u2 - vF v0 v1 v2‖ = √((u0-v0)^2+(u1-v1)^2+(u2-v2)^2) := by
 rw [vF_sub', vF_norm]
lemma cont_toSp {s : Set (ℝ × ℝ)} {f0 f1 f2 : ℝ × ℝ → ℝ} (h0 : ContinuousOn f0 s) (h1 : ContinuousOn f1 s) (h2 : ContinuousOn f2 s) :
  ContinuousOn (fun z => (!₂[f0 z, f1 z, f2 z] : Sp)) s := by
 refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
 fin_cases k; exacts [h0, h1, h2]
structure Patch (D f N : ℝ × ℝ → Sp) : Prop where
 cD : ContinuousOn D QQ
 cf : ContinuousOn f QQ
 cN : ContinuousOn N QQ
 nD : ∀ z ∈ QQ, ‖D z‖ = 1
 nN : ∀ z ∈ QQ, ‖N z‖ = 1
 chD : ∀ z ∈ QQ, D z 1 ≤ D z 0 ∧ D z 2 ≤ D z 1 ∧ 0 ≤ D z 2
 chf : ∀ z ∈ QQ, f z 1 ≤ f z 0 ∧ f z 2 ≤ f z 1 ∧ 0 ≤ f z 0 + f z 1 + f z 2
 chN : ∀ z ∈ QQ, N z 1 ≤ N z 0 ∧ N z 2 ≤ N z 1 ∧ 0 ≤ N z 0 + N z 1 + N z 2
 surD : ∀ u : Sp, ‖u‖ = 1 → u 1 ≤ u 0 → u 2 ≤ u 1 → 0 ≤ u 2 → ∃ z ∈ QQ, D z = u
 surf : ∀ u : Sp, u ≠ 0 → u 1 ≤ u 0 → u 2 ≤ u 1 → 0 ≤ u 0 + u 1 + u 2 → ∃ z ∈ QQ, ∃ t : ℝ, 0 < t ∧ u = t • f z
 supp : ∀ z ∈ QQ, ∀ w ∈ QQ, inner ℝ (f w) (N z) ≤ inner ℝ (f z) (N z)
 hpos : ∀ z ∈ QQ, 0 < inner ℝ (f z) (N z)
 w01 : ∀ z ∈ QQ, D z 0 = D z 1 ↔ f z 0 = f z 1
 w12 : ∀ z ∈ QQ, D z 1 = D z 2 ↔ f z 1 = f z 2
 w2 : ∀ z ∈ QQ, D z 2 = 0 ↔ f z 0 + f z 1 + f z 2 = 0
 inj : ∀ z ∈ QQ, ∀ w ∈ QQ, D z = D w ↔ f z = f w
 li1 : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ QQ, ∀ w ∈ QQ, η ≤ ‖D z - D (1, 0)‖ → η ≤ ‖D z - D (0, 1)‖ → η ≤ ‖D w - D (1, 0)‖ → η ≤ ‖D w - D (0, 1)‖ →
   ‖D w - D z‖ < δ → ‖f w - f z‖ ≤ (1+ε) * ‖D w - D z‖
 li2 : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ QQ, ∀ w ∈ QQ, η ≤ ‖f z - f (1, 0)‖ → η ≤ ‖f z - f (0, 1)‖ → η ≤ ‖f w - f (1, 0)‖ → η ≤ ‖f w - f (0, 1)‖ →
   ‖f w - f z‖ < δ → ‖D w - D z‖ ≤ (1+ε) * ‖f w - f z‖
set_option maxHeartbeats 4000000 in
theorem exists_patch : ∃ D f N : ℝ × ℝ → Sp, Patch D f N := by
 obtain ⟨B, c, s, p, q, Th, I, Ix, a, b, d, g, H⟩ := exists_NG
 obtain ⟨L, C, E⟩ := H.exists_NE
 obtain ⟨a', b', d', g', K⟩ := H.K.P.exists_DF
 have h2 := s22; have p2 := s2p; have h3 := s33; have p3 := s3p
 let D : ℝ × ℝ → Sp := fun z => vD (eD d' 0 z.1 z.2) (eD d' 1 z.1 z.2) (eD d' 2 z.1 z.2)
 let f : ℝ × ℝ → Sp := fun z => vF (gE g L 0 z.1 z.2) (gE g L 1 z.1 z.2) (gE g L 2 z.1 z.2)
 let N : ℝ × ℝ → Sp := fun z => vF (gE d 1 0 z.1 z.2) (gE d 1 1 z.1 z.2) (gE d 1 2 z.1 z.2)
 have mem : ∀ z ∈ QQ, z.1 ∈ Set.Icc (0:ℝ) 1 ∧ z.2 ∈ Set.Icc (0:ℝ) 1 := fun z hz => Set.mem_prod.1 hz
 have cD : ContinuousOn D QQ := cont_toSp (((K.ec 0).add (K.ec 2)).mul continuousOn_const) (((K.ec 2).sub (K.ec 0)).mul continuousOn_const) (K.ec 1)
 have cF : ∀ {u0 u1 u2 : ℝ × ℝ → ℝ}, ContinuousOn u0 QQ → ContinuousOn u1 QQ → ContinuousOn u2 QQ → ContinuousOn (fun z => vF (u0 z) (u1 z) (u2 z)) QQ := by
  intro u0 u1 u2 h0 h1 h2
  exact cont_toSp (((h0.mul continuousOn_const).add (h1.mul continuousOn_const)).add (h2.mul continuousOn_const))
   (((h0.mul continuousOn_const).neg.add (h1.mul continuousOn_const)).add (h2.mul continuousOn_const))
   ((h1.mul continuousOn_const).sub (continuousOn_const.mul (h2.mul continuousOn_const)))
 have cf : ContinuousOn f QQ := cF (E.gc 0) (E.gc 1) (E.gc 2)
 have cN : ContinuousOn N QQ := cF (E.dc 0) (E.dc 1) (E.dc 2)
 have chF : ∀ u0 u1 u2 : ℝ, 0 ≤ u0 → 0 ≤ u1 → 1/2*u0 - √3/2*u2 ≤ 0 →
   vF u0 u1 u2 1 ≤ vF u0 u1 u2 0 ∧ vF u0 u1 u2 2 ≤ vF u0 u1 u2 1 ∧ 0 ≤ vF u0 u1 u2 0 + vF u0 u1 u2 1 + vF u0 u1 u2 2 := by
  intro u0 u1 u2 k0 k1 k2
  simp only [vF_0, vF_1, vF_2]
  have m0 := mul_nonneg k0 p2.le
  have m1 := mul_nonneg k1 p3.le
  have m2 := mul_nonneg (by linarith : 0 ≤ √3/2*u2 - 1/2*u0) p2.le
  refine ⟨by linarith, by nlinarith, by linarith⟩
 have x1g : ∀ z ∈ QQ, z.1 = 1 → f z = f (1, 0) := by
  intro z hz h
  have m := mem z hz
  simp only [f, h, E.gE_x1 0 m.2, E.gE_x1 1 m.2, E.gE_x1 2 m.2, E.gE_x1 0 ⟨le_rfl, zero_le_one⟩, E.gE_x1 1 ⟨le_rfl, zero_le_one⟩, E.gE_x1 2 ⟨le_rfl, zero_le_one⟩]
 have x1D : ∀ z ∈ QQ, z.1 = 1 → D z = D (1, 0) := by
  intro z hz h
  have m := mem z hz
  obtain ⟨u0, u1, u2⟩ := K.ev m.2
  obtain ⟨v0, v1, v2⟩ := K.ev (y := 0) ⟨le_rfl, zero_le_one⟩
  simp only [D, h, u0, u1, u2, v0, v1, v2]
 have g0i : ∀ z ∈ QQ, gE g L 0 z.1 z.2 = 0 ↔ z.1 = 0 := by
  intro z hz
  have m := mem z hz
  refine ⟨E.g0_ne m.1 m.2, fun h => ?_⟩
  rw [h]
  rcases m.2.2.lt_or_eq with h1 | h1
  ·rw [gE_rgn (rgn_0y m.2.1 h1), H.g0_x0 m.2.1 h1]
  ·rw [h1, gE_c0]
 have g1i : ∀ z ∈ QQ, gE g L 1 z.1 z.2 = 0 ↔ (z.2 = 0 ∨ z.1 = 1) := by
  intro z hz
  have m := mem z hz
  refine ⟨E.g1_ne m.1 m.2, ?_⟩
  rintro (h | h)
  ·rw [h, gE_rgn (rgn_x0 m.1.1 m.1.2), H.g1_y0 m.1.1 m.1.2]
  ·rw [h, E.gE_x1 1 m.2, H.v1]
 have gTi : ∀ z ∈ QQ, 1/2 * gE g L 0 z.1 z.2 - √3/2 * gE g L 2 z.1 z.2 = 0 ↔ (z.2 = 1 ∨ z.1 = 1) := by
  intro z hz
  have m := mem z hz
  refine ⟨E.gT_ne m.1 m.2, ?_⟩
  rintro (h | h)
  ·rcases m.1.1.lt_or_eq with h1 | h1
   ·have r := rgn_pos h1 m.1.2 zero_le_one le_rfl
    have := H.gT_y1 h1 m.1.2
    rw [cmb_n3] at this
    rw [h, gE_rgn r, gE_rgn r, this]
   ·rw [h, ← h1, gE_c0, gE_c2]; ring
  ·have := H.v2
   rw [cmb_n3] at this
   rw [h, E.gE_x1 0 m.2, E.gE_x1 2 m.2, this]
 have injD : ∀ z ∈ QQ, ∀ w ∈ QQ, D z = D w → (z.1 = 1 ∧ w.1 = 1) ∨ z = w := by
  intro z hz w hw h
  have mz := mem z hz; have mw := mem w hw
  have e0 := congrArg (fun u : Sp => u 0) h
  have e1 := congrArg (fun u : Sp => u 1) h
  have e2 := congrArg (fun u : Sp => u 2) h
  simp only [D, vD_0, vD_1, vD_2] at e0 e1 e2
  have k0 := mul_right_cancel₀ (by positivity : √2/2 ≠ 0) e0
  have k1 := mul_right_cancel₀ (by positivity : √2/2 ≠ 0) e1
  refine (K.injD mz.1 mz.2 mw.1 mw.2 (fun k => ?_)).imp_right (fun h => Prod.ext h.1 h.2)
  fin_cases k
  ·simp only [Fin.zero_eta]; linarith
  ·exact e2
  ·simp only [Fin.reduceFinMk]; linarith
 have injf : ∀ z ∈ QQ, ∀ w ∈ QQ, f z = f w → (z.1 = 1 ∧ w.1 = 1) ∨ z = w := by
  intro z hz w hw h
  have mz := mem z hz; have mw := mem w hw
  have hn : ‖f z - f w‖ = 0 := by rw [h, sub_self, norm_zero]
  simp only [f, vF_sub] at hn
  have hs := (Real.sqrt_eq_zero (by positivity)).1 hn
  set u0 := gE g L 0 z.1 z.2 - gE g L 0 w.1 w.2 with hu0
  set u1 := gE g L 1 z.1 z.2 - gE g L 1 w.1 w.2 with hu1
  set u2 := gE g L 2 z.1 z.2 - gE g L 2 w.1 w.2 with hu2
  have z0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
  have z1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
  have z2 : u2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
  refine (E.injG mz.1 mz.2 mw.1 mw.2 (fun k => ?_)).imp_right (fun h => Prod.ext h.1 h.2)
  fin_cases k
  ·exact sub_eq_zero.1 z0
  ·exact sub_eq_zero.1 z1
  ·exact sub_eq_zero.1 z2
 have locs : ∀ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ QQ, ∀ w ∈ QQ, z.1 ≤ 1 - r → r ≤ max z.1 (1 - z.2) → w.1 ≤ 1 - r → r ≤ max w.1 (1 - w.2) →
   |w.1 - z.1| + |w.2 - z.2| < δ → ‖f w - f z‖ ≤ (1+ε) * ‖D w - D z‖ ∧ ‖D w - D z‖ ≤ (1+ε) * ‖f w - f z‖ := by
  intro r hr ε hε
  obtain ⟨δ, hδ, h⟩ := loc_cmp E K hr hε
  refine ⟨δ, hδ, fun z hz w hw h1 h2 h3 h4 h5 => ?_⟩
  have mz := mem z hz; have mw := mem w hw
  have rz : Reg r z.1 z.2 := ⟨mz.1.1, mz.1.2, mz.2.1, mz.2.2, h2⟩
  have rw' : Reg r w.1 w.2 := ⟨mw.1.1, mw.1.2, mw.2.1, mw.2.2, h4⟩
  have := h z.1 z.2 w.1 w.2 rz h1 rw' h5
  simp only [f, D, vF_sub, vD_sub, gE_rgn (rz.rgn hr), gE_rgn (rw'.rgn hr), eD_rgn (rz.rgn hr), eD_rgn (rw'.rgn hr)]
  exact this
 refine ⟨D, f, N, cD, cf, cN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·intro z hz
  have m := mem z hz
  simp only [D, vD_norm, (K.ch m.1 m.2).2.2.2, Real.sqrt_one]
 ·intro z hz
  have m := mem z hz
  simp only [N, vF_norm, (E.chN m.1 m.2).2.2.2.2, Real.sqrt_one]
 ·intro z hz
  have m := mem z hz
  obtain ⟨k0, k1, k2, _⟩ := K.ch m.1 m.2
  simp only [D, vD_0, vD_1, vD_2]
  have m0 := mul_nonneg k0 p2.le
  have m2 := mul_nonneg (by linarith : 0 ≤ 1/2 * eD d' 2 z.1 z.2 - (1/2 * eD d' 0 z.1 z.2 + √2/2 * eD d' 1 z.1 z.2)) p2.le
  exact ⟨by linarith, by nlinarith, k1⟩
 ·intro z hz
  have m := mem z hz
  obtain ⟨k0, k1, k2⟩ := E.chG m.1 m.2
  exact chF _ _ _ k0 k1 k2
 ·intro z hz
  have m := mem z hz
  obtain ⟨k0, k1, _, k2, _⟩ := E.chN m.1 m.2
  exact chF _ _ _ k0 k1 k2
 ·intro u hu h01 h12 h20
  have nu : u 0^2 + u 1^2 + u 2^2 = 1 := by rw [← sp_nsq, hu, one_pow]
  set v0 := (u 0 - u 1)*(√2/2) with hv0
  set v2 := (u 0 + u 1)*(√2/2) with hv2
  have a0 : 0 ≤ v0 := mul_nonneg (by linarith) (by positivity)
  have a3 : 0 ≤ -(1/2*v0 + √2/2*u 2 - 1/2*v2) := by
   have : -(1/2*v0 + √2/2*u 2 - 1/2*v2) = (u 1 - u 2)*(√2/2) := by simp only [hv0, hv2]; ring
   rw [this]; exact mul_nonneg (by linarith) (by positivity)
  have nv : v0^2 + u 2^2 + v2^2 = 1 := by
   simp only [hv0, hv2]; linear_combination nu + (u 0^2 + u 1^2)/2 * h2
  have ne : 0 < v0 + u 2 + -(1/2*v0 + √2/2*u 2 - 1/2*v2) := by
   refine lt_of_le_of_ne (by linarith) (fun h => ?_)
   have e0 : v0 = 0 := by linarith
   have e1 : u 2 = 0 := by linarith
   have e2 : v2 = 0 := by rw [e0, e1] at h; linarith
   rw [e0, e1, e2] at nv; norm_num at nv
  obtain ⟨z, hz, t, ht, k0, k1, k2⟩ := surj_core (K.ec 0) (K.ec 1)
   (l3 := fun z : ℝ × ℝ => -(1/2 * eD d' 0 z.1 z.2 + √2/2 * eD d' 1 z.1 z.2 - 1/2 * eD d' 2 z.1 z.2))
   (((continuousOn_const.mul (K.ec 0)).add (continuousOn_const.mul (K.ec 1))).sub (continuousOn_const.mul (K.ec 2))).neg
   (fun z hz => (K.ch (mem z hz).1 (mem z hz).2).1) (fun z hz => (K.ch (mem z hz).1 (mem z hz).2).2.1)
   (fun z hz => neg_nonneg.2 (K.ch (mem z hz).1 (mem z hz).2).2.2.1)
   (fun y hy => (K.e0_iff ⟨le_rfl, zero_le_one⟩ hy).2 rfl) (fun x hx => (K.e1_iff hx ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl))
   (fun x hx => neg_eq_zero.2 ((K.eT_iff hx ⟨zero_le_one, le_rfl⟩).2 (Or.inl rfl))) (fun y hy => (K.e1_iff ⟨zero_le_one, le_rfl⟩ hy).2 (Or.inr rfl))
   (fun y hy => neg_eq_zero.2 ((K.eT_iff ⟨zero_le_one, le_rfl⟩ hy).2 (Or.inr rfl)))
   (fun z hz h => by
    have m := mem z hz
    have n := (K.ch m.1 m.2).2.2.2
    obtain ⟨e0, e1, e2⟩ := h
    have e2' : eD d' 2 z.1 z.2 = 0 := by rw [e0, e1] at e2; linarith
    rw [e0, e1, e2'] at n; norm_num at n) a0 h20 a3 ne
  have m := mem z hz
  have n := (K.ch m.1 m.2).2.2.2
  have k2' : eD d' 2 z.1 z.2 = t * v2 := by simp only at k2; rw [k0, k1] at k2; linarith
  have t1 : t = 1 := by
   rw [k0, k1, k2'] at n
   have : t^2 = 1 := by linear_combination n - t^2 * nv
   nlinarith
  rw [t1, one_mul] at k0 k1 k2'
  refine ⟨z, hz, ?_⟩
  simp only [D]
  rw [k0, k1, k2']
  apply sp_ext
  ·rw [vD_0]; simp only [hv0, hv2]; linear_combination (u 0)/2 * h2
  ·rw [vD_1]; simp only [hv0, hv2]; linear_combination (u 1)/2 * h2
  ·rw [vD_2]
 ·intro u hu h01 h12 hS
  set v0 := (u 0 - u 1)*(√2/2) with hv0
  set v1 := (u 0 + u 1 + u 2)*(√3/3) with hv1
  set v2 := (u 0 + u 1 - 2*u 2)*(√2*√3/6) with hv2
  have a0 : 0 ≤ v0 := mul_nonneg (by linarith) (by positivity)
  have a1 : 0 ≤ v1 := mul_nonneg (by linarith) (by positivity)
  have a3 : 0 ≤ -(1/2*v0 - √3/2*v2) := by
   have : -(1/2*v0 - √3/2*v2) = (u 1 - u 2)*(√2/2) := by
    simp only [hv0, hv2]; linear_combination (u 0 + u 1 - 2*u 2)*√2/12 * h3
   rw [this]; exact mul_nonneg (by linarith) (by positivity)
  have back : u = vF v0 v1 v2 := by
   apply sp_ext
   ·rw [vF_0]; simp only [hv0, hv1, hv2]
    linear_combination (-(u 0 - u 1)/4 - (u 0 + u 1 - 2*u 2)*(√3*√3)/36) * h2 + (-(u 0 + u 1 + u 2)/9 - (u 0 + u 1 - 2*u 2)/18) * h3
   ·rw [vF_1]; simp only [hv0, hv1, hv2]
    linear_combination ((u 0 - u 1)/4 - (u 0 + u 1 - 2*u 2)*(√3*√3)/36) * h2 + (-(u 0 + u 1 + u 2)/9 - (u 0 + u 1 - 2*u 2)/18) * h3
   ·rw [vF_2]; simp only [hv1, hv2]
    linear_combination (2*(u 0 + u 1 - 2*u 2)*(√3*√3)/36) * h2 + (-(u 0 + u 1 + u 2)/9 + 2*(u 0 + u 1 - 2*u 2)/18) * h3
  have ne : 0 < v0 + v1 + -(1/2*v0 - √3/2*v2) := by
   refine lt_of_le_of_ne (by linarith) (fun h => hu ?_)
   have e0 : v0 = 0 := by linarith
   have e1 : v1 = 0 := by linarith
   have e2 : √3/2*v2 = 0 := by linarith
   have e2' : v2 = 0 := by
    rcases mul_eq_zero.1 e2 with h | h
    ·linarith
    ·exact h
   rw [back, e0, e1, e2']
   apply sp_ext <;> simp [vF_0, vF_1, vF_2]
  obtain ⟨z, hz, t, ht, k0, k1, k2⟩ := surj_core (E.gc 0) (E.gc 1)
   (l3 := fun z : ℝ × ℝ => -(1/2 * gE g L 0 z.1 z.2 - √3/2 * gE g L 2 z.1 z.2))
   ((continuousOn_const.mul (E.gc 0)).sub (continuousOn_const.mul (E.gc 2))).neg
   (fun z hz => (E.chG (mem z hz).1 (mem z hz).2).1) (fun z hz => (E.chG (mem z hz).1 (mem z hz).2).2.1)
   (fun z hz => neg_nonneg.2 (E.chG (mem z hz).1 (mem z hz).2).2.2)
   (fun y hy => (g0i (0, y) (Set.mk_mem_prod ⟨le_rfl, zero_le_one⟩ hy)).2 rfl) (fun x hx => (g1i (x, 0) (Set.mk_mem_prod hx ⟨le_rfl, zero_le_one⟩)).2 (Or.inl rfl))
   (fun x hx => neg_eq_zero.2 ((gTi (x, 1) (Set.mk_mem_prod hx ⟨zero_le_one, le_rfl⟩)).2 (Or.inl rfl)))
   (fun y hy => (g1i (1, y) (Set.mk_mem_prod ⟨zero_le_one, le_rfl⟩ hy)).2 (Or.inr rfl))
   (fun y hy => neg_eq_zero.2 ((gTi (1, y) (Set.mk_mem_prod ⟨zero_le_one, le_rfl⟩ hy)).2 (Or.inr rfl)))
   (fun z hz h => by
    have m := mem z hz
    have n := E.hpos m.1 m.2
    obtain ⟨e0, e1, e2⟩ := h
    have e2' : √3/2 * gE g L 2 z.1 z.2 = 0 := by rw [e0] at e2; linarith
    have e2'' : gE g L 2 z.1 z.2 = 0 := by
     rcases mul_eq_zero.1 e2' with h | h
     ·linarith
     ·exact h
    rw [e0, e1, e2''] at n; norm_num at n) a0 a1 a3 ne
  have k2' : gE g L 2 z.1 z.2 = t * v2 := by
   rw [k0] at k2
   have : √3/2 * gE g L 2 z.1 z.2 = √3/2 * (t * v2) := by linarith
   exact mul_left_cancel₀ (by positivity) this
  refine ⟨z, hz, t⁻¹, by positivity, ?_⟩
  simp only [f]
  rw [k0, k1, k2', back]
  apply sp_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, vF_0, vF_1, vF_2] <;> field_simp
 ·intro z hz w hw
  have mz := mem z hz; have mw := mem w hw
  simp only [f, N, vF_inner]
  exact (E.support mz.1 mz.2 mw.1 mw.2).1
 ·intro z hz
  have mz := mem z hz
  simp only [f, N, vF_inner]
  exact E.hpos mz.1 mz.2
 ·intro z hz
  have m := mem z hz
  have i1 := K.e0_iff m.1 m.2
  have i2 := g0i z hz
  have e1 : D z 0 = D z 1 ↔ eD d' 0 z.1 z.2 = 0 := by
   simp only [D, vD_0, vD_1]
   constructor
   ·intro h
    have := mul_right_cancel₀ (by positivity : √2/2 ≠ 0) h
    linarith
   ·intro h; rw [h]; ring
  have e2 : f z 0 = f z 1 ↔ gE g L 0 z.1 z.2 = 0 := by
   simp only [f, vF_0, vF_1]
   constructor
   ·intro h
    have : gE g L 0 z.1 z.2 * √2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    ·exact h
    ·linarith
   ·intro h; rw [h]; ring
  rw [e1, e2, i1, i2]
 ·intro z hz
  have m := mem z hz
  have i1 := K.eT_iff m.1 m.2
  have i2 := gTi z hz
  have e1 : D z 1 = D z 2 ↔ 1/2 * eD d' 0 z.1 z.2 + √2/2 * eD d' 1 z.1 z.2 - 1/2 * eD d' 2 z.1 z.2 = 0 := by
   have : D z 1 - D z 2 = -√2 * (1/2 * eD d' 0 z.1 z.2 + √2/2 * eD d' 1 z.1 z.2 - 1/2 * eD d' 2 z.1 z.2) := by
    simp only [D, vD_1, vD_2]; linear_combination (eD d' 1 z.1 z.2)/2 * h2
   rw [← sub_eq_zero, this, mul_eq_zero]
   exact ⟨fun h => h.resolve_left (by linarith), Or.inr⟩
  have e2 : f z 1 = f z 2 ↔ 1/2 * gE g L 0 z.1 z.2 - √3/2 * gE g L 2 z.1 z.2 = 0 := by
   have : f z 1 - f z 2 = -√2 * (1/2 * gE g L 0 z.1 z.2 - √3/2 * gE g L 2 z.1 z.2) := by
    simp only [f, vF_1, vF_2]; ring
   rw [← sub_eq_zero, this, mul_eq_zero]
   exact ⟨fun h => h.resolve_left (by linarith), Or.inr⟩
  rw [e1, e2, i1, i2]
 ·intro z hz
  have m := mem z hz
  have i1 := K.e1_iff m.1 m.2
  have i2 := g1i z hz
  have e1 : D z 2 = eD d' 1 z.1 z.2 := by simp only [D, vD_2]
  have e2 : f z 0 + f z 1 + f z 2 = √3 * gE g L 1 z.1 z.2 := by simp only [f, vF_0, vF_1, vF_2]; ring
  rw [e1, e2, i1, ← i2, mul_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left p3.ne'⟩
 ·intro z hz w hw
  constructor
  ·intro h
   rcases injD z hz w hw h with ⟨h1, h2⟩ | h
   ·rw [x1g z hz h1, x1g w hw h2]
   ·rw [h]
  ·intro h
   rcases injf z hz w hw h with ⟨h1, h2⟩ | h
   ·rw [x1D z hz h1, x1D w hw h2]
   ·rw [h]
 ·intro η hη ε hε
  exact li_core cD (fun r hr ε hε => by
   obtain ⟨δ, hδ, h⟩ := locs r hr ε hε
   exact ⟨δ, hδ, fun z hz w hw h1 h2 h3 h4 h5 => (h z hz w hw h1 h2 h3 h4 h5).1⟩) injD x1D hη hε
 ·intro η hη ε hε
  exact li_core cf (fun r hr ε hε => by
   obtain ⟨δ, hδ, h⟩ := locs r hr ε hε
   exact ⟨δ, hδ, fun z hz w hw h1 h2 h3 h4 h5 => (h z hz w hw h1 h2 h3 h4 h5).2⟩) injf x1g hη hε
end
noncomputable section
open Topology Finset
section chain
variable {Y : Type*} [PseudoMetricSpace Y]
theorem chain_closed {ι : Type*} [DecidableEq ι] (φ : ℝ → Y) (W : ℝ → ℝ) (S : ι → Set ℝ) (hS : ∀ i, IsClosed (S i)) {b : ℝ} :
  ∀ (A : Finset ι) (a : ℝ), a ≤ b → Set.Icc a b ⊆ ⋃ i ∈ A, S i →
   (∀ i ∈ A, ∀ t ∈ S i, ∀ t' ∈ S i, t ∈ Set.Icc a b → t' ∈ Set.Icc a b → t ≤ t' → dist (φ t) (φ t') ≤ W t' - W t) →
   dist (φ a) (φ b) ≤ W b - W a := by
 intro A
 induction A using Finset.strongInduction with
 | H A ih =>
  intro a hab hcov hd
  obtain ⟨i, hi, hai⟩ := Set.mem_iUnion₂.1 (hcov ⟨le_rfl, hab⟩)
  have hc : IsCompact (S i ∩ Set.Icc a b) := isCompact_Icc.inter_left (hS i)
  obtain ⟨t1, ht1, hmax⟩ := hc.exists_isGreatest ⟨a, hai, le_rfl, hab⟩
  have d1 := hd i hi a hai t1 ht1.1 ⟨le_rfl, hab⟩ ht1.2 ht1.2.1
  rcases ht1.2.2.eq_or_lt with h | h
  ·rw [h] at d1; exact d1
  ·have hU : IsClosed (⋃ j ∈ A.erase i, S j) := isClosed_biUnion_finset (fun j _ => hS j)
   have hsub : Set.Ioc t1 b ⊆ ⋃ j ∈ A.erase i, S j := by
    intro t ht
    obtain ⟨j, hj, hj2⟩ := Set.mem_iUnion₂.1 (hcov ⟨ht1.2.1.trans ht.1.le, ht.2⟩)
    have hne : j ≠ i := by
     rintro rfl
     exact absurd (hmax ⟨hj2, ht1.2.1.trans ht.1.le, ht.2⟩) (not_le.2 ht.1)
    exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hne, hj⟩, hj2⟩
   have hsub2 : Set.Icc t1 b ⊆ ⋃ j ∈ A.erase i, S j := by
    rw [← closure_Ioc h.ne]
    exact closure_minimal hsub hU
   have d2 := ih (A.erase i) (Finset.erase_ssubset hi) t1 h.le hsub2 (fun j hj t ht t' ht' m m' hle =>
    hd j (Finset.mem_of_mem_erase hj) t ht t' ht' ⟨ht1.2.1.trans m.1, m.2⟩ ⟨ht1.2.1.trans m'.1, m'.2⟩ hle)
   linarith [dist_triangle (φ a) (φ t1) (φ b)]
theorem loc_glob (φ : ℝ → Y) (W : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
  (h : ∀ t0 ∈ Set.Icc a b, ∃ δ > 0, ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, |t - t0| < δ → |t' - t0| < δ → t ≤ t' → dist (φ t) (φ t') ≤ W t' - W t) :
  dist (φ a) (φ b) ≤ W b - W a := by
 set T : Set ℝ := {t | t ∈ Set.Icc a b ∧ dist (φ a) (φ t) ≤ W t - W a} with hT
 have haT : a ∈ T := ⟨⟨le_rfl, hab⟩, by simp⟩
 have hbd : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
 set s := sSup T with hs
 have hsm : s ∈ Set.Icc a b := ⟨le_csSup hbd haT, csSup_le ⟨a, haT⟩ (fun t ht => ht.1.2)⟩
 obtain ⟨δ, hδ, H⟩ := h s hsm
 obtain ⟨t1, ht1, h1⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (show s - δ < sSup T by linarith)
 have h1' : t1 ≤ s := le_csSup hbd ht1
 set t' := min b (s + δ/2) with ht'
 have e1 : t1 ≤ t' := le_min ht1.1.2 (by linarith)
 have m' : t' ∈ Set.Icc a b := ⟨ht1.1.1.trans e1, min_le_left _ _⟩
 have e2 : |t' - s| < δ := by
  rw [abs_lt]; constructor
  ·linarith
  ·linarith [min_le_right b (s + δ/2)]
 have d := H t1 ht1.1 t' m' (by rw [abs_lt]; constructor <;> linarith) e2 e1
 have hT' : t' ∈ T := ⟨m', by linarith [dist_triangle (φ a) (φ t1) (φ t'), ht1.2]⟩
 have e3 : t' ≤ s := le_csSup hbd hT'
 have e4 : t' = b := by
  rcases min_choice b (s + δ/2) with h | h
  ·exact h
  ·rw [← ht'] at h; linarith
 rw [e4] at hT'
 exact hT'.2
theorem exc {Z : Type*} [TopologicalSpace Z] [T1Space Z] [DecidableEq Z] (γ : ℝ → Z) (φ : ℝ → Y) (W : ℝ → ℝ) :
  ∀ (E : Finset Z) (a b : ℝ), a ≤ b → ContinuousOn γ (Set.Icc a b) → ContinuousOn φ (Set.Icc a b) → MonotoneOn W (Set.Icc a b) →
   (∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, γ t = γ t' → dist (φ t) (φ t') = 0) →
   (∀ t0 ∈ Set.Icc a b, γ t0 ∉ E → ∃ δ > 0, ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, |t - t0| < δ → |t' - t0| < δ → t ≤ t' →
    dist (φ t) (φ t') ≤ W t' - W t) →
   dist (φ a) (φ b) ≤ W b - W a := by
 intro E
 induction E using Finset.induction_on with
 | empty =>
  intro a b hab _ _ _ _ h
  exact loc_glob φ W hab (fun t0 ht0 => h t0 ht0 (Finset.notMem_empty _))
 | insert e E he ih =>
  intro a b hab hγ hφ hW hval h
  by_cases hex : ∃ t ∈ Set.Icc a b, γ t = e
  swap
  ·refine ih a b hab hγ hφ hW hval (fun t0 ht0 hn => h t0 ht0 (fun hm => ?_))
   rcases Finset.mem_insert.1 hm with h1 | h1
   ·exact hex ⟨t0, ht0, h1⟩
   ·exact hn h1
  obtain ⟨t, ht, hte⟩ := hex
  have hHc : IsCompact (Set.Icc a b ∩ γ ⁻¹' {e}) :=
   isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  obtain ⟨t1, ht1, hmin⟩ := hHc.exists_isLeast ⟨t, ht, hte⟩
  obtain ⟨t2, ht2, hmax⟩ := hHc.exists_isGreatest ⟨t, ht, hte⟩
  have m1 : t1 ∈ Set.Icc a b := ht1.1
  have m2 : t2 ∈ Set.Icc a b := ht2.1
  have h12 : t1 ≤ t2 := (hmin ⟨ht, hte⟩).trans (hmax ⟨ht, hte⟩)
  have v12 : dist (φ t1) (φ t2) = 0 := hval t1 m1 t2 m2 (ht1.2.trans ht2.2.symm)
  have key : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Set.Icc u v, γ x ≠ e) → dist (φ u) (φ v) ≤ W v - W u := by
   intro u v hu huv hv hne
   have sub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hv
   refine ih u v huv (hγ.mono sub) (hφ.mono sub) (hW.mono sub) (fun t ht t' ht' => hval t (sub ht) t' (sub ht')) (fun t0 ht0 hn => ?_)
   obtain ⟨δ, hδ, H⟩ := h t0 (sub ht0) (fun hm => by
    rcases Finset.mem_insert.1 hm with h1 | h1
    ·exact hne t0 ht0 h1
    ·exact hn h1)
   exact ⟨δ, hδ, fun t ht t' ht' => H t (sub ht) t' (sub ht')⟩
  have L : dist (φ a) (φ t1) ≤ W t1 - W a := by
   rcases m1.1.eq_or_lt with h1 | h1
   ·rw [← h1]; simp
   have c1 : Filter.Tendsto (fun t => dist (φ a) (φ t)) (𝓝[Set.Ico a t1] t1) (𝓝 (dist (φ a) (φ t1))) :=
    (tendsto_const_nhds).dist ((hφ t1 m1).mono (fun x hx => ⟨hx.1, hx.2.le.trans m1.2⟩))
   haveI : (𝓝[Set.Ico a t1] t1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h1.ne]; exact ⟨h1.le, le_rfl⟩
   refine le_of_tendsto c1 ?_
   filter_upwards [self_mem_nhdsWithin] with t ht
   have := key a t le_rfl ht.1 (ht.2.le.trans m1.2) (fun x hx hxe => absurd (hmin ⟨⟨hx.1, hx.2.trans (ht.2.le.trans m1.2)⟩, hxe⟩) (not_le.2 (lt_of_le_of_lt hx.2 ht.2)))
   have := hW ⟨ht.1, ht.2.le.trans m1.2⟩ m1 ht.2.le
   linarith
  have R : dist (φ t2) (φ b) ≤ W b - W t2 := by
   rcases m2.2.eq_or_lt with h1 | h1
   ·rw [h1]; simp
   have c1 : Filter.Tendsto (fun t => dist (φ t) (φ b)) (𝓝[Set.Ioc t2 b] t2) (𝓝 (dist (φ t2) (φ b))) :=
    Filter.Tendsto.dist ((hφ t2 m2).mono (fun x hx => ⟨m2.1.trans hx.1.le, hx.2⟩)) tendsto_const_nhds
   haveI : (𝓝[Set.Ioc t2 b] t2).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩
   refine le_of_tendsto c1 ?_
   filter_upwards [self_mem_nhdsWithin] with t ht
   have := key t b (m2.1.trans ht.1.le) ht.2 le_rfl (fun x hx hxe => absurd (hmax ⟨⟨(m2.1.trans ht.1.le).trans hx.1, hx.2⟩, hxe⟩) (not_le.2 (lt_of_lt_of_le ht.1 hx.1)))
   have := hW m2 ⟨m2.1.trans ht.1.le, ht.2⟩ ht.1.le
   linarith
  have M := hW m1 m2 h12
  linarith [dist_triangle (φ a) (φ t1) (φ b), dist_triangle (φ t1) (φ t2) (φ b)]
end chain
end
noncomputable section
open Topology Finset
section transfer
variable {Y : Type*} [PseudoMetricSpace Y] {G : Type*} [Fintype G]
lemma cont_tr {T : Type*} [TopologicalSpace T] {s : Set T} {γ : T → Sp} (hγ : ContinuousOn γ s) {φ : T → Y}
  {a : G → ℝ × ℝ → Sp} {c : G → ℝ × ℝ → Y} (ha : ∀ g, ContinuousOn (a g) QQ) (hc : ∀ g, ContinuousOn (c g) QQ)
  (hcov : ∀ t ∈ s, ∃ g, ∃ z ∈ QQ, γ t = a g z) (hφ : ∀ t ∈ s, ∀ g, ∀ z ∈ QQ, γ t = a g z → φ t = c g z) : ContinuousOn φ s := by
 rw [continuousOn_iff_isClosed]
 intro C hC
 have h1 : IsClosed (⋃ g, a g '' (QQ ∩ c g ⁻¹' C)) := isClosed_iUnion_of_finite (fun g =>
  ((QQ_compact.of_isClosed_subset ((hc g).preimage_isClosed_of_isClosed QQ_compact.isClosed hC) Set.inter_subset_left).image_of_continuousOn
   ((ha g).mono Set.inter_subset_left)).isClosed)
 obtain ⟨u, hu, h2⟩ := continuousOn_iff_isClosed.1 hγ _ h1
 refine ⟨u, hu, ?_⟩
 rw [← h2]
 ext t
 simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
 constructor
 ·rintro ⟨h3, ht⟩
  obtain ⟨g, z, hz, e⟩ := hcov t ht
  exact ⟨⟨g, z, ⟨hz, by rw [← hφ t ht g z hz e]; exact h3⟩, e.symm⟩, ht⟩
 ·rintro ⟨⟨g, z, ⟨hz, h3⟩, e⟩, ht⟩
  exact ⟨by rw [hφ t ht g z hz e.symm]; exact h3, ht⟩
theorem core {a : G → ℝ × ℝ → Sp} {c : G → ℝ × ℝ → Y} (ha : ∀ g, ContinuousOn (a g) QQ) (hc : ∀ g, ContinuousOn (c g) QQ)
  (li : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ g, ∀ z ∈ QQ, ∀ w ∈ QQ, η ≤ dist (a g z) (a g (1, 0)) → η ≤ dist (a g z) (a g (0, 1)) →
   η ≤ dist (a g w) (a g (1, 0)) → η ≤ dist (a g w) (a g (0, 1)) → dist (a g z) (a g w) < δ → dist (c g z) (c g w) ≤ (1+ε) * dist (a g z) (a g w))
  {γ : ℝ → Sp} {φ : ℝ → Y} {V : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hγ : ContinuousOn γ (Set.Icc u v))
  (hcov : ∀ t ∈ Set.Icc u v, ∃ g, ∃ z ∈ QQ, γ t = a g z) (hφ : ∀ t ∈ Set.Icc u v, ∀ g, ∀ z ∈ QQ, γ t = a g z → φ t = c g z)
  (hV : ∀ t ∈ Set.Icc u v, ∀ t' ∈ Set.Icc u v, t ≤ t' → dist (γ t) (γ t') ≤ V t' - V t) : dist (φ u) (φ v) ≤ V v - V u := by
 classical
 have cφ : ContinuousOn φ (Set.Icc u v) := cont_tr hγ ha hc hcov hφ
 have main : ∀ ε > 0, dist (φ u) (φ v) ≤ (1+ε) * V v - (1+ε) * V u := by
  intro ε hε
  let E : Finset Sp := (Finset.univ.image fun g => a g (1, 0)) ∪ (Finset.univ.image fun g => a g (0, 1))
  refine exc γ φ (fun t => (1+ε) * V t) E u v huv hγ cφ (fun t ht t' ht' h => ?_) (fun t ht t' ht' h => ?_) (fun t0 ht0 hE => ?_)
  ·have := hV t ht t' ht' h
   have := dist_nonneg (x := γ t) (y := γ t')
   exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  ·obtain ⟨g, z, hz, e⟩ := hcov t ht
   rw [hφ t ht g z hz e, hφ t' ht' g z hz (h ▸ e), dist_self]
  ·obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ e ∈ E, 2 * η ≤ dist (γ t0) e := by
    have h1 : (E : Set Sp)ᶜ ∈ 𝓝 (γ t0) := E.finite_toSet.isClosed.isOpen_compl.mem_nhds hE
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨r/2, by positivity, fun e he => ?_⟩
    by_contra h3
    exact h2 (by rw [Metric.mem_ball, dist_comm]; linarith : e ∈ Metric.ball (γ t0) r) he
   obtain ⟨δ, hδ, hl⟩ := li η hη ε hε
   obtain ⟨κ, hκ, hk⟩ := Metric.continuousWithinAt_iff.1 (hγ t0 ht0) (min η (δ/2)) (lt_min hη (by positivity))
   refine ⟨κ, hκ, fun t ht t' ht' h1 h2 htt => ?_⟩
   have near : ∀ x ∈ Set.Icc t t', dist (γ x) (γ t0) < min η (δ/2) := fun x hx =>
    hk ⟨ht.1.trans hx.1, hx.2.trans ht'.2⟩ (by
     rw [Real.dist_eq, abs_lt]; rw [abs_lt] at h1 h2; constructor <;> linarith [hx.1, hx.2])
   have far : ∀ x ∈ Set.Icc t t', ∀ e ∈ E, η ≤ dist (γ x) e := fun x hx e he => by
    linarith [hfar e he, (near x hx).trans_le (min_le_left _ _), dist_triangle_left (γ t0) e (γ x)]
   have e1 : ∀ g, a g (1, 0) ∈ E := fun g => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))
   have e2 : ∀ g, a g (0, 1) ∈ E := fun g => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))
   refine chain_closed φ (fun t => (1+ε) * V t) (fun g => Set.Icc u v ∩ γ ⁻¹' (a g '' QQ))
    (fun g => hγ.preimage_isClosed_of_isClosed isClosed_Icc (QQ_compact.image_of_continuousOn (ha g)).isClosed) Finset.univ t htt ?_ ?_
   ·intro x hx
    have hx' : x ∈ Set.Icc u v := ⟨ht.1.trans hx.1, hx.2.trans ht'.2⟩
    obtain ⟨g, z, hz, e⟩ := hcov x hx'
    exact Set.mem_iUnion₂.2 ⟨g, Finset.mem_univ g, hx', z, hz, e.symm⟩
   ·rintro g - x ⟨hx, z, hz, e⟩ x' ⟨hx', z', hz', e'⟩ m m' hle
    have d0 : dist (γ x) (γ x') < δ := by
     linarith [dist_triangle_right (γ x) (γ x') (γ t0), (near x m).trans_le (min_le_right _ _), (near x' m').trans_le (min_le_right _ _)]
    have d1 := hl g z hz z' hz' (by rw [e]; exact far x m _ (e1 g)) (by rw [e]; exact far x m _ (e2 g))
     (by rw [e']; exact far x' m' _ (e1 g)) (by rw [e']; exact far x' m' _ (e2 g)) (by rw [e, e']; exact d0)
    rw [hφ x hx g z hz e.symm, hφ x' hx' g z' hz' e'.symm]
    rw [e, e'] at d1
    have d2 := mul_le_mul_of_nonneg_left (hV x hx x' hx' hle) (by linarith : 0 ≤ 1+ε)
    linarith
 refine le_of_forall_pos_le_add fun ε hε => ?_
 have h0 : 0 ≤ V v - V u := dist_nonneg.trans (hV u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv)
 have h1 := main (ε / (V v - V u + 1)) (by positivity)
 have h2 : ε / (V v - V u + 1) * (V v - V u) ≤ ε := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
 linarith
end transfer
end
noncomputable section
open Topology Finset
abbrev GG := Equiv.Perm (Fin 3) × (Fin 3 → ℤˣ)
def sg (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)
lemma sg_or (e : ℤˣ) : (e = 1 ∧ sg e = 1) ∨ (e = -1 ∧ sg e = -1) := by
 rcases Int.units_eq_one_or e with h | h <;> simp [h, sg]
def S3 (u : Sp) : ℝ := u 0 + u 1 + u 2
def cc (g : GG) : ℝ := (sg (g.2 0) * sg (g.2 1) * sg (g.2 2) - 1)/3
lemma cc_or (g : GG) : cc g = 0 ∨ cc g = -2/3 := by
 unfold cc
 rcases sg_or (g.2 0) with ⟨-, h0⟩ | ⟨-, h0⟩ <;> rcases sg_or (g.2 1) with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
  rcases sg_or (g.2 2) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h0, h1, h2] <;> norm_num
def ac (g : GG) (u : Sp) : Sp := !₂[sg (g.2 0) * u (g.1 0), sg (g.2 1) * u (g.1 1), sg (g.2 2) * u (g.1 2)]
def be (g : GG) (u : Sp) : Sp := !₂[u (g.1 0) + cc g * S3 u, u (g.1 1) + cc g * S3 u, u (g.1 2) + cc g * S3 u]
lemma ac_ap (g : GG) (u : Sp) (k : Fin 3) : ac g u k = sg (g.2 k) * u (g.1 k) := by fin_cases k <;> simp [ac]
lemma be_ap (g : GG) (u : Sp) (k : Fin 3) : be g u k = u (g.1 k) + cc g * S3 u := by fin_cases k <;> simp [be]
lemma perm3 (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → ℝ) : p (σ 0) + p (σ 1) + p (σ 2) = p 0 + p 1 + p 2 := by
 have := Equiv.sum_comp σ p
 rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
lemma ac_dist (g : GG) (u v : Sp) : dist (ac g u) (ac g v) = dist u v := by
 rw [dist_eq_norm, dist_eq_norm, sp_n, sp_n]; congr 1
 simp only [PiLp.sub_apply, ac_ap]
 rw [← perm3 g.1 (fun k => (u k - v k)^2)]
 have : ∀ k, sg (g.2 k)^2 = 1 := fun k => by rcases sg_or (g.2 k) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
 linear_combination (u (g.1 0) - v (g.1 0))^2 * this 0 + (u (g.1 1) - v (g.1 1))^2 * this 1 + (u (g.1 2) - v (g.1 2))^2 * this 2
lemma be_inner' (g g' : GG) (u v : Sp) : inner ℝ (be g u) (be g' v) =
  u (g.1 0) * v (g'.1 0) + u (g.1 1) * v (g'.1 1) + u (g.1 2) * v (g'.1 2) + (cc g + cc g' + 3 * cc g * cc g') * (S3 u * S3 v) := by
 rw [sp_inner]; simp only [be_ap]
 have h1 := perm3 g.1 (fun k => u k); have h2 := perm3 g'.1 (fun k => v k)
 have h3 : S3 u = u 0 + u 1 + u 2 := rfl
 have h4 : S3 v = v 0 + v 1 + v 2 := rfl
 simp only [← h3, ← h4] at h1 h2
 linear_combination cc g' * S3 v * h1 + cc g * S3 u * h2
lemma be_inner (g : GG) (u v : Sp) : inner ℝ (be g u) (be g v) = inner ℝ u v := by
 rw [be_inner', perm3 g.1 (fun k => u k * v k), sp_inner]
 rcases cc_or g with h | h <;> rw [h] <;> ring
lemma be_sub (g : GG) (u v : Sp) : be g u - be g v = be g (u - v) := by
 ext k; simp only [PiLp.sub_apply, be_ap, S3]; ring
lemma be_smul (g : GG) (t : ℝ) (u : Sp) : be g (t • u) = t • be g u := by
 ext k; simp only [PiLp.smul_apply, be_ap, S3, smul_eq_mul]; ring
lemma be_norm (g : GG) (u : Sp) : ‖be g u‖ = ‖u‖ := by
 rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, be_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
lemma be_dist (g : GG) (u v : Sp) : dist (be g u) (be g v) = dist u v := by
 rw [dist_eq_norm, be_sub, be_norm, dist_eq_norm]
lemma ac_norm (g : GG) (u : Sp) : ‖ac g u‖ = ‖u‖ := by
 have h : ac g 0 = 0 := by ext k; simp [ac_ap]
 have := ac_dist g u 0
 rwa [h, dist_zero_right, dist_zero_right] at this
lemma ac_cont (g : GG) : Continuous (ac g) := (Isometry.of_dist_eq (ac_dist g)).continuous
lemma be_cont (g : GG) : Continuous (be g) := (Isometry.of_dist_eq (be_dist g)).continuous
def Ch (u : Sp) : Prop := u 1 ≤ u 0 ∧ u 2 ≤ u 1 ∧ 0 ≤ S3 u
lemma mono3 {u : Sp} (h0 : u 1 ≤ u 0) (h1 : u 2 ≤ u 1) : Antitone (fun k : Fin 3 => u k) := by
 intro i j h
 fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
lemma ch_ineq (g g' : GG) {u v : Sp} (hu : Ch u) (hv : Ch v) : inner ℝ (be g u) (be g' v) ≤ inner ℝ u v := by
 rw [be_inner', sp_inner]
 have h1 := mul_nonneg hu.2.2 hv.2.2
 have h2 : (cc g + cc g' + 3 * cc g * cc g') * (S3 u * S3 v) ≤ 0 := by
  rcases cc_or g with h | h <;> rcases cc_or g' with h' | h' <;> rw [h, h'] <;> nlinarith
 have m : Monovary (fun k : Fin 3 => u k) (fun k : Fin 3 => v k) := (mono3 hu.1 hu.2.1).monovary (mono3 hv.1 hv.2.1)
 have h3 := m.sum_comp_perm_mul_le_sum_mul (σ := g'.1.symm.trans g.1)
 rw [← Equiv.sum_comp g'.1, Fin.sum_univ_three, Fin.sum_univ_three] at h3
 simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h3
 linarith
lemma sort3 (p : Fin 3 → ℝ) : ∃ σ : Equiv.Perm (Fin 3), p (σ 1) ≤ p (σ 0) ∧ p (σ 2) ≤ p (σ 1) := by
 have h := Tuple.monotone_sort (fun k => - p k)
 have h1 := h (show (0:Fin 3) ≤ 1 by decide); have h2 := h (show (1:Fin 3) ≤ 2 by decide)
 simp only [Function.comp] at h1 h2
 exact ⟨_, by linarith, by linarith⟩
lemma be_surj (y : Sp) : ∃ g u, Ch u ∧ y = be g u := by
 obtain ⟨e, c, hc, h1⟩ : ∃ e : Fin 3 → ℤˣ, ∃ c : ℝ, (∀ σ, cc (σ, e) = c) ∧ ((c = 0 ∧ 0 ≤ S3 y) ∨ (c = -2/3 ∧ S3 y ≤ 0)) := by
  rcases le_total 0 (S3 y) with h | h
  ·exact ⟨fun _ => 1, 0, fun σ => by simp [cc, sg], Or.inl ⟨rfl, h⟩⟩
  ·exact ⟨fun _ => -1, -2/3, fun σ => by simp [cc, sg]; norm_num, Or.inr ⟨rfl, h⟩⟩
 obtain ⟨σ, h2, h3⟩ := sort3 (fun k => y k)
 have hS := perm3 σ (fun k => y k)
 have hS' : S3 y = y 0 + y 1 + y 2 := rfl
 let u : Sp := !₂[y (σ 0) + c * S3 y, y (σ 1) + c * S3 y, y (σ 2) + c * S3 y]
 have hu : ∀ k, u k = y (σ k) + c * S3 y := fun k => by fin_cases k <;> simp [u]
 have hs : S3 u = (1 + 3 * c) * S3 y := by
  simp only [S3, hu] at hS ⊢; linear_combination hS
 refine ⟨(σ.symm, e), u, ⟨by rw [hu, hu]; linarith, by rw [hu, hu]; linarith, ?_⟩, ?_⟩
 ·rw [hs]; rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> linarith
 ·ext k
  rw [be_ap, hc, hu, hs, Equiv.apply_symm_apply]
  rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> ring
lemma ac_surj (x : Sp) : ∃ g u, u 1 ≤ u 0 ∧ u 2 ≤ u 1 ∧ 0 ≤ u 2 ∧ x = ac g u := by
 obtain ⟨σ, h2, h3⟩ := sort3 (fun k => |x k|)
 let u : Sp := !₂[|x (σ 0)|, |x (σ 1)|, |x (σ 2)|]
 have hu : ∀ k, u k = |x (σ k)| := fun k => by fin_cases k <;> simp [u]
 refine ⟨(σ.symm, fun k => if 0 ≤ x k then 1 else -1), u, by rw [hu, hu]; exact h2, by rw [hu, hu]; exact h3, by rw [hu]; positivity, ?_⟩
 ext k
 rw [ac_ap, hu, Equiv.apply_symm_apply]
 simp only
 split_ifs with h
 ·simp [sg, abs_of_nonneg h]
 ·simp [sg, abs_of_neg (not_le.1 h)]
section body
variable {D f N : ℝ × ℝ → Sp} (P : Patch D f N)
def bod (f N : ℝ × ℝ → Sp) : Set Sp := {y | ∀ g : GG, ∀ z ∈ QQ, inner ℝ y (be g (N z)) ≤ inner ℝ (f z) (N z)}
include P
lemma Patch.minh : ∃ m > 0, ∀ z ∈ QQ, m ≤ inner ℝ (f z) (N z) := by
 have c : ContinuousOn (fun z => inner ℝ (f z) (N z)) QQ := P.cf.inner P.cN
 obtain ⟨z, hz, h⟩ := QQ_compact.exists_isMinOn (⟨(0,0), ⟨by simp, by simp⟩⟩ : (QQ).Nonempty) c
 exact ⟨_, P.hpos z hz, fun w hw => h hw⟩
lemma Patch.ineq (g g' : GG) {z w : ℝ × ℝ} (hz : z ∈ QQ) (hw : w ∈ QQ) :
  inner ℝ (be g (f w)) (be g' (N z)) ≤ inner ℝ (f z) (N z) :=
 (ch_ineq g g' (P.chf w hw) (P.chN z hz)).trans (P.supp z hz w hw)
lemma Patch.polar {y : Sp} (hy : y ≠ 0) : ∃ g, ∃ z ∈ QQ, ∃ t : ℝ, 0 < t ∧ y = t • be g (f z) := by
 obtain ⟨g, u, hu, e⟩ := be_surj y
 have h0 : u ≠ 0 := by
  rintro rfl; apply hy; rw [e]; ext k; simp [be_ap, S3]
 obtain ⟨z, hz, t, ht, h⟩ := P.surf u h0 hu.1 hu.2.1 hu.2.2
 exact ⟨g, z, hz, t, ht, by rw [e, h, be_smul]⟩
lemma Patch.inn {m : ℝ} (hm : ∀ z ∈ QQ, m ≤ inner ℝ (f z) (N z)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hp : 0 < m) (g : GG) {w : ℝ × ℝ} (hw : w ∈ QQ) :
  s • be g (f w) ∈ interior (bod f N) := by
 rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
 refine ⟨(1-s)*m, mul_pos (by linarith) hp, fun y hy g' z hz => ?_⟩
 rw [Metric.mem_ball, dist_eq_norm] at hy
 have e : y = s • be g (f w) + (y - s • be g (f w)) := by abel
 rw [e, inner_add_left, real_inner_smul_left]
 have h2 := mul_le_mul_of_nonneg_left (P.ineq g g' hz hw) h0
 have h3 := real_inner_le_norm (y - s • be g (f w)) (be g' (N z))
 rw [be_norm, P.nN z hz, mul_one] at h3
 have h4 := mul_le_mul_of_nonneg_left (hm z hz) (by linarith : 0 ≤ 1 - s)
 linarith
lemma Patch.closed : IsClosed (bod f N) := by
 have : bod f N = ⋂ g : GG, ⋂ z ∈ QQ, {y | inner ℝ y (be g (N z)) ≤ inner ℝ (f z) (N z)} := by
  ext y; simp only [bod, Set.mem_setOf_eq, Set.mem_iInter]
 rw [this]
 exact isClosed_iInter fun g => isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
lemma Patch.le1 {g : GG} {z : ℝ × ℝ} (hz : z ∈ QQ) {t : ℝ} (h : t • be g (f z) ∈ bod f N) : t ≤ 1 := by
 have h1 := h g z hz
 rw [real_inner_smul_left, be_inner] at h1
 have := P.hpos z hz
 by_contra h2
 nlinarith
lemma Patch.comp : IsCompact (bod f N) := by
 obtain ⟨C, hC⟩ := QQ_compact.exists_bound_of_continuousOn P.cf
 refine Metric.isCompact_of_isClosed_isBounded P.closed ((Metric.isBounded_closedBall (x := (0:Sp)) (r := max C 0)).subset fun y hy => ?_)
 rw [mem_closedBall_zero_iff]
 by_cases h : y = 0
 ·simp [h]
 obtain ⟨g, z, hz, t, ht, e⟩ := P.polar h
 rw [e] at hy
 have h1 := P.le1 hz hy
 rw [e, norm_smul, be_norm, Real.norm_of_nonneg ht.le]
 have := hC z hz
 have := norm_nonneg (f z)
 refine le_max_of_le_left ?_
 nlinarith
lemma Patch.conv : Convex ℝ (bod f N) := by
 intro x hx y hy a b ha hb hab g z hz
 rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
 have := mul_le_mul_of_nonneg_left (hx g z hz) ha
 have := mul_le_mul_of_nonneg_left (hy g z hz) hb
 have : a * inner ℝ (f z) (N z) + b * inner ℝ (f z) (N z) = inner ℝ (f z) (N z) := by rw [← add_mul, hab, one_mul]
 linarith
lemma Patch.int0 : (interior (bod f N)).Nonempty := by
 obtain ⟨m, hp, hm⟩ := P.minh
 exact ⟨_, P.inn hm le_rfl zero_lt_one hp (1, 1) (w := (0,0)) ⟨by simp, by simp⟩⟩
lemma Patch.fr {y : Sp} : y ∈ frontier (bod f N) ↔ ∃ g, ∃ z ∈ QQ, y = be g (f z) := by
 obtain ⟨m, hp, hm⟩ := P.minh
 rw [P.closed.frontier_eq]
 constructor
 ·rintro ⟨h1, h2⟩
  have h0 : y ≠ 0 := by
   rintro rfl
   have := P.inn hm le_rfl zero_lt_one hp (1, 1) (w := (0,0)) ⟨by simp, by simp⟩
   rw [zero_smul] at this; exact h2 this
  obtain ⟨g, z, hz, t, ht, e⟩ := P.polar h0
  rw [e] at h1 h2
  rcases (P.le1 hz h1).eq_or_lt with h | h
  ·exact ⟨g, z, hz, by rw [e, h, one_smul]⟩
  ·exact absurd (P.inn hm ht.le h hp g hz) h2
 ·rintro ⟨g, z, hz, rfl⟩
  refine ⟨fun g' w hw => P.ineq g g' hw hz, fun h => ?_⟩
  have hc : Filter.Tendsto (fun t : ℝ => t • be g (f z)) (𝓝[>] 1) (𝓝 ((1:ℝ) • be g (f z))) :=
   ((continuous_id.smul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_smul] at hc
  obtain ⟨t, h1, h2⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 h)).and self_mem_nhdsWithin).exists
  exact absurd (P.le1 hz h1) (not_le.2 h2)
end body
end
noncomputable section
open Topology Finset
lemma sort_uniq {u v : Sp} (hu : u 1 ≤ u 0 ∧ u 2 ≤ u 1) (hv : v 1 ≤ v 0 ∧ v 2 ≤ v 1) {σ τ : Equiv.Perm (Fin 3)}
  (h : ∀ k, u (σ k) = v (τ k)) : u = v := by
 have h1 := Tuple.unique_monotone (f := fun k => - u (σ k)) (σ := σ.symm) (τ := τ.symm)
  (by intro i j hij; simpa using mono3 hu.1 hu.2 hij) (by intro i j hij; simpa [h] using mono3 hv.1 hv.2 hij)
 ext k
 have h2 := congrFun h1 k
 simp only [Function.comp, Equiv.apply_symm_apply] at h2
 rw [h, Equiv.apply_symm_apply] at h2
 linarith
section
variable {D f N : ℝ × ℝ → Sp} (P : Patch D f N)
include P
lemma Patch.wall {z : ℝ × ℝ} (hz : z ∈ QQ) (i j : Fin 3) : D z i = D z j ↔ f z i = f z j := by
 have h1 := P.w01 z hz; have h2 := P.w12 z hz
 obtain ⟨a1, a2, -⟩ := P.chD z hz
 obtain ⟨b1, b2, -⟩ := P.chf z hz
 have h3 : D z 0 = D z 2 ↔ f z 0 = f z 2 := by
  constructor
  ·intro h
   have := h1.1 (by linarith); have := h2.1 (by linarith); linarith
  ·intro h
   have := h1.2 (by linarith); have := h2.2 (by linarith); linarith
 fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
 exacts [h1, h3, eq_comm.trans (h1.trans eq_comm), h2, eq_comm.trans (h3.trans eq_comm), eq_comm.trans (h2.trans eq_comm)]
lemma Patch.wd1 {g g' : GG} {z z' : ℝ × ℝ} (hz : z ∈ QQ) (hz' : z' ∈ QQ) (h : ac g (D z) = ac g' (D z')) : be g (f z) = be g' (f z') := by
 obtain ⟨a1, a2, a3⟩ := P.chD z hz
 obtain ⟨b1, b2, b3⟩ := P.chD z' hz'
 have p1 : ∀ k, 0 ≤ D z k := by intro k; fin_cases k <;> simp <;> linarith
 have p2 : ∀ k, 0 ≤ D z' k := by intro k; fin_cases k <;> simp <;> linarith
 have h1 : ∀ k, sg (g.2 k) * D z (g.1 k) = sg (g'.2 k) * D z' (g'.1 k) := fun k => by rw [← ac_ap, ← ac_ap, h]
 have h2 : ∀ k, D z (g.1 k) = D z' (g'.1 k) := by
  intro k
  have := h1 k; have q1 := p1 (g.1 k); have q2 := p2 (g'.1 k)
  rcases sg_or (g.2 k) with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases sg_or (g'.2 k) with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e, e'] at this <;> linarith
 have h3 := sort_uniq ⟨a1, a2⟩ ⟨b1, b2⟩ h2
 have h4 := (P.inj z hz z' hz').1 h3
 rw [← h4]; rw [← h3] at h1 h2
 have h5 : cc g * S3 (f z) = cc g' * S3 (f z) := by
  rcases a3.eq_or_lt with h0 | h0
  ·have : S3 (f z) = 0 := (P.w2 z hz).1 h0.symm
   rw [this, mul_zero, mul_zero]
  ·have : ∀ k, sg (g.2 k) = sg (g'.2 k) := fun k => by
    have hk : 0 < D z (g'.1 k) := by
     have : ∀ k, 0 < D z k := by intro k; fin_cases k <;> simp <;> linarith
     exact this _
    have := h1 k; rw [h2 k] at this
    exact mul_right_cancel₀ hk.ne' this
   rw [cc, cc, this, this, this]
 ext k
 rw [be_ap, be_ap, h5, (P.wall hz _ _).1 (h2 k)]
end
def Q (a b c : ℝ) : ℝ := max (max (a+b+c) (a-b-c)) (max (-a+b-c) (-a-b+c))
def qA (x y : Sp) : ℝ := Real.arccos (Q (x 0 * y 0) (x 1 * y 1) (x 2 * y 2))
lemma Q_le {a b c t : ℝ} (h1 : a+b+c ≤ t) (h2 : a-b-c ≤ t) (h3 : -a+b-c ≤ t) (h4 : -a-b+c ≤ t) : Q a b c ≤ t :=
 max_le (max_le h1 h2) (max_le h3 h4)
lemma Q1 (a b c : ℝ) : a+b+c ≤ Q a b c := le_max_of_le_left (le_max_left _ _)
lemma Q2 (a b c : ℝ) : a-b-c ≤ Q a b c := le_max_of_le_left (le_max_right _ _)
lemma Q3 (a b c : ℝ) : -a+b-c ≤ Q a b c := le_max_of_le_right (le_max_left _ _)
lemma Q4 (a b c : ℝ) : -a-b+c ≤ Q a b c := le_max_of_le_right (le_max_right _ _)
lemma Q_sg (e : Fin 3 → ℤˣ) (a b c : ℝ) : Q (sg (e 0) * a) (sg (e 1) * b) (sg (e 2) * c) = Q (sg (e 0) * sg (e 1) * sg (e 2) * a) b c := by
 have key : ∀ a b c a' b' c' : ℝ, (a' = a ∧ b' = b ∧ c' = c ∨ a' = a ∧ b' = -b ∧ c' = -c ∨ a' = -a ∧ b' = b ∧ c' = -c ∨ a' = -a ∧ b' = -b ∧ c' = c) →
   Q a b c ≤ Q a' b' c' := by
  intro a b c a' b' c' h
  have := Q1 a' b' c'; have := Q2 a' b' c'; have := Q3 a' b' c'; have := Q4 a' b' c'
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> apply Q_le <;> linarith
 rcases sg_or (e 0) with ⟨-, h0⟩ | ⟨-, h0⟩ <;> rcases sg_or (e 1) with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
  rcases sg_or (e 2) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h0, h1, h2] <;> apply le_antisymm <;> apply key <;> norm_num
lemma Q_neg {a b c : ℝ} (h : a = 0 ∨ b = 0 ∨ c = 0) : Q (-a) b c = Q a b c := by
 have key : ∀ a b c : ℝ, (a = 0 ∨ b = 0 ∨ c = 0) → Q (-a) b c ≤ Q a b c := by
  intro a b c h
  have := Q1 a b c; have := Q2 a b c; have := Q3 a b c; have := Q4 a b c
  rcases h with h | h | h <;> apply Q_le <;> linarith
 apply le_antisymm (key a b c h)
 have := key (-a) b c (by rcases h with h | h | h <;> simp [h])
 rwa [neg_neg] at this
lemma qA_inv (x : Sp) {p q : Sp} {e e' : Fin 3 → ℤˣ} {r : Fin 3 → ℝ} (hp : ∀ k, p k = sg (e k) * r k) (hq : ∀ k, q k = sg (e' k) * r k)
  (h : sg (e 0) * sg (e 1) * sg (e 2) = sg (e' 0) * sg (e' 1) * sg (e' 2) ∨ ∃ k, r k = 0) : qA x p = qA x q := by
 unfold qA; congr 1
 have h1 : ∀ k, x k * p k = sg (e k) * (x k * r k) := fun k => by rw [hp]; ring
 have h2 : ∀ k, x k * q k = sg (e' k) * (x k * r k) := fun k => by rw [hq]; ring
 rw [h1, h1, h1, h2, h2, h2, Q_sg, Q_sg]
 rcases h with h | ⟨k, hk⟩
 ·rw [h]
 ·have h3 : x 0 * r 0 = 0 ∨ x 1 * r 1 = 0 ∨ x 2 * r 2 = 0 := by
   fin_cases k
   exacts [Or.inl (by simp at hk; simp [hk]), Or.inr (Or.inl (by simp at hk; simp [hk])), Or.inr (Or.inr (by simp at hk; simp [hk]))]
  have pm : ∀ e : Fin 3 → ℤˣ, Q (sg (e 0) * sg (e 1) * sg (e 2) * (x 0 * r 0)) (x 1 * r 1) (x 2 * r 2) = Q (x 0 * r 0) (x 1 * r 1) (x 2 * r 2) := by
   intro e
   have : sg (e 0) * sg (e 1) * sg (e 2) = 1 ∨ sg (e 0) * sg (e 1) * sg (e 2) = -1 := by
    rcases sg_or (e 0) with ⟨-, h0⟩ | ⟨-, h0⟩ <;> rcases sg_or (e 1) with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
     rcases sg_or (e 2) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h0, h1, h2] <;> norm_num
   rcases this with h | h <;> rw [h]
   ·rw [one_mul]
   ·rw [neg_one_mul, Q_neg h3]
  rw [pm, pm]
lemma Patch.wd2 {D f N : ℝ × ℝ → Sp} (P : Patch D f N) (x : Sp) {g g' : GG} {z z' : ℝ × ℝ} (hz : z ∈ QQ) (hz' : z' ∈ QQ) (h : be g (f z) = be g' (f z')) :
  qA x (ac g (D z)) = qA x (ac g' (D z')) := by
 obtain ⟨a1, a2, a3⟩ := P.chf z hz
 obtain ⟨b1, b2, b3⟩ := P.chf z' hz'
 change 0 ≤ S3 (f z) at a3; change 0 ≤ S3 (f z') at b3
 have h1 : ∀ k, f z (g.1 k) + cc g * S3 (f z) = f z' (g'.1 k) + cc g' * S3 (f z') := fun k => by rw [← be_ap, ← be_ap, h]
 have s1 := perm3 g.1 (fun k => f z k); have s2 := perm3 g'.1 (fun k => f z' k)
 change _ = S3 (f z) at s1; change _ = S3 (f z') at s2
 have h2 : S3 (f z) * (1 + 3 * cc g) = S3 (f z') * (1 + 3 * cc g') := by
  linear_combination h1 0 + h1 1 + h1 2 - s1 + s2
 have h3 : S3 (f z) = S3 (f z') ∧ (cc g = cc g' ∨ S3 (f z) = 0) := by
  rcases cc_or g with e | e <;> rcases cc_or g' with e' | e' <;> rw [e, e'] at h2 ⊢ <;> norm_num at h2 ⊢
  ·linarith
  ·constructor <;> linarith
  ·constructor <;> linarith
  ·linarith
 have h4 : ∀ k, f z (g.1 k) = f z' (g'.1 k) := fun k => by
  have := h1 k
  rcases h3.2 with e | e
  ·rw [e, h3.1] at this; linarith
  ·rw [← h3.1, e] at this; linarith
 have h5 := sort_uniq ⟨a1, a2⟩ ⟨b1, b2⟩ h4
 have h6 := (P.inj z hz z' hz').2 h5
 rw [← h6]; rw [← h5] at h4
 refine qA_inv x (e := g.2) (e' := g'.2) (r := fun k => D z (g.1 k)) (fun k => ac_ap _ _ _) (fun k => by rw [ac_ap, (P.wall hz _ _).2 (h4 k)]) ?_
 rcases h3.2 with e | e
 ·left; simp only [cc] at e; linarith
 ·right; refine ⟨g.1.symm 2, ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact (P.w2 z hz).2 e
lemma ang1 {x y : Sp} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : InnerProductGeometry.angle x y = Real.arccos (inner ℝ x y) := by
 simp [InnerProductGeometry.angle, hx, hy]
lemma Q_att (x y : Sp) : ∃ e : Fin 3 → ℤˣ, cc (1, e) = 0 ∧ Q (x 0 * y 0) (x 1 * y 1) (x 2 * y 2) = inner ℝ (ac (1, e) x) y ∧
  ∀ y', inner ℝ (ac (1, e) x) y' ≤ Q (x 0 * y' 0) (x 1 * y' 1) (x 2 * y' 2) := by
 have hi : ∀ (e : Fin 3 → ℤˣ) (y : Sp), inner ℝ (ac (1, e) x) y = sg (e 0) * (x 0 * y 0) + sg (e 1) * (x 1 * y 1) + sg (e 2) * (x 2 * y 2) := by
  intro e y; rw [sp_inner, ac_ap, ac_ap, ac_ap]; simp only [Equiv.Perm.coe_one, id]; ring
 have s1 : sg 1 = 1 := by simp [sg]
 have s2 : sg (-1) = -1 := by simp [sg]
 have h : Q (x 0 * y 0) (x 1 * y 1) (x 2 * y 2) = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 ∨ Q (x 0 * y 0) (x 1 * y 1) (x 2 * y 2) = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 ∨
   Q (x 0 * y 0) (x 1 * y 1) (x 2 * y 2) = - (x 0 * y 0) + x 1 * y 1 - x 2 * y 2 ∨ Q (x 0 * y 0) (x 1 * y 1) (x 2 * y 2) = - (x 0 * y 0) - x 1 * y 1 + x 2 * y 2 := by
  unfold Q
  rcases max_choice (max (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) (x 0 * y 0 - x 1 * y 1 - x 2 * y 2)) (max (-(x 0 * y 0) + x 1 * y 1 - x 2 * y 2) (-(x 0 * y 0) - x 1 * y 1 + x 2 * y 2)) with h | h <;> rw [h]
  ·rcases max_choice (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) (x 0 * y 0 - x 1 * y 1 - x 2 * y 2) with h | h <;> rw [h] <;> simp
  ·rcases max_choice (-(x 0 * y 0) + x 1 * y 1 - x 2 * y 2) (-(x 0 * y 0) - x 1 * y 1 + x 2 * y 2) with h | h <;> rw [h] <;> simp
 rcases h with h | h | h | h
 ·refine ⟨![1,1,1], by simp [cc, s1], ?_, fun y' => ?_⟩ <;> rw [hi] <;> simp only [Matrix.cons_val, s1, s2]
  ·rw [h]; ring
  ·have := Q1 (x 0 * y' 0) (x 1 * y' 1) (x 2 * y' 2); linarith
 ·refine ⟨![1,-1,-1], by simp [cc, s1, s2], ?_, fun y' => ?_⟩ <;> rw [hi] <;> simp only [Matrix.cons_val, s1, s2]
  ·rw [h]; ring
  ·have := Q2 (x 0 * y' 0) (x 1 * y' 1) (x 2 * y' 2); linarith
 ·refine ⟨![-1,1,-1], by simp [cc, s1, s2], ?_, fun y' => ?_⟩ <;> rw [hi] <;> simp only [Matrix.cons_val, s1, s2]
  ·rw [h]; ring
  ·have := Q3 (x 0 * y' 0) (x 1 * y' 1) (x 2 * y' 2); linarith
 ·refine ⟨![-1,-1,1], by simp [cc, s1, s2], ?_, fun y' => ?_⟩ <;> rw [hi] <;> simp only [Matrix.cons_val, s1, s2]
  ·rw [h]; ring
  ·have := Q4 (x 0 * y' 0) (x 1 * y' 1) (x 2 * y' 2); linarith
lemma qA_tri {x y y' : Sp} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) : dist (qA x y) (qA x y') ≤ Real.arccos (inner ℝ y y') := by
 have key : ∀ y y' : Sp, ‖y‖ = 1 → ‖y'‖ = 1 → qA x y' ≤ qA x y + Real.arccos (inner ℝ y y') := by
  intro y y' hy hy'
  obtain ⟨e, -, h1, h2⟩ := Q_att x y
  have hn : ‖ac (1, e) x‖ = 1 := by rw [ac_norm, hx]
  have h3 := InnerProductGeometry.angle_le_angle_add_angle (ac (1, e) x) y y'
  rw [ang1 hn hy, ang1 hn hy', ang1 hy hy'] at h3
  unfold qA
  rw [h1]
  exact (Real.antitone_arccos (h2 y')).trans h3
 rw [Real.dist_eq, abs_le]
 have h1 := key y y' hy hy'
 have h2 := key y' y hy' hy
 rw [real_inner_comm] at h2
 constructor <;> linarith
lemma qA_cont (x : Sp) : Continuous (qA x) := by
 unfold qA Q
 exact Real.continuous_arccos.comp (by fun_prop)
lemma arc_small {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y y' : Sp, ‖y‖ = 1 → ‖y'‖ = 1 → dist y y' < δ → Real.arccos (inner ℝ y y') ≤ (1+ε) * dist y y' := by
 refine ⟨min 1 ε, lt_min one_pos hε, fun y y' hy hy' h => ?_⟩
 set θ := Real.arccos (inner ℝ y y') with hθ
 have h0 : 0 ≤ θ := Real.arccos_nonneg _
 have h1 : θ ≤ Real.pi := Real.arccos_le_pi _
 have hc : Real.cos θ = inner ℝ y y' := by
  have := abs_le.1 (abs_real_inner_le_norm y y')
  rw [hy, hy', one_mul] at this
  exact Real.cos_arccos this.1 this.2
 have hs : dist y y' = 2 * Real.sin (θ/2) := by
  have hs0 : 0 ≤ Real.sin (θ/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← sq_eq_sq₀ dist_nonneg (by linarith), dist_eq_norm, norm_sub_sq_real, hy, hy', ← hc]
  have := Real.cos_sq' (θ/2); have h2 := Real.cos_two_mul (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h2
  rw [h2, this]; ring
 have h2 := Real.mul_le_sin (by linarith : 0 ≤ θ/2) (by linarith)
 have hd1 := h.trans_le (min_le_left _ _); have hd2 := h.trans_le (min_le_right _ _)
 have h3 : θ ≤ 2 * dist y y' := by
  have h4 : 2 / Real.pi ≥ 1/2 := by rw [ge_iff_le, div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
  have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ θ/2)
  linarith
 have h5 : θ/2 - (θ/2)^3/6 ≤ Real.sin (θ/2) := by
  rcases h0.eq_or_lt with h | h
  ·rw [← h]; simp
  ·exact (Real.sin_gt_sub_cube (by linarith)).le
 have d0 : 0 ≤ dist y y' := dist_nonneg
 have h6 : θ^2 ≤ 4 * (dist y y')^2 := by nlinarith
 have h7 : (dist y y')^2 * (1+ε) ≤ 2 * ε := by
  have k1 : (dist y y')^2 ≤ dist y y' := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (k1.trans hd1.le) hε.le]
 have h8 : 1 ≤ (1+ε) * (1 - θ^2/24) := by nlinarith
 have h9 := mul_le_mul_of_nonneg_left h8 h0
 have : (1+ε) * (θ - θ^3/24) ≤ (1+ε) * dist y y' := mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by linarith)
 linarith
lemma arc_exists {x y : Sp} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 ≤ (inner ℝ x y : ℝ)) : ∃ γ : ℝ → Sp, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ (∀ t, ‖γ t‖ = 1) ∧
  ∀ t t', t ≤ t' → dist (γ t) (γ t') ≤ Real.arccos (inner ℝ x y) * t' - Real.arccos (inner ℝ x y) * t := by
 set c : ℝ := inner ℝ x y with hc
 set θ := Real.arccos c with hθ
 have hc1 : c ≤ 1 := by have := real_inner_le_norm x y; rwa [hx, hy, one_mul] at this
 have h0 : 0 ≤ θ := Real.arccos_nonneg _
 have hcos : Real.cos θ = c := Real.cos_arccos (by linarith) hc1
 have ix : inner ℝ x x = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
 have iy : inner ℝ y y = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
 rcases hc1.eq_or_lt with h1 | h1
 ·have hxy : x = y := (inner_eq_one_iff_of_norm_eq_one hx hy).1 h1
  refine ⟨fun _ => x, continuous_const, rfl, hxy, fun _ => hx, fun t t' ht => ?_⟩
  rw [dist_self]; nlinarith
 ·have hs : 0 < Real.sin θ := by rw [hθ, Real.sin_arccos]; exact Real.sqrt_pos.2 (by nlinarith)
  have hs2 : Real.sin θ^2 = 1 - c^2 := by rw [Real.sin_sq, hcos]
  set w : Sp := (Real.sin θ)⁻¹ • (y - c • x) with hw
  have xw : inner ℝ x w = (0:ℝ) := by
   rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right, ix, ← hc]; ring
  have ww : inner ℝ w w = (1:ℝ) := by
   rw [hw, real_inner_smul_right, real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, ix, iy, real_inner_comm x y, ← hc]
   have : (Real.sin θ)⁻¹ * ((Real.sin θ)⁻¹ * (1 - c * c - (c * c - c * (c * 1)))) = (Real.sin θ^2)⁻¹ * (1 - c^2) := by ring
   rw [this, ← hs2, inv_mul_cancel₀ (by positivity)]
  let γ : ℝ → Sp := fun t => Real.cos (θ * t) • x + Real.sin (θ * t) • w
  have hi : ∀ t t', inner ℝ (γ t) (γ t') = Real.cos (θ * t - θ * t') := by
   intro t t'
   simp only [γ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ix, ww, xw, real_inner_comm x w, Real.cos_sub]
   ring
  have hn : ∀ t, ‖γ t‖ = 1 := by
   intro t
   have := hi t t
   rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at this
   nlinarith [norm_nonneg (γ t)]
  refine ⟨γ, by fun_prop, by simp [γ], ?_, hn, fun t t' ht => ?_⟩
  ·simp only [γ, mul_one, hcos, hw, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
  ·have h2 : 0 ≤ θ * t' - θ * t := by nlinarith
   rw [← abs_of_nonneg h2, ← sq_le_sq₀ dist_nonneg (abs_nonneg _), dist_eq_norm, norm_sub_sq_real, hn, hn, hi, sq_abs]
   have := Real.one_sub_sq_div_two_le_cos (x := θ * t - θ * t')
   nlinarith
end
noncomputable section
open Topology Finset
lemma ac_mul (g : GG) {e : Fin 3 → ℤˣ} (he : cc (1, e) = 0) (u : Sp) : ∃ g', ac (1, e) (ac g u) = ac g' u ∧ ∀ v, be g' v = be g v := by
 have hm : ∀ a b : ℤˣ, sg (a * b) = sg a * sg b := fun a b => by simp [sg]
 refine ⟨(g.1, fun k => e k * g.2 k), ?_, fun v => ?_⟩
 ·ext k; simp only [ac_ap, hm, Equiv.Perm.coe_one, id]; ring
 ·have : cc (g.1, fun k => e k * g.2 k) = cc g := by
   simp only [cc, hm] at he ⊢
   linear_combination (sg (g.2 0) * sg (g.2 1) * sg (g.2 2)) * he
  ext k; rw [be_ap, be_ap, this]
section
variable {D f N : ℝ × ℝ → Sp} (P : Patch D f N)
include P
lemma Patch.ex {x : Sp} (hx : ‖x‖ = 1) : ∃ g, ∃ z ∈ QQ, x = ac g (D z) := by
 obtain ⟨g, u, h1, h2, h3, e⟩ := ac_surj x
 obtain ⟨z, hz, h⟩ := P.surD u (by rw [← ac_norm g, ← e, hx]) h1 h2 h3
 exact ⟨g, z, hz, by rw [h, e]⟩
lemma Patch.LA : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ g : GG, ∀ z ∈ QQ, ∀ w ∈ QQ, η ≤ dist (ac g (D z)) (ac g (D (1, 0))) → η ≤ dist (ac g (D z)) (ac g (D (0, 1))) →
   η ≤ dist (ac g (D w)) (ac g (D (1, 0))) → η ≤ dist (ac g (D w)) (ac g (D (0, 1))) → dist (ac g (D z)) (ac g (D w)) < δ →
   dist (be g (f z)) (be g (f w)) ≤ (1+ε) * dist (ac g (D z)) (ac g (D w)) := by
 intro η hη ε hε
 obtain ⟨δ, hδ, h⟩ := P.li1 η hη ε hε
 refine ⟨δ, hδ, fun g z hz w hw => ?_⟩
 simp only [ac_dist, be_dist]
 simp only [dist_eq_norm]
 intro h1 h2 h3 h4 h5
 exact h w hw z hz h3 h4 h1 h2 h5
lemma Patch.LB {x : Sp} (hx : ‖x‖ = 1) : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ g : GG, ∀ z ∈ QQ, ∀ w ∈ QQ, η ≤ dist (be g (f z)) (be g (f (1, 0))) → η ≤ dist (be g (f z)) (be g (f (0, 1))) →
   η ≤ dist (be g (f w)) (be g (f (1, 0))) → η ≤ dist (be g (f w)) (be g (f (0, 1))) → dist (be g (f z)) (be g (f w)) < δ →
   dist (qA x (ac g (D z))) (qA x (ac g (D w))) ≤ (1+ε) * dist (be g (f z)) (be g (f w)) := by
 intro η hη ε hε
 have he : 0 < min 1 (ε/3) := lt_min one_pos (by positivity)
 set ε' := min 1 (ε/3) with hε'
 have e1 : ε' ≤ 1 := min_le_left _ _
 have e2 : ε' ≤ ε/3 := min_le_right _ _
 obtain ⟨δ1, hδ1, h1⟩ := arc_small he
 obtain ⟨δ2, hδ2, h2⟩ := P.li2 η hη ε' he
 refine ⟨min δ2 (δ1/2), lt_min hδ2 (by positivity), fun g z hz w hw => ?_⟩
 simp only [be_dist]
 intro k1 k2 k3 k4 k5
 have a1 : dist (D z) (D w) ≤ (1+ε') * dist (f z) (f w) := by
  simp only [dist_eq_norm] at k1 k2 k3 k4 k5 ⊢
  exact h2 w hw z hz k3 k4 k1 k2 (k5.trans_le (min_le_left _ _))
 have a2 := k5.trans_le (min_le_right _ _)
 have d0 : 0 ≤ dist (f z) (f w) := dist_nonneg
 have a3 : dist (D z) (D w) < δ1 := by nlinarith
 have n1 : ‖ac g (D z)‖ = 1 := by rw [ac_norm, P.nD z hz]
 have n2 : ‖ac g (D w)‖ = 1 := by rw [ac_norm, P.nD w hw]
 have a4 := (qA_tri hx n1 n2).trans (h1 _ _ n1 n2 (by rw [ac_dist]; exact a3))
 rw [ac_dist] at a4
 have a5 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 + ε')
 have a6 : (1+ε') * (1+ε') ≤ 1+ε := by nlinarith
 have a7 := mul_le_mul_of_nonneg_right a6 d0
 linarith
end
open OMA.S_mo_425709 in
theorem final : ∃ K : Set Space, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
  ∃ f : UnitSphere → Space, Continuous f ∧ Set.range f = frontier K ∧
   ∀ x y, surfaceEDist (frontier K) (f x) (f y) = ENNReal.ofReal (quotientAngle x y) := by
 obtain ⟨D, f, N, P⟩ := exists_patch
 choose G Z hZ hG using fun x : UnitSphere => P.ex x.2
 have cA : ∀ g : GG, ContinuousOn (fun z => ac g (D z)) QQ := fun g => (ac_cont g).comp_continuousOn P.cD
 have cB : ∀ g : GG, ContinuousOn (fun z => be g (f z)) QQ := fun g => (be_cont g).comp_continuousOn P.cf
 let F : UnitSphere → Sp := fun x => be (G x) (f (Z x))
 have hF : ∀ x : UnitSphere, ∀ g, ∀ z ∈ QQ, x.val = ac g (D z) → F x = be g (f z) := fun x g z hz h =>
  P.wd1 (hZ x) hz ((hG x).symm.trans h)
 have cF : Continuous F := by
  rw [← continuousOn_univ]
  exact cont_tr (γ := Subtype.val) continuous_subtype_val.continuousOn cA cB (fun x _ => P.ex x.2) (fun x _ => hF x)
 have rF : Set.range F = frontier (bod f N) := by
  ext y
  rw [P.fr]
  constructor
  ·rintro ⟨x, rfl⟩; exact ⟨_, _, hZ x, rfl⟩
  ·rintro ⟨g, z, hz, rfl⟩
   exact ⟨⟨ac g (D z), by rw [ac_norm, P.nD z hz]⟩, hF _ g z hz rfl⟩
 refine ⟨bod f N, P.comp, P.conv, P.int0, F, cF, rF, fun x y => ?_⟩
 change _ = ENNReal.ofReal (qA x.val y.val)
 apply le_antisymm
 ·obtain ⟨e, hcc, hq, -⟩ := Q_att x.val y.val
  have hx' : ‖ac (1, e) x.val‖ = 1 := by rw [ac_norm, x.2]
  have hpos : 0 ≤ inner ℝ (ac (1, e) x.val) y.val := by
   rw [← hq]
   have h1 := Q1 (x.val 0 * y.val 0) (x.val 1 * y.val 1) (x.val 2 * y.val 2)
   have h2 := Q2 (x.val 0 * y.val 0) (x.val 1 * y.val 1) (x.val 2 * y.val 2)
   have h3 := Q3 (x.val 0 * y.val 0) (x.val 1 * y.val 1) (x.val 2 * y.val 2)
   have h4 := Q4 (x.val 0 * y.val 0) (x.val 1 * y.val 1) (x.val 2 * y.val 2)
   linarith
  obtain ⟨γ, cγ, h0, h1, hn, hd⟩ := arc_exists hx' y.2 hpos
  rw [← hq] at hd
  change ∀ t t', t ≤ t' → dist (γ t) (γ t') ≤ qA x.val y.val * t' - qA x.val y.val * t at hd
  let φ : ℝ → Sp := fun t => F ⟨γ t, hn t⟩
  have cφ : Continuous φ := cF.comp (cγ.subtype_mk hn)
  have hφ : ∀ u v, u ≤ v → dist (φ u) (φ v) ≤ qA x.val y.val * v - qA x.val y.val * u := fun u v huv =>
   core (V := fun t => qA x.val y.val * t) cA cB P.LA huv cγ.continuousOn (fun t _ => P.ex (hn t)) (fun t _ => hF ⟨γ t, hn t⟩) (fun t _ t' _ h => hd t t' h)
  refine sInf_le_of_le ⟨φ, cφ.continuousOn, ?_, ?_, fun t _ => ?_, rfl⟩ ?_
  ·obtain ⟨g', h2, h3⟩ := ac_mul (G x) hcc (D (Z x))
   have : F ⟨γ 0, hn 0⟩ = be g' (f (Z x)) := hF _ g' _ (hZ x) (by rw [← h2, ← hG x]; exact h0)
   exact this.trans (h3 _)
  ·exact congrArg F (Subtype.ext h1)
  ·rw [← rF]; exact ⟨_, rfl⟩
  ·have q0 : 0 ≤ qA x.val y.val := Real.arccos_nonneg _
   have hL : LipschitzOnWith (qA x.val y.val).toNNReal φ (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    rw [Real.coe_toNNReal _ q0, Real.dist_eq]
    rcases le_total u v with h | h
    ·rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [hφ u v h]
    ·rw [dist_comm, abs_of_nonneg (by linarith)]; linarith [hφ v u h]
   have h2 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc 0 1) (fun t ht => ht)
   have h3 := (monotone_id.monotoneOn (Set.Icc (0:ℝ) 1)).eVariationOn_eq (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
   rw [Set.inter_self] at h3
   refine h2.trans ((mul_le_mul_right h3.le _).trans ?_)
   simp [ENNReal.ofReal]
 ·refine le_sInf ?_
  rintro r ⟨γ, cγ, h0, h1, hm, rfl⟩
  by_cases htop : eVariationOn γ (Set.Icc 0 1) = ⊤
  ·rw [htop]; exact le_top
  have hbv : BoundedVariationOn γ (Set.Icc 0 1) := htop
  have m0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose! g z hz hg using fun t (ht : t ∈ Set.Icc (0:ℝ) 1) => P.fr.1 (hm ht)
  have hφ : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ g', ∀ z' ∈ QQ, γ t = be g' (f z') → qA x.val (ac (g t) (D (z t))) = qA x.val (ac g' (D z')) := fun t ht g' z' hz' h =>
   P.wd2 x.val (hz t ht) hz' ((hg t ht).symm.trans h)
  have hV : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ t' ∈ Set.Icc (0:ℝ) 1, t ≤ t' → dist (γ t) (γ t') ≤
    variationOnFromTo γ (Set.Icc 0 1) 0 t' - variationOnFromTo γ (Set.Icc 0 1) 0 t := by
   intro t ht t' ht' h
   rw [← variationOnFromTo.add hbv.locallyBoundedVariationOn m0 ht ht', add_sub_cancel_left, variationOnFromTo.eq_of_le _ _ h]
   exact (hbv.mono Set.inter_subset_left).dist_le ⟨ht, le_rfl, h⟩ ⟨ht', h, le_rfl⟩
  have h2 := core cB (fun g => (qA_cont x.val).comp_continuousOn (cA g)) (P.LB x.2) zero_le_one cγ (fun t ht => P.fr.1 (hm ht)) hφ hV
  rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ zero_le_one, Set.inter_self] at h2
  rw [hφ 0 m0 _ _ (hZ x) h0, hφ 1 m1 _ _ (hZ y) h1, ← hG, ← hG] at h2
  have h3 : qA x.val x.val = 0 := by
   apply Real.arccos_of_one_le
   have := Q1 (x.val 0 * x.val 0) (x.val 1 * x.val 1) (x.val 2 * x.val 2)
   have h4 := sp_nsq x.val
   rw [x.2] at h4
   linarith
  rw [h3, dist_zero_left] at h2
  exact ENNReal.ofReal_le_of_le_toReal ((le_abs_self _).trans h2)
end
end SG

theorem OMA.solution : type_of% @OMA.S_mo_425709.main := SG.final
