import OMAStatements.S_mo_511069

/-!
# mo-511069: maximum-area and maximum-perimeter shadows at any prescribed angle

For every `θ ∈ [0, π/2]` the convex body `K_θ = {x : ⟪x, v⟫ ≤ h_θ(v) for all unit v}` with the cubic
support function `h_θ(v) = 10 + δ(3Y² − (sin θ·X + cos θ·Z)²) + Y²(Z + ηX)` (`δ = 10⁻⁴`, `η` a small
tilt) has its unique maximum-area shadow along `e₃` and its unique maximum-perimeter shadow along
`(sin θ, 0, cos θ)`, at angle exactly `θ`.

* A general shadow toolkit (first 1,176 lines): a body defined by a smooth support function has
  shadows whose support function is the restriction of `h` to the great circle; their area is
  `½∫(p² − p'²)` (change of variables) and their perimeter is `∫ p`, where perimeter is the
  1-dimensional Hausdorff measure of the boundary. That rests on a curve-length theorem:
  `μH[1]` of an injective C¹ curve is `∫ ‖γ'‖`.
* Closed forms: perimeter `π(20 + δ(2 + ⟪b,u⟫² − 3u₁²))`, uniquely maximal at `±b`; area a
  polynomial in `u`, uniquely maximal at `±e₃` (an exact identity plus elementary bounds).
* Adapters to the statement's normalization: `μH[2] = c · μHE[2]` with `0 < c < ∞`; the intrinsic
  frontier of a shadow is its frontier in the plane.
-/

open MeasureTheory InnerProductSpace Module Real
open scoped RealInnerProductSpace ENNReal

namespace MO511069
abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable def projPerp (u : E3) : E3 →L[ℝ] E3 := (ℝ ∙ u)ᗮ.starProjection
def shadow (K : Set E3) (u : E3) : Set E3 := projPerp u '' K
noncomputable def shadowArea (K : Set E3) (u : E3) : ℝ≥0∞ := μHE[2] (shadow K u)
def shadowBoundary (K : Set E3) (u : E3) : Set E3 :=
  ((↑) : (ℝ ∙ u)ᗮ → E3) '' frontier (((↑) : (ℝ ∙ u)ᗮ → E3) ⁻¹' shadow K u)
noncomputable def shadowPerimeter (K : Set E3) (u : E3) : ℝ≥0∞ := μH[1] (shadowBoundary K u)
def IsUniqueMaxUpToSign {β : Type*} [Preorder β] (f : E3 → β) (u₀ : E3) : Prop :=
  ‖u₀‖ = 1 ∧ ∀ u : E3, ‖u‖ = 1 → f u ≤ f u₀ ∧ (f u₀ ≤ f u → u = u₀ ∨ u = -u₀)

-- proof-file definitions
noncomputable def gc (h : E3 → ℝ) (a b : E3) (φ : ℝ) : ℝ := h (cos φ • a + sin φ • b)
def Kh (h : E3 → ℝ) : Set E3 := {x | ∀ v : E3, ‖v‖ = 1 → ⟪x, v⟫ ≤ h v}
def LpC (p : ℝ → ℝ) : Set ℂ := {z | ∀ θ, z.re * cos θ + z.im * sin θ ≤ p θ}
noncomputable def bdry (p : ℝ → ℝ) (θ : ℝ) : ℂ :=
  (p θ + deriv p θ * Complex.I) * Complex.exp (θ * Complex.I)
noncomputable def planeEmb (a b : E3) : ℂ → E3 := fun z => z.re • a + z.im • b
noncomputable def supportPt (h : E3 → ℝ) (w : E3) : E3 :=
  h w • w + (ℝ ∙ w)ᗮ.starProjection (gradient h w)
structure GoodCircle (p : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 p
  periodic : Function.Periodic p (2 * π)
  pos : ∀ t, 0 < p t
  curv : ∀ t, 0 < p t + deriv (deriv p) t
structure GoodSupport (h : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 h
  circle : ∀ a b : E3, Orthonormal ℝ ![a, b] → GoodCircle (gc h a b)

variable {p : ℝ → ℝ} {h : E3 → ℝ}
-- W1
theorem contDiff_one_deriv_of_two (hp : ContDiff ℝ 2 p) : ContDiff ℝ 1 (deriv p) :=
  hp.deriv'
theorem continuous_deriv_deriv_of_two (hp : ContDiff ℝ 2 p) : Continuous (deriv (deriv p)) :=
  (contDiff_one_deriv_of_two hp).continuous_deriv le_rfl
theorem hasDerivAt_sturmAux (hp : ContDiff ℝ 2 p) (θ t : ℝ) :
    HasDerivAt (fun s => deriv p s * sin (θ - s) + p s * cos (θ - s))
      ((p t + deriv (deriv p) t) * sin (θ - t)) t := by
  have hd : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv p) :=
    (contDiff_one_deriv_of_two hp).differentiable (by norm_num)
  have hs : HasDerivAt (fun s => sin (θ - s)) (-cos (θ - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub θ).sin
  have hc : HasDerivAt (fun s => cos (θ - s)) (sin (θ - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub θ).cos
  exact (((hd1 t).hasDerivAt.mul hs).add ((hd t).hasDerivAt.mul hc)).congr_deriv (by ring)
theorem continuous_sturmKernel (hp : ContDiff ℝ 2 p) (θ : ℝ) :
    Continuous (fun t => (p t + deriv (deriv p) t) * sin (θ - t)) := by
  have h0 : Continuous p := hp.continuous
  have h2 := continuous_deriv_deriv_of_two hp
  fun_prop
/-- Sturm comparison identity. -/
theorem sturm_identity (hp : ContDiff ℝ 2 p) (θ₀ θ : ℝ) :
    ∫ t in θ₀..θ, (p t + deriv (deriv p) t) * sin (θ - t) =
      p θ - (p θ₀ * cos (θ - θ₀) + deriv p θ₀ * sin (θ - θ₀)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sturmAux hp θ t)
    ((continuous_sturmKernel hp θ).intervalIntegrable _ _)]
  simp only [sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
  ring
theorem support_ineq_1d (hp : ContDiff ℝ 2 p) (hc : ∀ t, 0 ≤ p t + deriv (deriv p) t)
    {θ₀ θ : ℝ} (hθ : |θ - θ₀| ≤ π) :
    p θ₀ * cos (θ - θ₀) + deriv p θ₀ * sin (θ - θ₀) ≤ p θ := by
  have key := sturm_identity hp θ₀ θ
  have hb := abs_le.mp hθ
  suffices 0 ≤ ∫ t in θ₀..θ, (p t + deriv (deriv p) t) * sin (θ - t) by linarith
  rcases le_or_gt θ₀ θ with h | h
  · refine intervalIntegral.integral_nonneg h fun t ht => mul_nonneg (hc t) ?_
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg h.le fun t ht => ?_
    have hs : sin (θ - t) = -sin (t - θ) := by rw [← sin_neg, neg_sub]
    rw [hs, mul_neg, neg_neg]
    exact mul_nonneg (hc t)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))
theorem support_ineq_1d_strict (hp : ContDiff ℝ 2 p) (hc : ∀ t, 0 < p t + deriv (deriv p) t)
    {θ₀ θ : ℝ} (hθ : |θ - θ₀| ≤ π) (hne : θ ≠ θ₀) :
    p θ₀ * cos (θ - θ₀) + deriv p θ₀ * sin (θ - θ₀) < p θ := by
  have key := sturm_identity hp θ₀ θ
  have hb := abs_le.mp hθ
  have hk := continuous_sturmKernel hp θ
  suffices 0 < ∫ t in θ₀..θ, (p t + deriv (deriv p) t) * sin (θ - t) by linarith
  rcases lt_or_gt_of_ne hne with h | h
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hk.neg.intervalIntegrable _ _) (fun t ht => ?_) h
    have hs : sin (θ - t) = -sin (t - θ) := by rw [← sin_neg, neg_sub]
    rw [hs, mul_neg, neg_neg]
    exact mul_pos (hc t) (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hk.intervalIntegrable _ _) (fun t ht => ?_) h
    exact mul_pos (hc t) (sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1]))
theorem integral_sq_sub_deriv_sq (hp : ContDiff ℝ 2 p) (hper : Function.Periodic p (2 * π)) :
    ∫ t in (0)..(2 * π), p t * (p t + deriv (deriv p) t) =
      ∫ t in (0)..(2 * π), (p t ^ 2 - deriv p t ^ 2) := by
  have hd : Differentiable ℝ p := hp.differentiable (by norm_num)
  have h1 := contDiff_one_deriv_of_two hp
  have hd1 : Differentiable ℝ (deriv p) := h1.differentiable (by norm_num)
  have hc0 : Continuous p := hp.continuous
  have hc1 : Continuous (deriv p) := h1.continuous
  have hc2 : Continuous (deriv (deriv p)) := continuous_deriv_deriv_of_two hp
  have hperd : deriv p (0 + 2 * π) = deriv p 0 := by
    have hfun : (fun x => p (x + 2 * π)) = p := funext hper
    rw [← deriv_comp_add_const, hfun]
  have hper0 : p (0 + 2 * π) = p 0 := hper 0
  rw [zero_add] at hperd hper0
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * π), HasDerivAt (fun t => p t * deriv p t)
      (deriv p x * deriv p x + p x * deriv (deriv p) x) x :=
    fun x _ => (hd x).hasDerivAt.mul (hd1 x).hasDerivAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x => deriv p x * deriv p x + p x * deriv (deriv p) x)
      |>.intervalIntegrable _ _)
  rw [hperd, hper0, sub_self] at hint
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t => p t * (p t + deriv (deriv p) t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => p t ^ 2 - deriv p t ^ 2).intervalIntegrable _ _)]
  rw [← hint]
  congr 1
  ext t
  ring
-- W2 helpers
lemma orthonormal_two_iff {a b : E3} :
    Orthonormal ℝ ![a, b] ↔ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 := by
  constructor
  · intro hab
    exact ⟨by simpa using hab.1 0, by simpa using hab.1 1,
      by simpa using hab.2 (show (0 : Fin 2) ≠ 1 by decide)⟩
  · rintro ⟨ha, hb, h0⟩
    have h0' : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact h0
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, h0, h0']

lemma exists_frame_aux {u : E3} (hu : ‖u‖ = 1) : ∃ a b : E3, Orthonormal ℝ ![a, b, u] := by
  have hv : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [hu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b 0, b 1, ?_⟩
  have : ![b 0, b 1, u] = ⇑b := by
    funext i; fin_cases i <;> simp [hb 2 rfl]
  rw [this]; exact b.orthonormal

lemma exists_unit_perp {w : E3} (hw : ‖w‖ = 1) : ∃ w' : E3, Orthonormal ℝ ![w, w'] := by
  obtain ⟨a, b, hf⟩ := exists_frame_aux hw
  refine ⟨a, orthonormal_two_iff.2 ⟨hw, by simpa using hf.1 0, ?_⟩⟩
  have := hf.2 (show (2 : Fin 3) ≠ 0 by decide)
  simpa using this

lemma pos_of_goodSupport (hh : GoodSupport h) {w : E3} (hw : ‖w‖ = 1) : 0 < h w := by
  obtain ⟨w', hw'⟩ := exists_unit_perp hw
  simpa [gc] using (hh.circle w w' hw').pos 0

lemma isClosed_Kh : IsClosed (Kh h) := by
  have : Kh h = ⋂ v : E3, ⋂ (_ : ‖v‖ = 1), {x : E3 | ⟪x, v⟫ ≤ h v} := by
    ext x; simp [Kh]
  rw [this]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma Kh_subset_closedBall (hh : GoodSupport h) : ∃ R, Kh h ⊆ Metric.closedBall 0 R := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) 1).bddAbove_image hh.smooth.continuous.continuousOn
  refine ⟨max M 0, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    have hv : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h1 := hx _ hv
    have h2 : h (‖x‖⁻¹ • x) ≤ M := hM ⟨_, by simpa using hv, rfl⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
    rw [this] at h1
    exact le_max_of_le_left (h1.trans h2)

lemma hasDerivAt_gc (hd : Differentiable ℝ h) (a b : E3) (φ : ℝ) :
    HasDerivAt (gc h a b)
      (fderiv ℝ h (cos φ • a + sin φ • b) (-sin φ • a + cos φ • b)) φ := by
  have hc : HasDerivAt (fun t : ℝ => cos t • a + sin t • b) (-sin φ • a + cos φ • b) φ :=
    ((hasDerivAt_cos φ).smul_const a).add ((hasDerivAt_sin φ).smul_const b)
  exact (hd (cos φ • a + sin φ • b)).hasFDerivAt.comp_hasDerivAt φ hc

lemma deriv_gc_zero (hd : Differentiable ℝ h) (a b : E3) :
    deriv (gc h a b) 0 = fderiv ℝ h a b := by
  rw [(hasDerivAt_gc hd a b 0).deriv]
  simp

lemma inner_gradient (w v : E3) : ⟪gradient h w, v⟫ = fderiv ℝ h w v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

lemma inner_supportPt_aux (hh : GoodSupport h) {w w' : E3} (hw : Orthonormal ℝ ![w, w']) :
    ⟪supportPt h w, w⟫ = h w ∧ ⟪supportPt h w, w'⟫ = deriv (gc h w w') 0 := by
  obtain ⟨h1, -, h12⟩ := orthonormal_two_iff.1 hw
  have hd : Differentiable ℝ h := hh.smooth.differentiable (by norm_num)
  have hwK : w' ∈ (ℝ ∙ w)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 h12
  have hP0 : ⟪(ℝ ∙ w)ᗮ.starProjection (gradient h w), w⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 ((ℝ ∙ w)ᗮ.starProjection_apply_mem _)
  have hP1 : ⟪(ℝ ∙ w)ᗮ.starProjection (gradient h w), w'⟫ = ⟪gradient h w, w'⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right,
      (Submodule.starProjection_eq_self_iff).2 hwK]
  constructor
  · rw [supportPt, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1, hP0]
    ring
  · rw [supportPt, inner_add_left, real_inner_smul_left, h12, hP1, inner_gradient,
      deriv_gc_zero hd]
    ring

lemma exists_great_circle {w v : E3} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    ∃ w' : E3, ∃ φ : ℝ, Orthonormal ℝ ![w, w'] ∧ 0 ≤ φ ∧ φ ≤ π ∧
      v = cos φ • w + sin φ • w' := by
  set c := ⟪w, v⟫ with hc
  set r := v - c • w with hr
  have hrw : ⟪w, r⟫ = 0 := by
    rw [hr, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]; ring
  have hnr : ‖r‖ ^ 2 = 1 - c ^ 2 := by
    rw [hr, norm_sub_sq_real, norm_smul, real_inner_smul_right, hv, hw, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hc1 : |c| ≤ 1 := by simpa [hv, hw] using abs_real_inner_le_norm w v
  obtain ⟨w', hon, hrw'⟩ : ∃ w' : E3, Orthonormal ℝ ![w, w'] ∧ r = ‖r‖ • w' := by
    by_cases hr0 : r = 0
    · obtain ⟨w', hw'⟩ := exists_unit_perp hw
      exact ⟨w', hw', by simp [hr0]⟩
    · have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr0
      refine ⟨‖r‖⁻¹ • r, orthonormal_two_iff.2 ⟨hw, ?_, ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_right, hrw, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨w', Real.arccos c, hon, Real.arccos_nonneg c, Real.arccos_le_pi c, ?_⟩
  rw [Real.cos_arccos (abs_le.1 hc1).1 (abs_le.1 hc1).2, Real.sin_arccos, ← hnr,
    Real.sqrt_sq (norm_nonneg r), ← hrw', hr, add_sub_cancel]

-- W2
theorem isCompact_Kh (hh : GoodSupport h) : IsCompact (Kh h) := by
  obtain ⟨R, hR⟩ := Kh_subset_closedBall hh
  exact Metric.isCompact_of_isClosed_isBounded isClosed_Kh (Metric.isBounded_closedBall.subset hR)
theorem convex_Kh : Convex ℝ (Kh h) := by
  intro x hx y hy a b ha hb hab v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, v⟫ + b * ⟪y, v⟫ ≤ a * h v + b * h v :=
        add_le_add (mul_le_mul_of_nonneg_left (hx v hv) ha)
          (mul_le_mul_of_nonneg_left (hy v hv) hb)
    _ = h v := by rw [← add_mul, hab, one_mul]
theorem zero_mem_interior_Kh (hh : GoodSupport h) : (0 : E3) ∈ interior (Kh h) := by
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hh.smooth.continuous.continuousOn
  have hmpos : 0 < h m := pos_of_goodSupport hh (by simpa using hm)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hmpos) fun x hx v hv => ?_
  have h1 : ⟪x, v⟫ ≤ ‖x‖ := by simpa [hv] using real_inner_le_norm x v
  have h2 : h m ≤ h v := isMinOn_iff.1 hmin v (by simpa using hv)
  rw [mem_ball_zero_iff] at hx
  linarith
theorem supportPt_mem (hh : GoodSupport h) {w : E3} (hw : ‖w‖ = 1) : supportPt h w ∈ Kh h := by
  intro v hv
  obtain ⟨w', φ, hon, hφ0, hφπ, rfl⟩ := exists_great_circle hw hv
  obtain ⟨e1, e2⟩ := inner_supportPt_aux hh hon
  have hg := hh.circle w w' hon
  have key := support_ineq_1d (p := gc h w w') hg.smooth (fun t => (hg.curv t).le)
    (θ₀ := 0) (θ := φ) (by rw [sub_zero, abs_of_nonneg hφ0]; exact hφπ)
  have h0 : gc h w w' 0 = h w := by simp [gc]
  have hφ : gc h w w' φ = h (cos φ • w + sin φ • w') := rfl
  rw [sub_zero, h0, hφ] at key
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, e1, e2]
  linarith
theorem inner_supportPt (hh : GoodSupport h) {w w' : E3} (hw : Orthonormal ℝ ![w, w']) :
    ⟪supportPt h w, w⟫ = h w ∧ ⟪supportPt h w, w'⟫ = deriv (gc h w w') 0 :=
  inner_supportPt_aux hh hw
theorem exists_frame {u : E3} (hu : ‖u‖ = 1) : ∃ a b : E3, Orthonormal ℝ ![a, b, u] :=
  exists_frame_aux hu
-- W3
-- W3 helpers: a continuous 2π-periodic real function attains its maximum.
theorem exists_max_periodic {F : ℝ → ℝ} (hF : Continuous F)
    (hper : Function.Periodic F (2 * π)) : ∃ θ₀, ∀ θ, F θ ≤ F θ₀ := by
  obtain ⟨x, ⟨θ₀, rfl⟩, hx⟩ :=
    (hper.compact_of_continuous two_pi_pos.ne' hF).exists_isGreatest (Set.range_nonempty F)
  exact ⟨θ₀, fun θ => hx ⟨θ, rfl⟩⟩

-- every real is congruent mod 2π to a point of any window of length 2π
theorem exists_shift_mem_Ico (a θ : ℝ) : ∃ k : ℤ, θ - k * (2 * π) ∈ Set.Ico a (a + 2 * π) := by
  refine ⟨toIcoDiv two_pi_pos a θ, ?_⟩
  have h := toIcoMod_mem_Ico two_pi_pos a θ
  rwa [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at h

theorem bdry_re (θ : ℝ) : (bdry p θ).re = p θ * cos θ - deriv p θ * sin θ := by
  simp [bdry, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

theorem bdry_im (θ : ℝ) : (bdry p θ).im = p θ * sin θ + deriv p θ * cos θ := by
  simp [bdry, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

-- L8: the planar support identity for the boundary point
theorem inner_bdry (θ₀ θ : ℝ) :
    (bdry p θ₀).re * cos θ + (bdry p θ₀).im * sin θ =
      p θ₀ * cos (θ - θ₀) + deriv p θ₀ * sin (θ - θ₀) := by
  rw [bdry_re, bdry_im, cos_sub, sin_sub]; ring

theorem inner_bdry_self (θ : ℝ) : (bdry p θ).re * cos θ + (bdry p θ).im * sin θ = p θ := by
  rw [inner_bdry]; simp

theorem inner_bdry_le (hp : GoodCircle p) (θ₀ θ : ℝ) :
    (bdry p θ₀).re * cos θ + (bdry p θ₀).im * sin θ ≤ p θ := by
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico (θ₀ - π) θ
  have h1 := support_ineq_1d hp.smooth (fun t => (hp.curv t).le) (θ₀ := θ₀)
    (θ := θ - k * (2 * π)) (by rw [abs_le]; constructor <;> linarith [hk.1, hk.2])
  have hc : cos (θ - k * (2 * π) - θ₀) = cos (θ - θ₀) := by
    rw [show θ - k * (2 * π) - θ₀ = (θ - θ₀) - k * (2 * π) by ring, cos_sub_int_mul_two_pi]
  have hs : sin (θ - k * (2 * π) - θ₀) = sin (θ - θ₀) := by
    rw [show θ - k * (2 * π) - θ₀ = (θ - θ₀) - k * (2 * π) by ring, sin_sub_int_mul_two_pi]
  rw [hc, hs, hp.periodic.sub_int_mul_eq] at h1
  rw [inner_bdry]; exact h1

theorem inner_bdry_lt (hp : GoodCircle p) {θ₀ θ : ℝ} (hne : ∀ k : ℤ, θ - k * (2 * π) ≠ θ₀) :
    (bdry p θ₀).re * cos θ + (bdry p θ₀).im * sin θ < p θ := by
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico (θ₀ - π) θ
  have h1 := support_ineq_1d_strict hp.smooth hp.curv (θ₀ := θ₀)
    (θ := θ - k * (2 * π)) (by rw [abs_le]; constructor <;> linarith [hk.1, hk.2]) (hne k)
  have hc : cos (θ - k * (2 * π) - θ₀) = cos (θ - θ₀) := by
    rw [show θ - k * (2 * π) - θ₀ = (θ - θ₀) - k * (2 * π) by ring, cos_sub_int_mul_two_pi]
  have hs : sin (θ - k * (2 * π) - θ₀) = sin (θ - θ₀) := by
    rw [show θ - k * (2 * π) - θ₀ = (θ - θ₀) - k * (2 * π) by ring, sin_sub_int_mul_two_pi]
  rw [hc, hs, hp.periodic.sub_int_mul_eq] at h1
  rw [inner_bdry]; exact h1

theorem bdry_mem_LpC (hp : GoodCircle p) (θ₀ : ℝ) : bdry p θ₀ ∈ LpC p :=
  fun θ => inner_bdry_le hp θ₀ θ

theorem isClosed_LpC : IsClosed (LpC p) := by
  have : LpC p = ⋂ θ, {z : ℂ | z.re * cos θ + z.im * sin θ ≤ p θ} := by
    ext z; simp [LpC]
  rw [this]
  exact isClosed_iInter fun θ => isClosed_le
    ((Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const))
    continuous_const

theorem inner_le_norm (u : ℂ) (θ : ℝ) : u.re * cos θ + u.im * sin θ ≤ ‖u‖ := by
  have h1 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 := cos_sq_add_sin_sq θ
  have h3 : ‖u‖ ^ 2 - (u.re * cos θ + u.im * sin θ) ^ 2 = (u.re * sin θ - u.im * cos θ) ^ 2 := by
    rw [h1]; linear_combination (-(u.re ^ 2 + u.im ^ 2)) * h2
  have h4 : (u.re * cos θ + u.im * sin θ) ^ 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (u.re * sin θ - u.im * cos θ)]
  exact (abs_le_of_sq_le_sq' h4 (norm_nonneg u)).2

theorem inner_ofReal_mul (r : ℝ) (w : ℂ) (θ : ℝ) :
    ((r : ℂ) * w).re * cos θ + ((r : ℂ) * w).im * sin θ = r * (w.re * cos θ + w.im * sin θ) := by
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

-- a point touching the bound in some direction is not interior
theorem not_mem_interior_LpC_of_touch {z : ℂ} {θ : ℝ}
    (h0 : z.re * cos θ + z.im * sin θ = p θ) : z ∉ interior (LpC p) := by
  intro hz
  rw [mem_interior_iff_mem_nhds] at hz
  have hc : Continuous (fun t : ℝ => z + (t : ℂ) * (⟨cos θ, sin θ⟩ : ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h1 : (fun t : ℝ => z + (t : ℂ) * (⟨cos θ, sin θ⟩ : ℂ)) ⁻¹' LpC p ∈ nhds (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hm := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have h2 := hm θ
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h2
  have key : (z.re + ε / 2 * cos θ) * cos θ + (z.im + ε / 2 * sin θ) * sin θ = p θ + ε / 2 := by
    linear_combination h0 + ε / 2 * cos_sq_add_sin_sq θ
  linarith

-- a frontier point touches the bound in some direction (compactness of the circle)
theorem exists_touch_of_mem_frontier (hp : GoodCircle p) {z : ℂ} (hz : z ∈ frontier (LpC p)) :
    ∃ θ, z.re * cos θ + z.im * sin θ = p θ := by
  by_contra hne
  push Not at hne
  have hzL : z ∈ LpC p := isClosed_LpC.frontier_subset hz
  have hlt : ∀ θ, z.re * cos θ + z.im * sin θ < p θ := fun θ => lt_of_le_of_ne (hzL θ) (hne θ)
  have hpc : Continuous p := hp.smooth.continuous
  obtain ⟨θ₀, hθ₀⟩ := exists_max_periodic (F := fun θ => (z.re * cos θ + z.im * sin θ) - p θ)
    (((continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin)).sub hpc)
    (fun θ => by simp only [cos_add_two_pi, sin_add_two_pi, hp.periodic θ])
  have hm : 0 < p θ₀ - (z.re * cos θ₀ + z.im * sin θ₀) := by linarith [hlt θ₀]
  have hball : Metric.ball z (p θ₀ - (z.re * cos θ₀ + z.im * sin θ₀)) ⊆ LpC p := by
    intro w hw θ
    have h1 := hθ₀ θ
    have h2 := inner_le_norm (w - z) θ
    rw [Metric.mem_ball, dist_eq_norm] at hw
    simp only [Complex.sub_re, Complex.sub_im] at h2
    linarith
  exact hz.2 (mem_interior.2 ⟨_, hball, Metric.isOpen_ball, Metric.mem_ball_self hm⟩)

-- move a touching direction into [0, 2π)
theorem touch_shift (hp : GoodCircle p) {w : ℂ} {θ : ℝ}
    (h0 : w.re * cos θ + w.im * sin θ = p θ) :
    ∃ θ' ∈ Set.Ico 0 (2 * π), w.re * cos θ' + w.im * sin θ' = p θ' := by
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico 0 θ
  rw [zero_add] at hk
  refine ⟨θ - k * (2 * π), hk, ?_⟩
  rw [cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, hp.periodic.sub_int_mul_eq]
  exact h0

-- first-order condition: a point of LpC touching the bound in direction θ₀ is bdry θ₀
theorem eq_bdry_of_touch (hp : GoodCircle p) {w : ℂ} (hw : w ∈ LpC p) {θ₀ : ℝ}
    (h0 : w.re * cos θ₀ + w.im * sin θ₀ = p θ₀) : w = bdry p θ₀ := by
  have hmin : IsLocalMin (fun θ => p θ - (w.re * cos θ + w.im * sin θ)) θ₀ := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have := hw θ
    simp only
    linarith
  have hpd : HasDerivAt p (deriv p θ₀) θ₀ :=
    ((hp.smooth.differentiable (by norm_num)) θ₀).hasDerivAt
  have hd := hpd.sub (((hasDerivAt_cos θ₀).const_mul w.re).add
    ((hasDerivAt_sin θ₀).const_mul w.im))
  have h1 := hmin.hasDerivAt_eq_zero hd
  have hcs := sin_sq_add_cos_sq θ₀
  apply Complex.ext
  · rw [bdry_re]
    linear_combination cos θ₀ * h0 + sin θ₀ * h1 - w.re * hcs
  · rw [bdry_im]
    linear_combination sin θ₀ * h0 - cos θ₀ * h1 - w.im * hcs

theorem bdry_ne_zero (hp : GoodCircle p) (θ : ℝ) : bdry p θ ≠ 0 := by
  intro h
  have h1 := inner_bdry_self (p := p) θ
  rw [h] at h1
  simp only [Complex.zero_re, Complex.zero_im, zero_mul, add_zero] at h1
  linarith [hp.pos θ]

theorem ofReal_mul_bdry_mem (hp : GoodCircle p) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) (θ₀ : ℝ) :
    (r : ℂ) * bdry p θ₀ ∈ LpC p := by
  intro θ
  rw [inner_ofReal_mul]
  have h1 := inner_bdry_le hp θ₀ θ
  have h2 := hp.pos θ
  nlinarith [hr.1, hr.2]

theorem exists_pos_inner {z : ℂ} (hz : z ≠ 0) : ∃ θ, 0 < z.re * cos θ + z.im * sin θ := by
  refine ⟨Complex.arg z, ?_⟩
  rw [Complex.cos_arg hz, Complex.sin_arg]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : z.re * (z.re / ‖z‖) + z.im * (z.im / ‖z‖) = (z.re ^ 2 + z.im ^ 2) / ‖z‖ := by ring
  rw [h2, ← h1]
  positivity

-- star-shapedness: each nonzero point of LpC is a scaled boundary point
theorem exists_ofReal_mul_bdry (hp : GoodCircle p) {z : ℂ} (hz : z ∈ LpC p) (hz0 : z ≠ 0) :
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ θ ∈ Set.Ico 0 (2 * π), (r : ℂ) * bdry p θ = z := by
  have hpc : Continuous p := hp.smooth.continuous
  obtain ⟨θ₀, hθ₀⟩ := exists_max_periodic (F := fun θ => (z.re * cos θ + z.im * sin θ) / p θ)
    ((((continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin))).div hpc
      (fun t => (hp.pos t).ne'))
    (fun θ => by simp only [cos_add_two_pi, sin_add_two_pi, hp.periodic θ])
  obtain ⟨m, hm⟩ : ∃ m, m = (z.re * cos θ₀ + z.im * sin θ₀) / p θ₀ := ⟨_, rfl⟩
  obtain ⟨θ₁, hθ₁⟩ := exists_pos_inner hz0
  have hm_pos : 0 < m := hm ▸ lt_of_lt_of_le (div_pos hθ₁ (hp.pos θ₁)) (hθ₀ θ₁)
  have hm_le : m ≤ 1 := hm ▸ (div_le_one (hp.pos θ₀)).2 (hz θ₀)
  have hle : ∀ θ, z.re * cos θ + z.im * sin θ ≤ m * p θ := fun θ =>
    (div_le_iff₀ (hp.pos θ)).1 (hm ▸ hθ₀ θ)
  have hx0 : z.re * cos θ₀ + z.im * sin θ₀ = m * p θ₀ := by
    rw [hm]; field_simp [(hp.pos θ₀).ne']
  have hwL : ((m⁻¹ : ℝ) : ℂ) * z ∈ LpC p := by
    intro θ
    rw [inner_ofReal_mul, inv_mul_le_iff₀ hm_pos]
    exact hle θ
  have hw0 : (((m⁻¹ : ℝ) : ℂ) * z).re * cos θ₀ + (((m⁻¹ : ℝ) : ℂ) * z).im * sin θ₀ = p θ₀ := by
    rw [inner_ofReal_mul, hx0, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  obtain ⟨θ', hθ'I, hθ'⟩ := touch_shift hp hw0
  refine ⟨m, ⟨hm_pos, hm_le⟩, θ', hθ'I, ?_⟩
  rw [← eq_bdry_of_touch hp hwL hθ', ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hm_pos.ne', Complex.ofReal_one, one_mul]

-- the radius of a scaled boundary point is determined by the point
theorem radius_le_of_eq (hp : GoodCircle p) {r₁ r₂ θ₁ θ₂ : ℝ}
    (h : (r₁ : ℂ) * bdry p θ₁ = (r₂ : ℂ) * bdry p θ₂) (hr₂ : 0 < r₂) : r₁ ≤ r₂ := by
  have h1 := congrArg (fun w : ℂ => w.re * cos θ₁ + w.im * sin θ₁) h
  simp only [inner_ofReal_mul, inner_bdry_self] at h1
  have h2 := inner_bdry_le hp θ₂ θ₁
  have h3 := hp.pos θ₁
  nlinarith

theorem frontier_LpC (hp : GoodCircle p) : frontier (LpC p) = bdry p '' Set.Ico 0 (2 * π) := by
  ext z
  constructor
  · intro hz
    obtain ⟨θ, hθ⟩ := exists_touch_of_mem_frontier hp hz
    obtain ⟨θ', hθ'I, hθ'⟩ := touch_shift hp hθ
    exact ⟨θ', hθ'I, (eq_bdry_of_touch hp (isClosed_LpC.frontier_subset hz) hθ').symm⟩
  · rintro ⟨θ, -, rfl⟩
    exact ⟨subset_closure (bdry_mem_LpC hp θ), not_mem_interior_LpC_of_touch (inner_bdry_self θ)⟩

theorem injOn_bdry (hp : GoodCircle p) : Set.InjOn (bdry p) (Set.Ico 0 (2 * π)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  by_contra hne
  have hk : ∀ k : ℤ, θ₂ - k * (2 * π) ≠ θ₁ := by
    intro k hk
    have hpi := pi_pos
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · simp only [Int.cast_zero, zero_mul, sub_zero] at hk
      exact hne hk.symm
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have h1 := inner_bdry_lt hp hk
  rw [heq, inner_bdry_self] at h1
  exact lt_irrefl _ h1

theorem LpC_param (hp : GoodCircle p) :
    LpC p \ {0} = (fun q : ℝ × ℝ => (q.1 : ℂ) * bdry p q.2) '' (Set.Ioc 0 1 ×ˢ Set.Ico 0 (2 * π)) ∧
    Set.InjOn (fun q : ℝ × ℝ => (q.1 : ℂ) * bdry p q.2) (Set.Ioc 0 1 ×ˢ Set.Ico 0 (2 * π)) := by
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hz0⟩
      obtain ⟨r, hr, θ, hθ, rfl⟩ := exists_ofReal_mul_bdry hp hz hz0
      exact ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      refine ⟨ofReal_mul_bdry_mem hp hr θ, ?_⟩
      simp only [Set.mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
      exact ⟨hr.1.ne', bdry_ne_zero hp θ⟩
  · rintro ⟨r₁, θ₁⟩ ⟨hr₁, hθ₁⟩ ⟨r₂, θ₂⟩ ⟨hr₂, hθ₂⟩ heq
    simp only at heq
    have hr : r₁ = r₂ := le_antisymm (radius_le_of_eq hp heq hr₂.1)
      (radius_le_of_eq hp heq.symm hr₁.1)
    subst hr
    have hb : bdry p θ₁ = bdry p θ₂ :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr₁.1.ne') heq
    exact Prod.ext rfl (injOn_bdry hp hθ₁ hθ₂ hb)
-- W4
/-- Real part of `bdry p θ`. -/
noncomputable def bdX (p : ℝ → ℝ) (θ : ℝ) : ℝ := p θ * cos θ - deriv p θ * sin θ
/-- Imaginary part of `bdry p θ`. -/
noncomputable def bdY (p : ℝ → ℝ) (θ : ℝ) : ℝ := p θ * sin θ + deriv p θ * cos θ
/-- The map `(r, θ) ↦ r • bdry p θ`, read in `ℝ × ℝ`. -/
noncomputable def polMap (p : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 * bdX p q.2, q.1 * bdY p q.2)

theorem measurableEquivRealProd_mul_bdry (q : ℝ × ℝ) :
    Complex.measurableEquivRealProd ((q.1 : ℂ) * bdry p q.2) = polMap p q := by
  rw [Complex.measurableEquivRealProd_apply, polMap, bdry, Complex.exp_mul_I, bdX, bdY,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ext <;> simp only <;> ring

theorem contDiff_one_deriv (hp : ContDiff ℝ 2 p) : ContDiff ℝ 1 (deriv p) :=
  (contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact hp) |>.2.2

theorem hasDerivAt_self_of_contDiff (hp : ContDiff ℝ 2 p) (θ : ℝ) :
    HasDerivAt p (deriv p θ) θ :=
  ((hp.differentiable (by norm_num)) θ).hasDerivAt

theorem hasDerivAt_deriv_of_contDiff (hp : ContDiff ℝ 2 p) (θ : ℝ) :
    HasDerivAt (deriv p) (deriv (deriv p) θ) θ :=
  (((contDiff_one_deriv hp).differentiable (by norm_num)) θ).hasDerivAt

theorem hasDerivAt_bdX (hp : ContDiff ℝ 2 p) (θ : ℝ) :
    HasDerivAt (bdX p) (-(p θ + deriv (deriv p) θ) * sin θ) θ := by
  have := ((hasDerivAt_self_of_contDiff hp θ).mul (hasDerivAt_cos θ)).sub
    ((hasDerivAt_deriv_of_contDiff hp θ).mul (hasDerivAt_sin θ))
  exact this.congr_deriv (by ring)

theorem hasDerivAt_bdY (hp : ContDiff ℝ 2 p) (θ : ℝ) :
    HasDerivAt (bdY p) ((p θ + deriv (deriv p) θ) * cos θ) θ := by
  have := ((hasDerivAt_self_of_contDiff hp θ).mul (hasDerivAt_sin θ)).add
    ((hasDerivAt_deriv_of_contDiff hp θ).mul (hasDerivAt_cos θ))
  exact this.congr_deriv (by ring)

/-- The derivative of `polMap p` at `q`. -/
noncomputable def polMapDeriv (p : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![bdX p q.2, q.1 * (-(p q.2 + deriv (deriv p) q.2) * sin q.2);
      bdY p q.2, q.1 * ((p q.2 + deriv (deriv p) q.2) * cos q.2)]).toContinuousLinearMap

theorem hasFDerivAt_polMap (hp : ContDiff ℝ 2 p) (q : ℝ × ℝ) :
    HasFDerivAt (polMap p) (polMapDeriv p q) q := by
  unfold polMapDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  refine (HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasFDerivAt_fst.mul ((hasDerivAt_bdX hp q.2).comp_hasFDerivAt q hasFDerivAt_snd))
      (hasFDerivAt_fst.mul ((hasDerivAt_bdY hp q.2).comp_hasFDerivAt q hasFDerivAt_snd))
      ).congr_fderiv ?_
  ext <;> simp

theorem det_polMapDeriv (q : ℝ × ℝ) :
    (polMapDeriv p q).det = q.1 * (p q.2 * (p q.2 + deriv (deriv p) q.2)) := by
  unfold polMapDeriv bdX bdY
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination (q.1 * (p q.2 + deriv (deriv p) q.2) * p q.2) * sin_sq_add_cos_sq q.2

theorem lintegral_Ioc_ofReal_id :
    ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  · norm_num
  · exact (continuous_id.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hx.1.le)

theorem lintegral_Ico_ofReal {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) {b : ℝ}
    (hb : 0 ≤ b) :
    ∫⁻ t in Set.Ico 0 b, ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in (0)..b, g t) := by
  rw [intervalIntegral.integral_of_le hb, ofReal_integral_eq_lintegral_ofReal,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  · exact (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun x => hg0 x)

theorem volume_LpC (hp : GoodCircle p) :
    volume (LpC p) = ENNReal.ofReal (1 / 2 * ∫ t in (0)..(2 * π), (p t ^ 2 - deriv p t ^ 2)) := by
  obtain ⟨himg, hinj⟩ := LpC_param hp
  set S := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ico 0 (2 * π) with hSdef
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  set g : ℝ → ℝ := fun t => p t * (p t + deriv (deriv p) t) with hgdef
  have hgc : Continuous g :=
    hp.smooth.continuous.mul (hp.smooth.continuous.add
      ((contDiff_one_deriv hp.smooth).continuous_deriv le_rfl))
  have hg0 : ∀ t, 0 ≤ g t := fun t => (mul_pos (hp.pos t) (hp.curv t)).le
  have hinj' : Set.InjOn (polMap p) S := by
    intro x hx y hy hxy
    apply hinj hx hy
    apply Complex.measurableEquivRealProd.injective
    rw [measurableEquivRealProd_mul_bdry, measurableEquivRealProd_mul_bdry]
    exact hxy
  have h1 : volume (LpC p) = volume (LpC p \ {0}) := (measure_sdiff_null (measure_singleton 0)).symm
  have h2 : volume (LpC p \ {0}) = volume (polMap p '' S) := by
    rw [himg, ← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    congr 1
    have : polMap p '' S = Complex.measurableEquivRealProd ''
        ((fun q : ℝ × ℝ => (q.1 : ℂ) * bdry p q.2) '' S) := by
      rw [Set.image_image]
      exact Set.image_congr (fun q _ => (measurableEquivRealProd_mul_bdry q).symm)
    rw [this, Set.preimage_image_eq _ Complex.measurableEquivRealProd.injective]
  have h3 : volume (polMap p '' S) = ∫⁻ x in S, ENNReal.ofReal |(polMapDeriv p x).det| :=
    (lintegral_abs_det_fderiv_eq_addHaar_image volume hS
      (fun x _ => (hasFDerivAt_polMap hp.smooth x).hasFDerivWithinAt) hinj').symm
  have h4 : ∫⁻ x in S, ENNReal.ofReal |(polMapDeriv p x).det| =
      ∫⁻ x in S, ENNReal.ofReal x.1 * ENNReal.ofReal (g x.2) := by
    refine setLIntegral_congr_fun hS (fun x hx => ?_)
    rw [det_polMapDeriv, abs_of_nonneg (mul_nonneg hx.1.1.le (hg0 x.2)),
      ENNReal.ofReal_mul hx.1.1.le]
  have h5 : ∫⁻ x in S, ENNReal.ofReal x.1 * ENNReal.ofReal (g x.2) =
      (∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r) *
        ∫⁻ t in Set.Ico 0 (2 * π), ENNReal.ofReal (g t) := by
    rw [hSdef, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul measurable_id.ennreal_ofReal.aemeasurable
      hgc.measurable.ennreal_ofReal.aemeasurable
  rw [h1, h2, h3, h4, h5, lintegral_Ioc_ofReal_id, lintegral_Ico_ofReal hgc hg0 (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), hgdef,
    integral_sq_sub_deriv_sq hp.smooth hp.periodic]
-- W5
section W5helpers
open Set Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Upper bound on one piece: a curve with speed at most `M` on `[s, t]` has image of
one-dimensional Hausdorff measure at most `M * (t - s)`. -/
theorem hausdorffMeasure_image_Icc_le_of_norm_le {γ γ' : ℝ → F} {s t M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x ∈ Icc s t, HasDerivWithinAt γ (γ' x) (Icc s t) x)
    (hb : ∀ x ∈ Icc s t, ‖γ' x‖ ≤ M) :
    μH[1] (γ '' Icc s t) ≤ ENNReal.ofReal (M * (t - s)) := by
  have hL : LipschitzOnWith M.toNNReal γ (Icc s t) :=
    (convex_Icc s t).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd (fun x hx => by
      rw [← norm_toNNReal]; exact Real.toNNReal_le_toNNReal (hb x hx))
  calc μH[1] (γ '' Icc s t) ≤ (M.toNNReal : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc s t) :=
        hL.hausdorffMeasure_image_le zero_le_one
    _ = ENNReal.ofReal (M * (t - s)) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one, ENNReal.ofReal_mul hM]
        rfl

/-- Lower bound on one piece (chord bound): the image of `[s, t]` under a continuous curve has
one-dimensional Hausdorff measure at least the chord length `‖γ t - γ s‖`. -/
theorem ofReal_norm_sub_le_hausdorffMeasure_image {γ : ℝ → F} {s t : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn γ (Icc s t)) :
    ENNReal.ofReal ‖γ t - γ s‖ ≤ μH[1] (γ '' Icc s t) := by
  obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' ℝ (γ t - γ s)
  have hgL : LipschitzWith 1 g :=
    g.lipschitz.weaken (by rw [← NNReal.coe_le_coe]; simpa using hg1)
  have hsub : Icc (g (γ s)) (g (γ t)) ⊆ g '' (γ '' Icc s t) := by
    rw [← image_comp]
    exact intermediate_value_Icc hst (g.continuous.comp_continuousOn hc)
  calc ENNReal.ofReal ‖γ t - γ s‖ = μH[1] (Icc (g (γ s)) (g (γ t))) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, ← map_sub, hg]
        rfl
    _ ≤ μH[1] (g '' (γ '' Icc s t)) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (γ '' Icc s t) :=
        hgL.hausdorffMeasure_image_le zero_le_one (γ '' Icc s t)
    _ = μH[1] (γ '' Icc s t) := by simp

omit [NormedSpace ℝ F] in
/-- Additivity: if `γ` is continuous on `[a, b]` and injective on `[a, b)`, then for
`a ≤ s ≤ t ≤ b` the measure of `γ '' [a, t]` splits at `s`. -/
theorem hausdorffMeasure_image_Icc_add {γ : ℝ → F} {a s t b : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) (hc : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b)) :
    μH[1] (γ '' Icc a t) = μH[1] (γ '' Icc a s) + μH[1] (γ '' Icc s t) := by
  have := Measure.nullSingletonClass_hausdorff F zero_lt_one
  have hmeas : MeasurableSet (γ '' Icc s t) :=
    ((isCompact_Icc.image_of_continuousOn
      (hc.mono (Icc_subset_Icc has htb))).isClosed).measurableSet
  have hinter : γ '' Icc a s ∩ γ '' Icc s t ⊆ {γ s, γ b} := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    by_cases hvb : v = b
    · right; rw [← hvu, hvb]
    · have hv' : v ∈ Ico a b := ⟨has.trans hv.1, lt_of_le_of_ne (hv.2.trans htb) hvb⟩
      have hu' : u ∈ Ico a b := ⟨hu.1, lt_of_le_of_lt (hu.2.trans hv.1) hv'.2⟩
      have huv : v = u := hinj hv' hu' hvu
      left; rw [show u = s by linarith [hu.2, hv.1]]
  have h0 : μH[1] (γ '' Icc a s ∩ γ '' Icc s t) = 0 :=
    measure_mono_null hinter ((Set.toFinite _).measure_zero _)
  rw [← Icc_union_Icc_eq_Icc has hst, image_union, ← measure_union_add_inter _ hmeas, h0,
    add_zero]

/-- Right derivative of the arc-measure function. -/
theorem hasDerivWithinAt_hausdorffMeasure_image {γ γ' : ℝ → F} {a b M : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hc : ContinuousOn γ' (Icc a b)) (hinj : InjOn γ (Ico a b))
    (hM : ∀ s t, a ≤ s → s ≤ t → t ≤ b → μH[1] (γ '' Icc s t) ≤ ENNReal.ofReal (M * (t - s)))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivWithinAt (fun t => (μH[1] (γ '' Icc a t)).toReal) ‖γ' x‖ (Ioi x) x := by
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have hfin : ∀ s t, a ≤ s → s ≤ t → t ≤ b → μH[1] (γ '' Icc s t) ≠ ⊤ :=
    fun s t h1 h2 h3 => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM s t h1 h2 h3)
  have hxI : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hγx : HasDerivAt γ (γ' x) x := (hd x (Ioo_subset_Icc_self hx)).hasDerivAt hxI
  have hγ'x : ContinuousAt γ' x := (hc x (Ioo_subset_Icc_self hx)).continuousAt hxI
  rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)]
  have hslope : ∀ u ∈ Ioo x b, slope (fun t => (μH[1] (γ '' Icc a t)).toReal) x u =
      (μH[1] (γ '' Icc x u)).toReal / (u - x) := by
    intro u hu
    rw [slope_def_field, hausdorffMeasure_image_Icc_add hx.1.le hu.1.le hu.2.le hγc hinj,
      ENNReal.toReal_add (hfin a x le_rfl hx.1.le (hx.2.le)) (hfin x u hx.1.le hu.1.le hu.2.le)]
    ring_nf
  have hevIoo : ∀ᶠ u in 𝓝[>] x, u ∈ Ioo x b := Ioo_mem_nhdsGT hx.2
  have hlow : Tendsto (fun u => ‖slope γ x u‖) (𝓝[>] x) (𝓝 ‖γ' x‖) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).1 hγx.hasDerivWithinAt).norm
  have hle1 : ∀ᶠ u in 𝓝[>] x,
      ‖slope γ x u‖ ≤ slope (fun t => (μH[1] (γ '' Icc a t)).toReal) x u := by
    filter_upwards [hevIoo] with u hu
    have hpos : 0 < u - x := sub_pos.2 hu.1
    rw [hslope u hu, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hpos, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [← ENNReal.ofReal_le_iff_le_toReal (hfin x u hx.1.le hu.1.le hu.2.le)]
    exact ofReal_norm_sub_le_hausdorffMeasure_image hu.1.le
      (hγc.mono (Icc_subset_Icc hx.1.le hu.2.le))
  refine tendsto_order.2 ⟨fun c hc' => ?_, fun c hc' => ?_⟩
  · filter_upwards [(tendsto_order.1 hlow).1 c hc', hle1] with u h1 h2 using h1.trans_le h2
  · obtain ⟨c', hc'1, hc'2⟩ := exists_between hc'
    have hev : ∀ᶠ v in 𝓝 x, ‖γ' v‖ < c' := hγ'x.norm.eventually (gt_mem_nhds hc'1)
    obtain ⟨ε, hε, hεv⟩ := Metric.eventually_nhds_iff.1 hev
    have hevε : ∀ᶠ u in 𝓝[>] x, u ∈ Ioo x (x + ε) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hevIoo, hevε] with u hu hu'
    rw [hslope u hu]
    have hpos : 0 < u - x := sub_pos.2 hu.1
    have hsub : Icc x u ⊆ Icc a b := Icc_subset_Icc hx.1.le hu.2.le
    have hb' : ∀ v ∈ Icc x u, ‖γ' v‖ ≤ c' := fun v hv =>
      (hεv (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, hu'.2])).le
    have hc'0 : 0 ≤ c' := (norm_nonneg _).trans hc'1.le
    have h1 := hausdorffMeasure_image_Icc_le_of_norm_le hc'0
      (fun v hv => (hd v (hsub hv)).mono hsub) hb'
    have h2 : (μH[1] (γ '' Icc x u)).toReal ≤ c' * (u - x) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    calc (μH[1] (γ '' Icc x u)).toReal / (u - x) ≤ c' * (u - x) / (u - x) :=
          div_le_div_of_nonneg_right h2 hpos.le
      _ = c' := by field_simp
      _ < c := hc'2

/-- Main tool, with injectivity only on `[a, b)` (so closed curves are allowed). -/
theorem hausdorffMeasure_image_Icc_of_injOn_Ico {γ γ' : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hc : ContinuousOn γ' (Icc a b)) (hinj : InjOn γ (Ico a b)) :
    μH[1] (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have := Measure.nullSingletonClass_hausdorff F zero_lt_one
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM' : 0 ≤ max M 0 := le_max_right _ _
  have hpiece : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      μH[1] (γ '' Icc s t) ≤ ENNReal.ofReal (max M 0 * (t - s)) := by
    intro s t has hst htb
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    exact hausdorffMeasure_image_Icc_le_of_norm_le hM'
      (fun x hx => (hd x (hsub hx)).mono hsub)
      (fun x hx => (hM x (hsub hx)).trans (le_max_left _ _))
  have hfin : ∀ s t, a ≤ s → s ≤ t → t ≤ b → μH[1] (γ '' Icc s t) ≠ ⊤ :=
    fun s t h1 h2 h3 => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpiece s t h1 h2 h3)
  set g : ℝ → ℝ := fun t => (μH[1] (γ '' Icc a t)).toReal with hg
  have hgsub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g t = g s + (μH[1] (γ '' Icc s t)).toReal := by
    intro s t has hst htb
    simp only [hg]
    rw [hausdorffMeasure_image_Icc_add has hst htb hγc hinj,
      ENNReal.toReal_add (hfin a s le_rfl has (hst.trans htb)) (hfin s t has hst htb)]
  have hga : g a = 0 := by simp [hg]
  have hgL : LipschitzOnWith (max M 0).toNNReal g (Icc a b) := by
    refine LipschitzOnWith.of_le_add_mul _ fun x hx y hy => ?_
    rcases le_total x y with hxy | hxy
    · rw [hgsub x y hx.1 hxy hy.2]
      have : 0 ≤ (μH[1] (γ '' Icc x y)).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ ((max M 0).toNNReal : ℝ) * dist x y := by positivity
      linarith
    · rw [hgsub y x hy.1 hxy hx.2, Real.coe_toNNReal _ hM', Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 hxy)]
      have := ENNReal.toReal_le_of_le_ofReal (by nlinarith) (hpiece y x hy.1 hxy hx.2)
      linarith
  have hint : IntervalIntegrable (fun t => ‖γ' t‖) volume a b :=
    hc.norm.intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := g)
    (by rw [uIcc_of_le hab]; exact hgL.continuousOn)
    (fun x hx => by
      rw [min_eq_left hab, max_eq_right hab] at hx
      exact hasDerivWithinAt_hausdorffMeasure_image hd hc hinj hpiece hx) hint
  rw [hFTC, hga, sub_zero, hg]
  exact (ENNReal.ofReal_toReal (hfin a b le_rfl hab le_rfl)).symm

end W5helpers

theorem hausdorffMeasure_image_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {γ γ' : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t)
    (hc : ContinuousOn γ' (Set.Icc a b)) (hinj : Set.InjOn γ (Set.Icc a b)) :
    μH[1] (γ '' Set.Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
  hausdorffMeasure_image_Icc_of_injOn_Ico hab hd hc (hinj.mono Set.Ico_subset_Icc_self)

/-- The derivative of `p` is `2π`-periodic. -/
theorem deriv_add_two_pi_of_goodCircle (hp : GoodCircle p) (x : ℝ) :
    deriv p (x + 2 * π) = deriv p x := by
  have hfun : (fun y => p (y + 2 * π)) = p := funext hp.periodic
  rw [← deriv_comp_add_const, hfun]

/-- `deriv p` is `C¹` for a good circle. -/
theorem contDiff_deriv_of_goodCircle (hp : GoodCircle p) : ContDiff ℝ 1 (deriv p) :=
  (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) p from hp.smooth)).2.2

/-- Derivative of the boundary parametrization: `bdry' = (p + p'') i e^{iθ}`. -/
theorem hasDerivAt_bdry (hp : GoodCircle p) (θ : ℝ) :
    HasDerivAt (bdry p)
      (((p θ + deriv (deriv p) θ : ℝ) : ℂ) * Complex.I * Complex.exp (θ * Complex.I)) θ := by
  have hd1 : Differentiable ℝ p := hp.smooth.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv p) :=
    (contDiff_deriv_of_goodCircle hp).differentiable one_ne_zero
  have h1 := (hd1 θ).hasDerivAt.ofReal_comp
  have h2 := (hd2 θ).hasDerivAt.ofReal_comp
  have h3 : HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I))
      (Complex.exp (θ * Complex.I) * (1 * Complex.I)) θ :=
    ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  set e := Complex.exp (θ * Complex.I)
  set P : ℂ := ((p θ : ℝ) : ℂ)
  set P1 : ℂ := ((deriv p θ : ℝ) : ℂ)
  set P2 : ℂ := ((deriv (deriv p) θ : ℝ) : ℂ)
  have key : HasDerivAt (fun y : ℝ =>
      (((p y : ℝ) : ℂ) + ((deriv p y : ℝ) : ℂ) * Complex.I) * Complex.exp (y * Complex.I))
      ((P1 + P2 * Complex.I) * e + (P + P1 * Complex.I) * (e * (1 * Complex.I))) θ :=
    (h1.add (h2.mul_const Complex.I)).mul h3
  have heq : ((p θ + deriv (deriv p) θ : ℝ) : ℂ) * Complex.I * e =
      (P1 + P2 * Complex.I) * e + (P + P1 * Complex.I) * (e * (1 * Complex.I)) := by
    push_cast
    linear_combination (-P1 * e) * Complex.I_sq
  rw [heq]
  exact key

/-- Speed of the boundary parametrization: `‖bdry'‖ = p + p''`. -/
theorem norm_deriv_bdry (hp : GoodCircle p) (θ : ℝ) :
    ‖((p θ + deriv (deriv p) θ : ℝ) : ℂ) * Complex.I * Complex.exp (θ * Complex.I)‖ =
      p θ + deriv (deriv p) θ := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (hp.curv θ), mul_one, mul_one]

theorem hausdorffMeasure_frontier_LpC (hp : GoodCircle p) :
    μH[1] (frontier (LpC p)) = ENNReal.ofReal (∫ t in (0)..(2 * π), p t) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hc0 : Continuous p := hp.smooth.continuous
  have hc2 : Continuous (deriv (deriv p)) := (contDiff_deriv_of_goodCircle hp).continuous_deriv_one
  have hd2 : Differentiable ℝ (deriv p) :=
    (contDiff_deriv_of_goodCircle hp).differentiable one_ne_zero
  have hper' : deriv p (2 * π) = deriv p 0 := by
    simpa using deriv_add_two_pi_of_goodCircle hp 0
  have hb : bdry p (2 * π) = bdry p 0 := by
    have h1 : p (2 * π) = p 0 := by simpa using hp.periodic 0
    simp only [bdry, h1, hper']
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  have himg : bdry p '' Set.Ico 0 (2 * π) = bdry p '' Set.Icc 0 (2 * π) := by
    rw [← Set.Ico_insert_right h2π, Set.image_insert_eq, hb]
    have h0 : (0 : ℝ) ∈ Set.Ico 0 (2 * π) := ⟨le_rfl, by positivity⟩
    exact (Set.insert_eq_of_mem (Set.mem_image_of_mem _ h0)).symm
  have hcont : Continuous fun θ : ℝ =>
      ((p θ + deriv (deriv p) θ : ℝ) : ℂ) * Complex.I * Complex.exp (θ * Complex.I) := by
    fun_prop
  rw [frontier_LpC hp, himg, hausdorffMeasure_image_Icc_of_injOn_Ico h2π
    (fun t _ => (hasDerivAt_bdry hp t).hasDerivWithinAt) hcont.continuousOn (injOn_bdry hp)]
  congr 1
  simp only [norm_deriv_bdry hp]
  rw [intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd2 x) (hc2.intervalIntegrable _ _), hper',
    sub_self, add_zero]
-- W6
-- W6 helpers (local copies of the transfer lemmas, which are stated later in the file)
theorem W6_frame_facts {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ ⟪a, u⟫ = 0 ∧ ⟪b, u⟫ = 0 := by
  refine ⟨by simpa using hf.1 0, by simpa using hf.1 1, by simpa using hf.1 2,
    by simpa using hf.2 (show (0 : Fin 3) ≠ 1 by decide),
    by simpa using hf.2 (show (0 : Fin 3) ≠ 2 by decide),
    by simpa using hf.2 (show (1 : Fin 3) ≠ 2 by decide)⟩

theorem W6_orthonormal_ab {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    Orthonormal ℝ ![a, b] := by
  obtain ⟨ha, hb, -, hab, -, -⟩ := W6_frame_facts hf
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hab, real_inner_comm]

theorem W6_expand {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (x : E3) :
    ⟪x, a⟫ • a + ⟪x, b⟫ • b + ⟪x, u⟫ • u = x := by
  have hcard : Fintype.card (Fin 3) = finrank ℝ E3 := by simp
  let B := (basisOfOrthonormalOfCardEqFinrank hf hcard).toOrthonormalBasis
    (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hf)
  have hB : ∀ i, B i = ![a, b, u] i := by
    intro i; simp [B, coe_basisOfOrthonormalOfCardEqFinrank]
  have := B.sum_repr' x
  rw [Fin.sum_univ_three, hB, hB, hB] at this
  simpa [real_inner_comm] using this

/-- L15 -/
theorem W6_projPerp_eq {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (x : E3) :
    projPerp u x = planeEmb a b ⟨⟪x, a⟫, ⟪x, b⟫⟩ := by
  obtain ⟨-, -, hu, -, -, -⟩ := W6_frame_facts hf
  simp only [projPerp, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hu, planeEmb]
  rw [real_inner_comm x u]
  exact sub_eq_of_eq_add (W6_expand hf x).symm

theorem W6_orthonormal_rot {a b : E3} (hab : Orthonormal ℝ ![a, b]) (θ : ℝ) :
    Orthonormal ℝ ![cos θ • a + sin θ • b, (-sin θ) • a + cos θ • b] := by
  have ha : ‖a‖ = 1 := by simpa using hab.1 0
  have hb : ‖b‖ = 1 := by simpa using hab.1 1
  have h0 : ⟪a, b⟫ = 0 := by simpa using hab.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h0' : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact h0
  have ha' : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hb' : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hs := sin_sq_add_cos_sq θ
  have k1 : ⟪cos θ • a + sin θ • b, cos θ • a + sin θ • b⟫ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ha', hb', h0, h0']
    linear_combination hs
  have k2 : ⟪(-sin θ) • a + cos θ • b, (-sin θ) • a + cos θ • b⟫ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ha', hb', h0, h0']
    linear_combination hs
  have k3 : ⟪cos θ • a + sin θ • b, (-sin θ) • a + cos θ • b⟫ = 0 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ha', hb', h0, h0']
    ring
  have k4 : ⟪(-sin θ) • a + cos θ • b, cos θ • a + sin θ • b⟫ = 0 := by
    rw [real_inner_comm]; exact k3
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact k1
  · exact k3
  · exact k4
  · exact k2

theorem W6_gc_shift {a b : E3} (θ : ℝ) :
    gc h (cos θ • a + sin θ • b) ((-sin θ) • a + cos θ • b) = fun φ => gc h a b (φ + θ) := by
  funext φ
  simp only [gc]
  congr 1
  rw [cos_add, sin_add]
  module

theorem W6_bdry_eq {a b : E3} (hh : GoodSupport h) (hab : Orthonormal ℝ ![a, b]) (θ : ℝ) :
    bdry (gc h a b) θ = ⟨⟪supportPt h (cos θ • a + sin θ • b), a⟫,
      ⟪supportPt h (cos θ • a + sin θ • b), b⟫⟩ := by
  obtain ⟨e1, e2⟩ := inner_supportPt hh (W6_orthonormal_rot hab θ)
  rw [W6_gc_shift, deriv_comp_add_const, zero_add] at e2
  set s := supportPt h (cos θ • a + sin θ • b)
  have e1' : cos θ * ⟪s, a⟫ + sin θ * ⟪s, b⟫ = gc h a b θ := by
    rw [show gc h a b θ = h (cos θ • a + sin θ • b) from rfl, ← e1]
    simp only [inner_add_right, real_inner_smul_right]
  have e2' : -sin θ * ⟪s, a⟫ + cos θ * ⟪s, b⟫ = deriv (gc h a b) θ := by
    rw [← e2]; simp only [inner_add_right, real_inner_smul_right]
  have hs := sin_sq_add_cos_sq θ
  apply Complex.ext
  · simp only [bdry, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (-cos θ) * e1' + sin θ * e2' + ⟪s, a⟫ * hs
  · simp only [bdry, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (-sin θ) * e1' - cos θ * e2' + ⟪s, b⟫ * hs

theorem W6_planeEmb_isometry {a b : E3} (hab : Orthonormal ℝ ![a, b]) :
    Isometry (planeEmb a b) := by
  have ha : ‖a‖ = 1 := by simpa using hab.1 0
  have hb : ‖b‖ = 1 := by simpa using hab.1 1
  have h0 : ⟪a, b⟫ = 0 := by simpa using hab.2 (show (0 : Fin 2) ≠ 1 by decide)
  refine AddMonoidHomClass.isometry_of_norm (⟨⟨planeEmb a b, ?_⟩, ?_⟩ : ℂ →+ E3) ?_
  · simp [planeEmb]
  · intro z w; simp [planeEmb, add_smul]; abel
  · intro z
    show ‖z.re • a + z.im • b‖ = ‖z‖
    have : ‖z.re • a + z.im • b‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h0,
        ha, hb, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem W6_area_transfer {a b : E3} (hab : Orthonormal ℝ ![a, b]) (S : Set ℂ) :
    μHE[2] (planeEmb a b '' S) = volume S := by
  rw [(W6_planeEmb_isometry hab).euclideanHausdorffMeasure_image]
  have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
  rw [Complex.finrank_real_complex] at this
  rw [this]

theorem W6_perim_transfer {a b : E3} (hab : Orthonormal ℝ ![a, b]) (S : Set ℂ) :
    μH[1] (planeEmb a b '' S) = μH[1] S :=
  (W6_planeEmb_isometry hab).hausdorffMeasure_image (Or.inl zero_le_one) S

theorem W6_coord_mem {a b x : E3} (hx : x ∈ Kh h) (hab : Orthonormal ℝ ![a, b]) :
    (⟨⟪x, a⟫, ⟪x, b⟫⟩ : ℂ) ∈ LpC (gc h a b) := by
  intro θ
  have hw : ‖cos θ • a + sin θ • b‖ = 1 := by
    simpa using (W6_orthonormal_rot hab θ).1 0
  have := hx _ hw
  simp only [inner_add_right, real_inner_smul_right] at this
  show ⟪x, a⟫ * cos θ + ⟪x, b⟫ * sin θ ≤ h (cos θ • a + sin θ • b)
  linarith

theorem W6_coord_image {a b u : E3} (hh : GoodSupport h) (hf : Orthonormal ℝ ![a, b, u]) :
    (fun x : E3 => (⟨⟪x, a⟫, ⟪x, b⟫⟩ : ℂ)) '' Kh h = LpC (gc h a b) := by
  have hab := W6_orthonormal_ab hf
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact W6_coord_mem hx hab
  · intro z hz
    have h0 : (0 : E3) ∈ Kh h := interior_subset (zero_mem_interior_Kh hh)
    by_cases hz0 : z = 0
    · subst hz0
      exact ⟨0, h0, Complex.ext (by simp) (by simp)⟩
    · have hz' : z ∈ LpC (gc h a b) \ {0} := ⟨hz, hz0⟩
      rw [(LpC_param (hh.circle a b hab)).1] at hz'
      obtain ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩ := hz'
      have hw : ‖cos θ • a + sin θ • b‖ = 1 := by
        simpa using (W6_orthonormal_rot hab θ).1 0
      refine ⟨r • supportPt h (cos θ • a + sin θ • b),
        (convex_Kh (h := h)).smul_mem_of_zero_mem h0 (supportPt_mem hh hw) ⟨hr.1.le, hr.2⟩, ?_⟩
      simp only
      rw [W6_bdry_eq hh hab θ]
      apply Complex.ext <;> simp [real_inner_smul_left]

theorem W6_shadow_eq_image {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (K : Set E3) :
    shadow K u = planeEmb a b '' ((fun x : E3 => (⟨⟪x, a⟫, ⟪x, b⟫⟩ : ℂ)) '' K) := by
  rw [Set.image_image]
  exact Set.image_congr (fun x _ => W6_projPerp_eq hf x)

theorem shadow_Kh (hh : GoodSupport h) {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    shadow (Kh h) u = planeEmb a b '' LpC (gc h a b) := by
  rw [W6_shadow_eq_image hf, W6_coord_image hh hf]

theorem W6_planeEmb_mem {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (z : ℂ) :
    planeEmb a b z ∈ (ℝ ∙ u)ᗮ := by
  obtain ⟨-, -, -, -, hau, hbu⟩ := W6_frame_facts hf
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [planeEmb, inner_add_right, real_inner_smul_right, real_inner_comm a u,
    real_inner_comm b u, hau, hbu, mul_zero, add_zero]

theorem W6_coord_planeEmb {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (z : ℂ) :
    (⟨⟪planeEmb a b z, a⟫, ⟪planeEmb a b z, b⟫⟩ : ℂ) = z := by
  obtain ⟨ha, hb, -, hab, -, -⟩ := W6_frame_facts hf
  have ha' : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hb' : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  apply Complex.ext <;>
    simp only [planeEmb, inner_add_left, real_inner_smul_left, ha', hb', hab, hba] <;> ring

theorem W6_continuous_coord (a b : E3) :
    Continuous (fun x : E3 => (⟨⟪x, a⟫, ⟪x, b⟫⟩ : ℂ)) := by
  have : (fun x : E3 => (⟨⟪x, a⟫, ⟪x, b⟫⟩ : ℂ)) =
      fun x => Complex.equivRealProdCLM.symm (⟪x, a⟫, ⟪x, b⟫) := by
    funext x; rfl
  rw [this]
  fun_prop

/-- `planeEmb a b` is a homeomorphism from `ℂ` onto `u⊥`. -/
theorem W6_exists_planeHomeo {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    ∃ φ : ℂ ≃ₜ (ℝ ∙ u)ᗮ, ∀ z, (φ z : E3) = planeEmb a b z :=
  ⟨{ toFun := fun z => ⟨planeEmb a b z, W6_planeEmb_mem hf z⟩
     invFun := fun y => ⟨⟪(y : E3), a⟫, ⟪(y : E3), b⟫⟩
     left_inv := fun z => W6_coord_planeEmb hf z
     right_inv := fun y => by
       apply Subtype.ext
       simp only
       rw [← W6_projPerp_eq hf, projPerp, Submodule.starProjection_eq_self_iff.2 y.2]
     continuous_toFun :=
       (W6_planeEmb_isometry (W6_orthonormal_ab hf)).continuous.subtype_mk _
     continuous_invFun := (W6_continuous_coord a b).comp continuous_subtype_val },
   fun _ => rfl⟩

theorem W6_boundary_image {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (S : Set ℂ) :
    ((↑) : (ℝ ∙ u)ᗮ → E3) '' frontier (((↑) : (ℝ ∙ u)ᗮ → E3) ⁻¹' (planeEmb a b '' S)) =
      planeEmb a b '' frontier S := by
  obtain ⟨φ, hφ⟩ := W6_exists_planeHomeo hf
  have hpre : ((↑) : (ℝ ∙ u)ᗮ → E3) ⁻¹' (planeEmb a b '' S) = φ '' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, Subtype.ext ((hφ z).trans hzy)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hφ z).symm⟩
  rw [hpre, ← Homeomorph.image_frontier, Set.image_image]
  exact Set.image_congr (fun z _ => hφ z)

theorem shadowBoundary_Kh (hh : GoodSupport h) {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    shadowBoundary (Kh h) u = planeEmb a b '' frontier (LpC (gc h a b)) := by
  rw [shadowBoundary, shadow_Kh hh hf, W6_boundary_image hf]

theorem shadowArea_Kh (hh : GoodSupport h) {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    shadowArea (Kh h) u = ENNReal.ofReal
      (1 / 2 * ∫ t in (0)..(2 * π), (gc h a b t ^ 2 - deriv (gc h a b) t ^ 2)) := by
  rw [shadowArea, shadow_Kh hh hf, W6_area_transfer (W6_orthonormal_ab hf),
    volume_LpC (hh.circle a b (W6_orthonormal_ab hf))]

theorem shadowPerimeter_Kh (hh : GoodSupport h) {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    shadowPerimeter (Kh h) u = ENNReal.ofReal (∫ t in (0)..(2 * π), gc h a b t) := by
  rw [shadowPerimeter, shadowBoundary_Kh hh hf, W6_perim_transfer (W6_orthonormal_ab hf),
    hausdorffMeasure_frontier_LpC (hh.circle a b (W6_orthonormal_ab hf))]

-- W8 glue
theorem IsUniqueMaxUpToSign.ofReal {F : E3 → ℝ} {G : E3 → ℝ≥0∞} {u₀ : E3}
    (hF : IsUniqueMaxUpToSign F u₀) (hnn : ∀ u : E3, ‖u‖ = 1 → 0 ≤ F u)
    (hG : ∀ u : E3, ‖u‖ = 1 → G u = ENNReal.ofReal (F u)) : IsUniqueMaxUpToSign G u₀ := by
  obtain ⟨hu₀, hmax⟩ := hF
  refine ⟨hu₀, fun u hu => ⟨?_, fun hle => ?_⟩⟩
  · rw [hG u hu, hG u₀ hu₀]
    exact ENNReal.ofReal_le_ofReal (hmax u hu).1
  · rw [hG u hu, hG u₀ hu₀, ENNReal.ofReal_le_ofReal_iff (hnn u hu)] at hle
    exact (hmax u hu).2 hle

-- PROVEN transfer lemmas (no sorry)
theorem planeEmb_isometry {a b : E3} (hab : Orthonormal ℝ ![a, b]) :
    Isometry (planeEmb a b) := by
  have ha : ‖a‖ = 1 := by simpa using hab.1 0
  have hb : ‖b‖ = 1 := by simpa using hab.1 1
  have h0 : ⟪a, b⟫ = 0 := by simpa using hab.2 (show (0 : Fin 2) ≠ 1 by decide)
  refine AddMonoidHomClass.isometry_of_norm (⟨⟨planeEmb a b, ?_⟩, ?_⟩ : ℂ →+ E3) ?_
  · simp [planeEmb]
  · intro z w; simp [planeEmb, add_smul]; abel
  · intro z
    show ‖z.re • a + z.im • b‖ = ‖z‖
    have : ‖z.re • a + z.im • b‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h0,
        ha, hb, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem area_transfer {a b : E3} (hab : Orthonormal ℝ ![a, b]) (S : Set ℂ) :
    μHE[2] (planeEmb a b '' S) = volume S := by
  rw [(planeEmb_isometry hab).euclideanHausdorffMeasure_image]
  have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
  rw [Complex.finrank_real_complex] at this
  rw [this]

theorem perim_transfer {a b : E3} (hab : Orthonormal ℝ ![a, b]) (S : Set ℂ) :
    μH[1] (planeEmb a b '' S) = μH[1] S :=
  (planeEmb_isometry hab).hausdorffMeasure_image (Or.inl zero_le_one) S

/-! ## The construction: a cubic support function (audited family) -/

noncomputable def Rc : ℝ := 10
noncomputable def δc : ℝ := 1 / 10000
noncomputable def Λc (θ : ℝ) : ℝ := Rc * δc + δc ^ 2 * (4 - cos θ ^ 2 / 4)
noncomputable def ηc (θ : ℝ) : ℝ := -2 * Λc θ * sin (2 * θ)
/-- `h_θ(v) = R + δ (3 Y² − (σ X + γ Z)²) + Y² (Z + η X)`. -/
noncomputable def hc (θ : ℝ) (v : E3) : ℝ :=
  Rc + δc * (3 * v 1 ^ 2 - (sin θ * v 0 + cos θ * v 2) ^ 2) + v 1 ^ 2 * (v 2 + ηc θ * v 0)
noncomputable def bc (θ : ℝ) : E3 := WithLp.toLp 2 ![sin θ, 0, cos θ]
noncomputable def bc' (θ : ℝ) : E3 := WithLp.toLp 2 ![cos θ, 0, -sin θ]
noncomputable def e3 : E3 := WithLp.toLp 2 ![0, 0, 1]
noncomputable def tc (θ : ℝ) (u : E3) : ℝ := δc * (2 + ⟪bc θ, u⟫ ^ 2 - 3 * u 1 ^ 2)
/-- Closed form of the shadow perimeter. -/
noncomputable def Pc (θ : ℝ) (u : E3) : ℝ := π * (2 * Rc + tc θ u)
/-- Closed form of the shadow area. -/
noncomputable def Ac (θ : ℝ) (u : E3) : ℝ :=
  π * (Rc ^ 2 + Rc * tc θ u - tc θ u ^ 2 / 8 - 9 / 2 * δc ^ 2 * ⟪bc' θ, u⟫ ^ 2
    - 1 / 4 * (1 - u 1 ^ 2) ^ 2 * (1 + ηc θ ^ 2 - (u 2 + ηc θ * u 0) ^ 2))

/-! ### Helpers for `good_hc` -/

/-- The polynomial behind `hc`, in plain real coordinates. -/
noncomputable def cubF (s c η x y z : ℝ) : ℝ :=
  Rc + δc * (3 * y ^ 2 - (s * x + c * z) ^ 2) + y ^ 2 * (z + η * x)

/-- Its derivative along a curve with velocity `(x', y', z')`. -/
noncomputable def cubD (s c η x y z x' y' z' : ℝ) : ℝ :=
  δc * (6 * y * y' - 2 * (s * x + c * z) * (s * x' + c * z')) +
    2 * y * y' * (z + η * x) + y ^ 2 * (z' + η * x')

lemma hasDerivAt_cubF (s c η : ℝ) {X Y Z : ℝ → ℝ} {X' Y' Z' t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun u => cubF s c η (X u) (Y u) (Z u))
      (cubD s c η (X t) (Y t) (Z t) X' Y' Z') t := by
  have h := (((((hY.fun_pow 2).const_mul 3).sub
    (((hX.const_mul s).add (hZ.const_mul c)).fun_pow 2)).const_mul δc).const_add Rc).add
    ((hY.fun_pow 2).mul (hZ.add (hX.const_mul η)))
  refine h.congr_deriv ?_
  simp only [cubD, Nat.cast_ofNat]
  norm_num
  ring

lemma hasDerivAt_cubD (s c η : ℝ) {X Y Z X' Y' Z' : ℝ → ℝ} {t : ℝ}
    (hX : HasDerivAt X (X' t) t) (hY : HasDerivAt Y (Y' t) t) (hZ : HasDerivAt Z (Z' t) t)
    (hX' : HasDerivAt X' (-X t) t) (hY' : HasDerivAt Y' (-Y t) t)
    (hZ' : HasDerivAt Z' (-Z t) t) :
    HasDerivAt (fun u => cubD s c η (X u) (Y u) (Z u) (X' u) (Y' u) (Z' u))
      (δc * (6 * Y' t ^ 2 - 6 * Y t ^ 2 - 2 * (s * X' t + c * Z' t) ^ 2
          + 2 * (s * X t + c * Z t) ^ 2) +
        2 * Y' t ^ 2 * (Z t + η * X t) - 2 * Y t ^ 2 * (Z t + η * X t) +
        4 * Y t * Y' t * (Z' t + η * X' t) - Y t ^ 2 * (Z t + η * X t)) t := by
  have hA := (((hY.const_mul 6).mul hY').sub
    ((((hX.const_mul s).add (hZ.const_mul c)).const_mul 2).mul
      ((hX'.const_mul s).add (hZ'.const_mul c)))).const_mul δc
  have hB := ((hY.const_mul 2).mul hY').mul (hZ.add (hX.const_mul η))
  have hC := (hY.fun_pow 2).mul (hZ'.add (hX'.const_mul η))
  have h := (hA.add hB).add hC
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  norm_num
  ring

lemma hasDerivAt_trig (A B t : ℝ) :
    HasDerivAt (fun u => cos u * A + sin u * B) (-sin t * A + cos t * B) t :=
  ((hasDerivAt_cos t).mul_const A).add ((hasDerivAt_sin t).mul_const B)

lemma hasDerivAt_trig' (A B t : ℝ) :
    HasDerivAt (fun u => -sin u * A + cos u * B) (-(cos t * A + sin t * B)) t :=
  (((hasDerivAt_sin t).neg.mul_const A).add ((hasDerivAt_cos t).mul_const B)).congr_deriv
    (by ring)

lemma gc_hc_eq (θ : ℝ) (a b : E3) :
    gc (hc θ) a b = fun u => cubF (sin θ) (cos θ) (ηc θ) (cos u * a 0 + sin u * b 0)
      (cos u * a 1 + sin u * b 1) (cos u * a 2 + sin u * b 2) := by
  funext u
  simp [gc, hc, cubF]

lemma deriv_gc_hc (θ : ℝ) (a b : E3) :
    deriv (gc (hc θ) a b) = fun u => cubD (sin θ) (cos θ) (ηc θ) (cos u * a 0 + sin u * b 0)
      (cos u * a 1 + sin u * b 1) (cos u * a 2 + sin u * b 2)
      (-sin u * a 0 + cos u * b 0) (-sin u * a 1 + cos u * b 1) (-sin u * a 2 + cos u * b 2) := by
  funext t
  rw [gc_hc_eq]
  exact (hasDerivAt_cubF _ _ _ (hasDerivAt_trig _ _ t) (hasDerivAt_trig _ _ t)
    (hasDerivAt_trig _ _ t)).deriv

lemma coords_of_orthonormal {a b : E3} (hab : Orthonormal ℝ ![a, b]) :
    a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 ∧ b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 ∧
      a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
  obtain ⟨ha, hb, h0⟩ := orthonormal_two_iff.1 hab
  have ha2 : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hb2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at ha2 hb2 h0
  refine ⟨by linear_combination ha2, by linear_combination hb2, by linear_combination h0⟩

lemma abs_ηc_le (θ : ℝ) : |ηc θ| ≤ 1 / 100 := by
  have hs := abs_sin_le_one (2 * θ)
  have hc0 := sq_nonneg (cos θ)
  have hc1 := cos_sq_le_one θ
  have hΛ0 : 0 ≤ Λc θ := by unfold Λc Rc δc; nlinarith
  have hΛ1 : Λc θ ≤ 1 / 200 := by unfold Λc Rc δc; nlinarith
  rw [ηc, abs_mul, abs_mul, abs_of_nonneg hΛ0]
  norm_num
  nlinarith [abs_nonneg (sin (2 * θ))]

lemma contDiff_hc (θ : ℝ) : ContDiff ℝ 2 (hc θ) := by
  unfold hc
  fun_prop

lemma sq_le_one_of_sum {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : |x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y, sq_nonneg z]

lemma abs_lin_le {s c x z : ℝ} (hs : s ^ 2 + c ^ 2 = 1) (h : x ^ 2 + z ^ 2 ≤ 1) :
    (s * x + c * z) ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (s * z - c * x)]

lemma abs_tilt_le {η x z : ℝ} (hη : |η| ≤ 1 / 100) (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |z + η * x| ≤ 101 / 100 := by
  calc |z + η * x| ≤ |z| + |η| * |x| := (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ 1 + 1 / 100 * 1 := by gcongr
    _ = 101 / 100 := by norm_num

lemma cubF_pos {s c η x y z : ℝ} (hs : s ^ 2 + c ^ 2 = 1) (hη : |η| ≤ 1 / 100)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : 0 < cubF s c η x y z := by
  have hx : |x| ≤ 1 := sq_le_one_of_sum h
  have hz : |z| ≤ 1 := sq_le_one_of_sum (x := z) (y := x) (z := y) (by linarith)
  have hW := abs_lin_le (x := x) (z := z) hs (by nlinarith [sq_nonneg y])
  have hT := abs_tilt_le hη hx hz
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
  have hk : |y ^ 2 * (z + η * x)| ≤ 101 / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    calc y ^ 2 * |z + η * x| ≤ 1 * (101 / 100) := by gcongr
      _ = 101 / 100 := by norm_num
  have hk' := (abs_le.1 hk).1
  unfold cubF Rc δc
  nlinarith [sq_nonneg y]

lemma curv_pos {s c η X Y Z U V W : ℝ} (hs : s ^ 2 + c ^ 2 = 1) (hη : |η| ≤ 1 / 100)
    (h1 : X ^ 2 + Y ^ 2 + Z ^ 2 = 1) (h2 : U ^ 2 + V ^ 2 + W ^ 2 = 1) :
    0 < Rc + δc * (-3 * Y ^ 2 + 6 * V ^ 2 + (s * X + c * Z) ^ 2 - 2 * (s * U + c * W) ^ 2) +
      2 * V ^ 2 * (Z + η * X) + 4 * Y * V * (W + η * U) - 2 * Y ^ 2 * (Z + η * X) := by
  have hX : |X| ≤ 1 := sq_le_one_of_sum h1
  have hZ : |Z| ≤ 1 := sq_le_one_of_sum (x := Z) (y := X) (z := Y) (by linarith)
  have hY : |Y| ≤ 1 := sq_le_one_of_sum (x := Y) (y := X) (z := Z) (by linarith)
  have hU : |U| ≤ 1 := sq_le_one_of_sum h2
  have hW : |W| ≤ 1 := sq_le_one_of_sum (x := W) (y := U) (z := V) (by linarith)
  have hV : |V| ≤ 1 := sq_le_one_of_sum (x := V) (y := U) (z := W) (by linarith)
  have hL := abs_lin_le (x := U) (z := W) hs (by nlinarith [sq_nonneg V])
  have hT1 := abs_tilt_le hη hX hZ
  have hT2 := abs_tilt_le hη hU hW
  have hy2 : Y ^ 2 ≤ 1 := by nlinarith [sq_nonneg X, sq_nonneg Z]
  have hv2 : V ^ 2 ≤ 1 := by nlinarith [sq_nonneg U, sq_nonneg W]
  have k1 : |V ^ 2 * (Z + η * X)| ≤ 101 / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg V)]
    calc V ^ 2 * |Z + η * X| ≤ 1 * (101 / 100) := by gcongr
      _ = 101 / 100 := by norm_num
  have k2 : |Y ^ 2 * (Z + η * X)| ≤ 101 / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg Y)]
    calc Y ^ 2 * |Z + η * X| ≤ 1 * (101 / 100) := by gcongr
      _ = 101 / 100 := by norm_num
  have k3 : |Y * V * (W + η * U)| ≤ 101 / 100 := by
    rw [abs_mul, abs_mul]
    calc |Y| * |V| * |W + η * U| ≤ 1 * 1 * (101 / 100) := by gcongr
      _ = 101 / 100 := by norm_num
  have k1' := (abs_le.1 k1).1
  have k2' := (abs_le.1 k2).2
  have k3' := (abs_le.1 k3).1
  unfold Rc δc
  nlinarith [sq_nonneg Y, sq_nonneg V, sq_nonneg (s * X + c * Z)]

lemma add_deriv_deriv_gc_hc (θ : ℝ) (a b : E3) (t : ℝ) :
    gc (hc θ) a b t + deriv (deriv (gc (hc θ) a b)) t =
      Rc + δc * (-3 * (cos t * a 1 + sin t * b 1) ^ 2 + 6 * (-sin t * a 1 + cos t * b 1) ^ 2 +
        (sin θ * (cos t * a 0 + sin t * b 0) + cos θ * (cos t * a 2 + sin t * b 2)) ^ 2 -
        2 * (sin θ * (-sin t * a 0 + cos t * b 0) + cos θ * (-sin t * a 2 + cos t * b 2)) ^ 2) +
      2 * (-sin t * a 1 + cos t * b 1) ^ 2 *
        ((cos t * a 2 + sin t * b 2) + ηc θ * (cos t * a 0 + sin t * b 0)) +
      4 * (cos t * a 1 + sin t * b 1) * (-sin t * a 1 + cos t * b 1) *
        ((-sin t * a 2 + cos t * b 2) + ηc θ * (-sin t * a 0 + cos t * b 0)) -
      2 * (cos t * a 1 + sin t * b 1) ^ 2 *
        ((cos t * a 2 + sin t * b 2) + ηc θ * (cos t * a 0 + sin t * b 0)) := by
  rw [deriv_gc_hc]
  have h := hasDerivAt_cubD (sin θ) (cos θ) (ηc θ)
    (X := fun u => cos u * a 0 + sin u * b 0) (Y := fun u => cos u * a 1 + sin u * b 1)
    (Z := fun u => cos u * a 2 + sin u * b 2)
    (X' := fun u => -sin u * a 0 + cos u * b 0) (Y' := fun u => -sin u * a 1 + cos u * b 1)
    (Z' := fun u => -sin u * a 2 + cos u * b 2) (t := t)
    (hasDerivAt_trig _ _ t) (hasDerivAt_trig _ _ t) (hasDerivAt_trig _ _ t)
    (hasDerivAt_trig' _ _ t) (hasDerivAt_trig' _ _ t) (hasDerivAt_trig' _ _ t)
  rw [h.deriv, gc_hc_eq]
  simp only [cubF]
  ring

/-- (P1) `h_θ` is a good support function. -/
theorem good_hc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) : GoodSupport (hc θ) := by
  obtain ⟨-, -⟩ := hθ
  refine ⟨contDiff_hc θ, fun a b hab => ?_⟩
  obtain ⟨ha, hb, hab0⟩ := coords_of_orthonormal hab
  have hs : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hη := abs_ηc_le θ
  have hw : ∀ t, (cos t * a 0 + sin t * b 0) ^ 2 + (cos t * a 1 + sin t * b 1) ^ 2 +
      (cos t * a 2 + sin t * b 2) ^ 2 = 1 := fun t => by
    linear_combination cos t ^ 2 * ha + sin t ^ 2 * hb + 2 * cos t * sin t * hab0 +
      sin_sq_add_cos_sq t
  have hw' : ∀ t, (-sin t * a 0 + cos t * b 0) ^ 2 + (-sin t * a 1 + cos t * b 1) ^ 2 +
      (-sin t * a 2 + cos t * b 2) ^ 2 = 1 := fun t => by
    linear_combination sin t ^ 2 * ha + cos t ^ 2 * hb - 2 * cos t * sin t * hab0 +
      sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcurve : ContDiff ℝ 2 (fun t : ℝ => cos t • a + sin t • b) := by fun_prop
    exact (contDiff_hc θ).comp hcurve
  · intro t
    simp [gc, cos_add_two_pi, sin_add_two_pi]
  · intro t
    rw [gc_hc_eq]
    exact cubF_pos hs hη (hw t)
  · intro t
    rw [add_deriv_deriv_gc_hc]
    exact curv_pos hs hη (hw t) (hw' t)

-- P2 helpers: trigonometric integrals and the frame identity

/-- Integral over a full period of a trigonometric polynomial of degree at most three:
only the constant term and the `cos²`, `sin²` terms survive. -/
theorem integral_trig_cubic (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : ℝ) :
    ∫ t in (0)..(2 * π), (A₀ + A₁ * cos t ^ 2 + A₂ * (cos t * sin t) + A₃ * sin t ^ 2
      + B₀ * cos t ^ 3 + B₁ * (cos t ^ 2 * sin t) + B₂ * (cos t * sin t ^ 2)
      + B₃ * sin t ^ 3) = 2 * π * A₀ + π * (A₁ + A₃) := by
  have hF : ∀ t, HasDerivAt (fun t => A₀ * t + A₁ * ((t + sin t * cos t) / 2)
      + A₂ * (sin t ^ 2 / 2) + A₃ * ((t - sin t * cos t) / 2) + B₀ * (sin t - sin t ^ 3 / 3)
      + B₁ * (-(cos t ^ 3) / 3) + B₂ * (sin t ^ 3 / 3) + B₃ * (cos t ^ 3 / 3 - cos t))
      (A₀ + A₁ * cos t ^ 2 + A₂ * (cos t * sin t) + A₃ * sin t ^ 2
        + B₀ * cos t ^ 3 + B₁ * (cos t ^ 2 * sin t) + B₂ * (cos t * sin t ^ 2)
        + B₃ * sin t ^ 3) t := by
    intro t
    have hs := hasDerivAt_sin t
    have hc := hasDerivAt_cos t
    have hx := hasDerivAt_id' t
    have hsc := hs.mul hc
    have hs2 := hs.pow 2
    have hs3 := hs.pow 3
    have hc3 := hc.pow 3
    have := (((((((hx.const_mul A₀).add (((hx.add hsc).div_const 2).const_mul A₁)).add
      ((hs2.div_const 2).const_mul A₂)).add (((hx.sub hsc).div_const 2).const_mul A₃)).add
      ((hs.sub (hs3.div_const 3)).const_mul B₀)).add ((hc3.neg.div_const 3).const_mul B₁)).add
      ((hs3.div_const 3).const_mul B₂)).add (((hc3.div_const 3).sub hc).const_mul B₃)
    refine this.congr_deriv ?_
    have h1 := sin_sq_add_cos_sq t
    norm_num
    linear_combination (-(A₁ / 2 + A₃ / 2 + B₀ * cos t + B₃ * sin t)) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  ring

/-- Integral over a full period of `R + δ (3 Y² - M²) + Y² W` with `Y`, `M`, `W` linear in
`(cos t, sin t)`. -/
theorem integral_quad_cubic (R δ p q r w x y : ℝ) :
    ∫ t in (0)..(2 * π), (R + δ * (3 * (cos t * p + sin t * q) ^ 2
      - (cos t * r + sin t * w) ^ 2) + (cos t * p + sin t * q) ^ 2 * (cos t * x + sin t * y))
      = 2 * π * R + π * (δ * (3 * (p ^ 2 + q ^ 2) - (r ^ 2 + w ^ 2))) := by
  have e : (fun t => R + δ * (3 * (cos t * p + sin t * q) ^ 2
      - (cos t * r + sin t * w) ^ 2) + (cos t * p + sin t * q) ^ 2 * (cos t * x + sin t * y))
      = fun t => R + δ * (3 * p ^ 2 - r ^ 2) * cos t ^ 2
        + 2 * δ * (3 * p * q - r * w) * (cos t * sin t) + δ * (3 * q ^ 2 - w ^ 2) * sin t ^ 2
        + p ^ 2 * x * cos t ^ 3 + (p ^ 2 * y + 2 * p * q * x) * (cos t ^ 2 * sin t)
        + (2 * p * q * y + q ^ 2 * x) * (cos t * sin t ^ 2) + q ^ 2 * y * sin t ^ 3 := by
    funext t; ring
  rw [e, integral_trig_cubic]
  ring

/-- Parseval for an orthonormal frame of `ℝ³`. -/
theorem frame_parseval {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (x : E3) :
    ⟪x, a⟫ ^ 2 + ⟪x, b⟫ ^ 2 + ⟪x, u⟫ ^ 2 = ⟪x, x⟫ := by
  have h := congrArg (fun y => ⟪y, x⟫) (W6_expand hf x)
  simp only [inner_add_left, real_inner_smul_left] at h
  rw [real_inner_comm x a, real_inner_comm x b, real_inner_comm x u] at h
  linear_combination h

theorem frame_coord_one {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    a 1 ^ 2 + b 1 ^ 2 + u 1 ^ 2 = 1 := by
  have h := frame_parseval hf (EuclideanSpace.single 1 1)
  simpa [EuclideanSpace.inner_single_left] using h

theorem inner_bc_eq (θ : ℝ) (v : E3) : sin θ * v 0 + cos θ * v 2 = ⟪bc θ, v⟫ := by
  simp [bc, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem frame_bc {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (θ : ℝ) :
    ⟪bc θ, a⟫ ^ 2 + ⟪bc θ, b⟫ ^ 2 + ⟪bc θ, u⟫ ^ 2 = 1 := by
  rw [frame_parseval hf, ← inner_bc_eq]
  simp only [bc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  nlinarith [sin_sq_add_cos_sq θ]

theorem gc_hc_eq_P2 (θ : ℝ) (a b : E3) (t : ℝ) :
    gc (hc θ) a b t = Rc + δc * (3 * (cos t * a 1 + sin t * b 1) ^ 2
      - (cos t * ⟪bc θ, a⟫ + sin t * ⟪bc θ, b⟫) ^ 2)
      + (cos t * a 1 + sin t * b 1) ^ 2
        * (cos t * (a 2 + ηc θ * a 0) + sin t * (b 2 + ηc θ * b 0)) := by
  have hm : sin θ * (cos t • a + sin t • b) 0 + cos θ * (cos t • a + sin t • b) 2
      = cos t * ⟪bc θ, a⟫ + sin t * ⟪bc θ, b⟫ := by
    rw [inner_bc_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [gc, hc]
  rw [hm]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- (P2) Perimeter closed form. -/
theorem perim_closed (θ : ℝ) {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    ∫ t in (0)..(2 * π), gc (hc θ) a b t = Pc θ u := by
  simp_rw [gc_hc_eq_P2]
  rw [integral_quad_cubic]
  have h1 := frame_coord_one hf
  have h2 := frame_bc hf θ
  simp only [Pc, tc]
  linear_combination (3 * π * δc) * h1 - (π * δc) * h2

/-! ## Area closed form: trigonometric integrals and frame algebra -/


/-- `∫₀^{2π} cos^i sin^(2m+1) = 0`. -/
theorem P3_int_sin_odd (i m : ℕ) :
    ∫ t in (0)..(2 * π), cos t ^ i * sin t ^ (2 * m + 1) = 0 := by
  have := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := 2 * π) m i
  rw [cos_zero, cos_two_pi, intervalIntegral.integral_same] at this
  rw [← this]
  congr 1; funext t; ring

/-- `∫₀^{2π} cos^(2n+1) sin^j = 0`. -/
theorem P3_int_cos_odd (n j : ℕ) :
    ∫ t in (0)..(2 * π), cos t ^ (2 * n + 1) * sin t ^ j = 0 := by
  have := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * π) j n
  rw [sin_zero, sin_two_pi, intervalIntegral.integral_same] at this
  rw [← this]
  congr 1; funext t; ring

theorem P3_int_sin_step (n m : ℕ) (hm : m = n + 2) :
    ∫ t in (0)..(2 * π), cos t ^ 0 * sin t ^ m =
      (n + 1) / (n + 2) * ∫ t in (0)..(2 * π), cos t ^ 0 * sin t ^ n := by
  subst hm
  simp only [pow_zero, one_mul]
  rw [integral_sin_pow]
  simp [sin_zero, sin_two_pi]

theorem P3_int_odd (i j : ℕ) (h : Odd i ∨ Odd j) :
    ∫ t in (0)..(2 * π), cos t ^ i * sin t ^ j = 0 := by
  rcases h with ⟨n, rfl⟩ | ⟨m, rfl⟩
  · exact P3_int_cos_odd n j
  · exact P3_int_sin_odd i m

theorem P3_int_cos_step (i j k l : ℕ) (hk : k = i + 2) (hl : l = j + 2) :
    ∫ t in (0)..(2 * π), cos t ^ k * sin t ^ j =
      (∫ t in (0)..(2 * π), cos t ^ i * sin t ^ j) - ∫ t in (0)..(2 * π), cos t ^ i * sin t ^ l := by
  subst hk hl
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; funext t
  have := cos_sq' t
  rw [pow_add, this]; ring

/-- Values `π⁻¹ ∫₀^{2π} cos^i sin^j` for `i + j ≤ 6`. -/
noncomputable def P3_Jv : ℕ → ℕ → ℝ
  | 0, 0 => 2
  | 2, 0 => 1
  | 0, 2 => 1
  | 4, 0 => 3 / 4
  | 2, 2 => 1 / 4
  | 0, 4 => 3 / 4
  | 6, 0 => 5 / 8
  | 4, 2 => 1 / 8
  | 2, 4 => 1 / 8
  | 0, 6 => 5 / 8
  | _, _ => 0

theorem P3_int_mono (i j : ℕ) (h : i + j ≤ 6) :
    ∫ t in (0)..(2 * π), cos t ^ i * sin t ^ j = π * P3_Jv i j := by
  have s0 : ∫ t in (0)..(2 * π), cos t ^ 0 * sin t ^ 0 = 2 * π := by simp
  have s2 : ∫ t in (0)..(2 * π), cos t ^ 0 * sin t ^ 2 = π := by
    rw [P3_int_sin_step 0 2 rfl, s0]; push_cast; ring
  have s4 : ∫ t in (0)..(2 * π), cos t ^ 0 * sin t ^ 4 = 3 / 4 * π := by
    rw [P3_int_sin_step 2 4 rfl, s2]; push_cast; ring
  have s6 : ∫ t in (0)..(2 * π), cos t ^ 0 * sin t ^ 6 = 5 / 8 * π := by
    rw [P3_int_sin_step 4 6 rfl, s4]; push_cast; ring
  have c20 := P3_int_cos_step 0 0 2 2 rfl rfl
  have c22 := P3_int_cos_step 0 2 2 4 rfl rfl
  have c24 := P3_int_cos_step 0 4 2 6 rfl rfl
  have c40 := P3_int_cos_step 2 0 4 2 rfl rfl
  have c42 := P3_int_cos_step 2 2 4 4 rfl rfl
  have c60 := P3_int_cos_step 4 0 6 2 rfl rfl
  have hi : i ≤ 6 := by omega
  have hj : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> simp only [P3_Jv] <;>
    first
    | omega
    | (rw [mul_zero]; exact P3_int_odd _ _ (by decide))
    | linarith

theorem P3_int_sum {n : ℕ} (c : Fin n → ℝ) (ei ej : Fin n → ℕ) (h : ∀ k, ei k + ej k ≤ 6) :
    ∫ t in (0)..(2 * π), ∑ k, c k * (cos t ^ ei k * sin t ^ ej k) =
      π * ∑ k, c k * P3_Jv (ei k) (ej k) := by
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => by apply Continuous.intervalIntegrable; fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul, P3_int_mono _ _ (h k)]; ring

/-- Energy of a trigonometric polynomial with modes `0, 1, 2, 3`. -/
theorem P3_energy (A0 A1 B1 A2 B2 A3 B3 : ℝ) :
    ∫ t in (0)..(2 * π),
      ((A0 + A1 * cos t + B1 * sin t + A2 * (cos t ^ 2 - sin t ^ 2) + 2 * B2 * cos t * sin t
          + A3 * (cos t ^ 3 - 3 * cos t * sin t ^ 2) + B3 * (3 * cos t ^ 2 * sin t - sin t ^ 3)) ^ 2
       - (B1 * cos t - A1 * sin t + 2 * B2 * (cos t ^ 2 - sin t ^ 2) - 4 * A2 * cos t * sin t
          + 3 * B3 * (cos t ^ 3 - 3 * cos t * sin t ^ 2)
          - 3 * A3 * (3 * cos t ^ 2 * sin t - sin t ^ 3)) ^ 2)
      = 2 * π * A0 ^ 2 - 3 * π * (A2 ^ 2 + B2 ^ 2) - 8 * π * (A3 ^ 2 + B3 ^ 2) := by
  have key := P3_int_sum (n := 28) ![(A0^2), (2*A0*B1), (-2*A0*A2 - A1^2 + B1^2), (-2*A0*B3 - 4*A1*B2 - 2*A2*B1), (6*A1*A3 + A2^2 - 2*B1*B3 - 4*B2^2), (2*A2*B3 + 12*A3*B2), (-9*A3^2 + B3^2), (2*A0*A1), (4*A0*B2 + 4*A1*B1), (-6*A0*A3 - 10*A1*A2 + 8*B1*B2), (-20*A1*B3 - 20*A2*B2 - 12*A3*B1), (30*A2*A3 - 40*B2*B3), (60*A3*B3), (2*A0*A2 + A1^2 - B1^2), (6*A0*B3 + 8*A1*B2 + 10*A2*B1), (-24*A1*A3 - 18*A2^2 + 24*B1*B3 + 12*B2^2), (-80*A2*B3 - 60*A3*B2), (63*A3^2 - 87*B3^2), (2*A0*A3 + 2*A1*A2 - 4*B1*B2), (12*A1*B3 + 20*A2*B2 + 20*A3*B1), (-80*A2*A3 + 60*B2*B3), (-200*A3*B3), (2*A1*A3 + A2^2 - 6*B1*B3 - 4*B2^2), (30*A2*B3 + 40*A3*B2), (-87*A3^2 + 63*B3^2), (2*A2*A3 - 12*B2*B3), (60*A3*B3), (A3^2 - 9*B3^2)] ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] (by decide)
  rw [show (fun t => ((A0 + A1 * cos t + B1 * sin t + A2 * (cos t ^ 2 - sin t ^ 2)
          + 2 * B2 * cos t * sin t
          + A3 * (cos t ^ 3 - 3 * cos t * sin t ^ 2) + B3 * (3 * cos t ^ 2 * sin t - sin t ^ 3)) ^ 2
       - (B1 * cos t - A1 * sin t + 2 * B2 * (cos t ^ 2 - sin t ^ 2) - 4 * A2 * cos t * sin t
          + 3 * B3 * (cos t ^ 3 - 3 * cos t * sin t ^ 2)
          - 3 * A3 * (3 * cos t ^ 2 * sin t - sin t ^ 3)) ^ 2)) =
      fun t => ∑ k, (![(A0^2), (2*A0*B1), (-2*A0*A2 - A1^2 + B1^2), (-2*A0*B3 - 4*A1*B2 - 2*A2*B1), (6*A1*A3 + A2^2 - 2*B1*B3 - 4*B2^2), (2*A2*B3 + 12*A3*B2), (-9*A3^2 + B3^2), (2*A0*A1), (4*A0*B2 + 4*A1*B1), (-6*A0*A3 - 10*A1*A2 + 8*B1*B2), (-20*A1*B3 - 20*A2*B2 - 12*A3*B1), (30*A2*A3 - 40*B2*B3), (60*A3*B3), (2*A0*A2 + A1^2 - B1^2), (6*A0*B3 + 8*A1*B2 + 10*A2*B1), (-24*A1*A3 - 18*A2^2 + 24*B1*B3 + 12*B2^2), (-80*A2*B3 - 60*A3*B2), (63*A3^2 - 87*B3^2), (2*A0*A3 + 2*A1*A2 - 4*B1*B2), (12*A1*B3 + 20*A2*B2 + 20*A3*B1), (-80*A2*A3 + 60*B2*B3), (-200*A3*B3), (2*A1*A3 + A2^2 - 6*B1*B3 - 4*B2^2), (30*A2*B3 + 40*A3*B2), (-87*A3^2 + 63*B3^2), (2*A2*A3 - 12*B2*B3), (60*A3*B3), (A3^2 - 9*B3^2)] : Fin 28 → ℝ) k * (cos t ^ (![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6] : Fin 28 → ℕ) k * sin t ^ (![0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0] : Fin 28 → ℕ) k)
      from funext fun t => by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; ring, key]
  simp [Fin.sum_univ_succ, P3_Jv]
  ring



theorem P3_cubic_pt (R δ ya yb ma mb na nb A0 A1 B1 A2 B2 A3 B3 C S : ℝ)
    (hA0 : A0 = R + δ * (3 * (ya ^ 2 + yb ^ 2) - (ma ^ 2 + mb ^ 2)) / 2)
    (hA1 : A1 = ((3 * ya ^ 2 + yb ^ 2) * na + 2 * ya * yb * nb) / 4)
    (hB1 : B1 = ((ya ^ 2 + 3 * yb ^ 2) * nb + 2 * ya * yb * na) / 4)
    (hA2 : A2 = δ * (3 * (ya ^ 2 - yb ^ 2) - (ma ^ 2 - mb ^ 2)) / 2)
    (hB2 : B2 = δ * (3 * ya * yb - ma * mb))
    (hA3 : A3 = ((ya ^ 2 - yb ^ 2) * na - 2 * ya * yb * nb) / 4)
    (hB3 : B3 = ((ya ^ 2 - yb ^ 2) * nb + 2 * ya * yb * na) / 4)
    (hsc : S ^ 2 + C ^ 2 = 1) :
    R + δ * (3 * (ya * C + yb * S) ^ 2 - (ma * C + mb * S) ^ 2)
        + (ya * C + yb * S) ^ 2 * (na * C + nb * S) =
      A0 + A1 * C + B1 * S + A2 * (C ^ 2 - S ^ 2) + 2 * B2 * C * S
        + A3 * (C ^ 3 - 3 * C * S ^ 2) + B3 * (3 * C ^ 2 * S - S ^ 3) ∧
    δ * (6 * (ya * C + yb * S) * (yb * C - ya * S) - 2 * (ma * C + mb * S) * (mb * C - ma * S))
        + 2 * (ya * C + yb * S) * (yb * C - ya * S) * (na * C + nb * S)
        + (ya * C + yb * S) ^ 2 * (nb * C - na * S) =
      B1 * C - A1 * S + 2 * B2 * (C ^ 2 - S ^ 2) - 4 * A2 * C * S
        + 3 * B3 * (C ^ 3 - 3 * C * S ^ 2) - 3 * A3 * (3 * C ^ 2 * S - S ^ 3) := by
  subst hA0 hA1 hB1 hA2 hB2 hA3 hB3
  constructor
  · linear_combination
      (((3 * ya ^ 2 + yb ^ 2) * na + 2 * ya * yb * nb) / 4 * C
        + ((ya ^ 2 + 3 * yb ^ 2) * nb + 2 * ya * yb * na) / 4 * S
        + δ * (3 * (ya ^ 2 + yb ^ 2) - (ma ^ 2 + mb ^ 2)) / 2) * hsc
  · linear_combination
      (((ya ^ 2 + 3 * yb ^ 2) * nb + 2 * ya * yb * na) / 4 * C
        - ((3 * ya ^ 2 + yb ^ 2) * na + 2 * ya * yb * nb) / 4 * S) * hsc

theorem P3_hasDerivAt_lf (p q t : ℝ) :
    HasDerivAt (fun t => p * cos t + q * sin t) (q * cos t - p * sin t) t := by
  have := ((hasDerivAt_cos t).const_mul p).add ((hasDerivAt_sin t).const_mul q)
  exact this.congr_deriv (by ring)

theorem P3_hasDerivAt_F (R δ ya yb ma mb na nb t : ℝ) :
    HasDerivAt (fun t => R + δ * (3 * (ya * cos t + yb * sin t) ^ 2 - (ma * cos t + mb * sin t) ^ 2)
        + (ya * cos t + yb * sin t) ^ 2 * (na * cos t + nb * sin t))
      (δ * (6 * (ya * cos t + yb * sin t) * (yb * cos t - ya * sin t)
          - 2 * (ma * cos t + mb * sin t) * (mb * cos t - ma * sin t))
        + 2 * (ya * cos t + yb * sin t) * (yb * cos t - ya * sin t) * (na * cos t + nb * sin t)
        + (ya * cos t + yb * sin t) ^ 2 * (nb * cos t - na * sin t)) t := by
  have hY := P3_hasDerivAt_lf ya yb t
  have hM := P3_hasDerivAt_lf ma mb t
  have hN := P3_hasDerivAt_lf na nb t
  have := ((((hY.pow 2).const_mul 3).sub (hM.pow 2)).const_mul δ).const_add R |>.add
    ((hY.pow 2).mul hN)
  exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)


/-- Energy of `R + δ (3 Y² − M²) + Y² N` for linear forms `Y, M, N` in `(cos t, sin t)`. -/
theorem P3_cubic_energy (R δ ya yb ma mb na nb : ℝ) :
    ∫ t in (0)..(2 * π),
      ((R + δ * (3 * (ya * cos t + yb * sin t) ^ 2 - (ma * cos t + mb * sin t) ^ 2)
          + (ya * cos t + yb * sin t) ^ 2 * (na * cos t + nb * sin t)) ^ 2
       - (δ * (6 * (ya * cos t + yb * sin t) * (yb * cos t - ya * sin t)
              - 2 * (ma * cos t + mb * sin t) * (mb * cos t - ma * sin t))
          + 2 * (ya * cos t + yb * sin t) * (yb * cos t - ya * sin t) * (na * cos t + nb * sin t)
          + (ya * cos t + yb * sin t) ^ 2 * (nb * cos t - na * sin t)) ^ 2)
    = 2 * π * (R + δ * (3 * (ya ^ 2 + yb ^ 2) - (ma ^ 2 + mb ^ 2)) / 2) ^ 2
      - 3 * π * δ ^ 2 / 4 * (9 * (ya ^ 2 + yb ^ 2) ^ 2 - 12 * (ya * ma + yb * mb) ^ 2
          + 6 * (ya ^ 2 + yb ^ 2) * (ma ^ 2 + mb ^ 2) + (ma ^ 2 + mb ^ 2) ^ 2)
      - π / 2 * (ya ^ 2 + yb ^ 2) ^ 2 * (na ^ 2 + nb ^ 2) := by
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = R + δ * (3 * (ya ^ 2 + yb ^ 2) - (ma ^ 2 + mb ^ 2)) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = ((3 * ya ^ 2 + yb ^ 2) * na + 2 * ya * yb * nb) / 4 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = ((ya ^ 2 + 3 * yb ^ 2) * nb + 2 * ya * yb * na) / 4 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = δ * (3 * (ya ^ 2 - yb ^ 2) - (ma ^ 2 - mb ^ 2)) / 2 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = δ * (3 * ya * yb - ma * mb) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : ℝ, A3 = ((ya ^ 2 - yb ^ 2) * na - 2 * ya * yb * nb) / 4 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : ℝ, B3 = ((ya ^ 2 - yb ^ 2) * nb + 2 * ya * yb * na) / 4 := ⟨_, rfl⟩
  refine (intervalIntegral.integral_congr (fun t _ => ?_)).trans
    ((P3_energy A0 A1 B1 A2 B2 A3 B3).trans ?_)
  · obtain ⟨h1, h2⟩ := P3_cubic_pt R δ ya yb ma mb na nb A0 A1 B1 A2 B2 A3 B3 (cos t) (sin t)
      hA0 hA1 hB1 hA2 hB2 hA3 hB3 (sin_sq_add_cos_sq t)
    rw [h1, h2]
  · subst hA0 hA1 hB1 hA2 hB2 hA3 hB3
    ring

/-- Completeness of an orthonormal frame in coordinates. -/
theorem P3_frame {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) (i j : Fin 3) :
    a i * a j + b i * b j + u i * u j = if i = j then 1 else 0 := by
  have := congrArg (fun x : E3 => x i) (W6_expand hf (EuclideanSpace.single j 1))
  simp only [EuclideanSpace.inner_single_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    map_one, one_mul, PiLp.single_apply] at this
  rw [← this]; ring

theorem P3_unit {u : E3} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1
  linear_combination h1

theorem P3_deriv_F (R δ ya yb ma mb na nb t : ℝ) :
    deriv (fun t => R + δ * (3 * (ya * cos t + yb * sin t) ^ 2 - (ma * cos t + mb * sin t) ^ 2)
        + (ya * cos t + yb * sin t) ^ 2 * (na * cos t + nb * sin t)) t =
      δ * (6 * (ya * cos t + yb * sin t) * (yb * cos t - ya * sin t)
          - 2 * (ma * cos t + mb * sin t) * (mb * cos t - ma * sin t))
        + 2 * (ya * cos t + yb * sin t) * (yb * cos t - ya * sin t) * (na * cos t + nb * sin t)
        + (ya * cos t + yb * sin t) ^ 2 * (nb * cos t - na * sin t) :=
  (P3_hasDerivAt_F R δ ya yb ma mb na nb t).deriv

/-- `gc (hc θ) a b` as an explicit trigonometric polynomial. -/
theorem P3_gc_eq (θ : ℝ) (a b : E3) :
    gc (hc θ) a b = fun t => Rc + δc * (3 * (a 1 * cos t + b 1 * sin t) ^ 2
        - ((sin θ * a 0 + cos θ * a 2) * cos t + (sin θ * b 0 + cos θ * b 2) * sin t) ^ 2)
      + (a 1 * cos t + b 1 * sin t) ^ 2
        * ((a 2 + ηc θ * a 0) * cos t + (b 2 + ηc θ * b 0) * sin t) := by
  funext t
  simp only [gc, hc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem P3_inner_bc (θ : ℝ) (u : E3) : ⟪bc θ, u⟫ = sin θ * u 0 + cos θ * u 2 := by
  simp [bc, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem P3_inner_bc' (θ : ℝ) (u : E3) : ⟪bc' θ, u⟫ = cos θ * u 0 - sin θ * u 2 := by
  simp [bc', PiLp.inner_apply, Fin.sum_univ_three]; ring


/-- (P3) Area closed form. -/
theorem area_closed (θ : ℝ) {a b u : E3} (hf : Orthonormal ℝ ![a, b, u]) :
    1 / 2 * ∫ t in (0)..(2 * π), (gc (hc θ) a b t ^ 2 - deriv (gc (hc θ) a b) t ^ 2) = Ac θ u := by
  obtain ⟨-, -, hun, -, -, -⟩ := W6_frame_facts hf
  have hu := P3_unit hun
  have hsc := sin_sq_add_cos_sq θ
  have F00 : a 0 * a 0 + b 0 * b 0 + u 0 * u 0 = 1 := by simpa using P3_frame hf 0 0
  have F11 : a 1 * a 1 + b 1 * b 1 + u 1 * u 1 = 1 := by simpa using P3_frame hf 1 1
  have F22 : a 2 * a 2 + b 2 * b 2 + u 2 * u 2 = 1 := by simpa using P3_frame hf 2 2
  have F01 : a 1 * a 0 + b 1 * b 0 + u 1 * u 0 = 0 := by simpa using P3_frame hf 1 0
  have F02 : a 0 * a 2 + b 0 * b 2 + u 0 * u 2 = 0 := by simpa using P3_frame hf 0 2
  have F12 : a 1 * a 2 + b 1 * b 2 + u 1 * u 2 = 0 := by simpa using P3_frame hf 1 2
  have hYY : a 1 ^ 2 + b 1 ^ 2 = 1 - u 1 ^ 2 := by linear_combination F11
  have hMM : (sin θ * a 0 + cos θ * a 2) ^ 2 + (sin θ * b 0 + cos θ * b 2) ^ 2 =
      1 - (sin θ * u 0 + cos θ * u 2) ^ 2 := by
    linear_combination sin θ ^ 2 * F00 + 2 * sin θ * cos θ * F02 + cos θ ^ 2 * F22 + hsc
  have hYM : a 1 * (sin θ * a 0 + cos θ * a 2) + b 1 * (sin θ * b 0 + cos θ * b 2) =
      -(u 1 * (sin θ * u 0 + cos θ * u 2)) := by
    linear_combination sin θ * F01 + cos θ * F12
  have hNN : (a 2 + ηc θ * a 0) ^ 2 + (b 2 + ηc θ * b 0) ^ 2 =
      1 + ηc θ ^ 2 - (u 2 + ηc θ * u 0) ^ 2 := by
    linear_combination F22 + 2 * ηc θ * F02 + ηc θ ^ 2 * F00
  rw [P3_gc_eq]
  simp only [P3_deriv_F]
  rw [P3_cubic_energy, hYY, hMM, hYM, hNN, Ac, tc, P3_inner_bc, P3_inner_bc']
  linear_combination (9 * π * δc ^ 2 / 2 * (u 0 ^ 2 + u 2 ^ 2)) * hsc + (9 * π * δc ^ 2 / 2) * hu

theorem norm_bc (θ : ℝ) : ‖bc θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [bc, Real.sin_sq_add_cos_sq]

theorem inner_bc_self (θ : ℝ) : ⟪bc θ, bc θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_bc]; norm_num

theorem bc_one (θ : ℝ) : bc θ 1 = 0 := by simp [bc]

theorem inner_sq_le_one {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, one_mul] at h
  have h0 := abs_nonneg ⟪u, v⟫
  nlinarith [sq_abs ⟪u, v⟫]

theorem eq_or_eq_neg_of_inner_sq {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u, v⟫ ^ 2 = 1) : u = v ∨ u = -v := by
  have h' : (⟪u, v⟫ - 1) * (⟪u, v⟫ + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h' with h1 | h1
  · left
    have : ‖u - v‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real, hu, hv]; linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  · right
    have : ‖u + v‖ ^ 2 = 0 := by
      rw [@norm_add_sq_real, hu, hv]; linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- (P4) The perimeter is uniquely maximal at `±b_θ`. -/
theorem P_unique {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) : IsUniqueMaxUpToSign (Pc θ) (bc θ) := by
  have _ := hθ
  refine ⟨norm_bc θ, fun u hu => ?_⟩
  have hb := inner_sq_le_one (norm_bc θ) hu
  have h1 : 0 ≤ u 1 ^ 2 := sq_nonneg _
  have hP : Pc θ (bc θ) = π * (2 * Rc + δc * 3) := by
    simp only [Pc, tc, inner_bc_self, bc_one]; ring
  have hd : (0 : ℝ) < δc := by norm_num [δc]
  refine ⟨?_, fun hle => ?_⟩
  · rw [hP, Pc, tc]
    gcongr
    nlinarith
  · rw [hP, Pc, tc] at hle
    have h2 : δc * 3 ≤ δc * (2 + ⟪bc θ, u⟫ ^ 2 - 3 * u 1 ^ 2) := by
      have := (mul_le_mul_iff_right₀ Real.pi_pos).1 hle
      linarith
    have h3 : ⟪bc θ, u⟫ ^ 2 = 1 := by nlinarith
    rw [real_inner_comm] at h3
    exact eq_or_eq_neg_of_inner_sq hu (norm_bc θ) h3

theorem Pc_pos (θ : ℝ) {u : E3} (hu : ‖u‖ = 1) : 0 < Pc θ u := by
  have h1 : u 1 ^ 2 ≤ 1 := by
    have : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
    rw [hu] at this; linarith
  have h2 := sq_nonneg ⟪bc θ, u⟫
  unfold Pc tc
  apply mul_pos Real.pi_pos
  norm_num [Rc, δc]
  nlinarith

-- Helpers for (P5)

noncomputable def AcF (σ γ η x y z : ℝ) : ℝ :=
  Rc ^ 2 + Rc * (δc * (2 + (σ * x + γ * z) ^ 2 - 3 * y ^ 2))
    - (δc * (2 + (σ * x + γ * z) ^ 2 - 3 * y ^ 2)) ^ 2 / 8
    - 9 / 2 * δc ^ 2 * (γ * x - σ * z) ^ 2
    - 1 / 4 * (1 - y ^ 2) ^ 2 * (1 + η ^ 2 - (z + η * x) ^ 2)

theorem AcF_diff (σ γ Λ η x y z : ℝ) (hu : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hΛ : Λ = Rc * δc + δc ^ 2 * (4 - γ ^ 2 / 4)) (hη : η = -2 * Λ * (2 * σ * γ)) :
    AcF σ γ η x y z - AcF σ γ η 0 0 1 =
      Λ * (2 * σ * γ) * (x * z) * (y ^ 2 * (2 - y ^ 2)) - Λ * (γ ^ 2 - σ ^ 2) * x ^ 2
      + (-(Rc * δc) * (γ ^ 2 + 3) + 9 / 2 * δc ^ 2 * σ ^ 2
          + δc ^ 2 / 4 * (2 + γ ^ 2) * (γ ^ 2 + 3)) * y ^ 2
      - δc ^ 2 / 8 * (-(γ ^ 2 - σ ^ 2) * x ^ 2 + 2 * σ * γ * (x * z) - (γ ^ 2 + 3) * y ^ 2) ^ 2
      - 1 / 4 * (1 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2)
      + 1 / 4 * (1 - y ^ 2) ^ 2 * η ^ 2 * x ^ 2 + 1 / 4 * η ^ 2 * (y ^ 2 * (2 - y ^ 2)) := by
  have hA : (σ * x + γ * z) ^ 2
      = γ ^ 2 + (-(γ ^ 2 - σ ^ 2) * x ^ 2 + 2 * σ * γ * (x * z) - γ ^ 2 * y ^ 2) := by
    linear_combination γ ^ 2 * hu
  have hB : (γ * x - σ * z) ^ 2
      = σ ^ 2 + ((γ ^ 2 - σ ^ 2) * x ^ 2 - 2 * σ * γ * (x * z) - σ ^ 2 * y ^ 2) := by
    linear_combination σ ^ 2 * hu
  have hC : (z + η * x) ^ 2 = 1 - x ^ 2 - y ^ 2 + 2 * η * (x * z) + η ^ 2 * x ^ 2 := by
    linear_combination hu
  unfold AcF
  rw [hA, hB, hC]
  subst hη
  subst hΛ
  ring

theorem AcF_T1 {Λ σ γ x y z : ℝ} (hu : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hΛ0 : 0 ≤ Λ)
    (hS0 : 0 ≤ 2 * σ * γ) (hS1 : 2 * σ * γ ≤ 1) :
    Λ * (2 * σ * γ) * (x * z) * (y ^ 2 * (2 - y ^ 2)) ≤ Λ * y ^ 2 := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith only [hu, sq_nonneg x, sq_nonneg z]
  have hxz : x * z ≤ 1 / 2 := by nlinarith only [hu, sq_nonneg (x - z), sq_nonneg y]
  have hq0 : 0 ≤ y ^ 2 * (2 - y ^ 2) := by
    apply mul_nonneg (sq_nonneg y); linarith
  have hw : 2 * σ * γ * (x * z) ≤ 1 / 2 := by
    nlinarith only [hS1, mul_nonneg hS0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x * z)]
  have h1 := mul_le_mul_of_nonneg_right hw hq0
  have h2 : 1 / 2 * (y ^ 2 * (2 - y ^ 2)) ≤ y ^ 2 := by nlinarith only [sq_nonneg (y ^ 2)]
  have h3 : 2 * σ * γ * (x * z) * (y ^ 2 * (2 - y ^ 2)) ≤ y ^ 2 := le_trans h1 h2
  have h4 := mul_le_mul_of_nonneg_left h3 hΛ0
  calc Λ * (2 * σ * γ) * (x * z) * (y ^ 2 * (2 - y ^ 2))
      = Λ * (2 * σ * γ * (x * z) * (y ^ 2 * (2 - y ^ 2))) := by ring
    _ ≤ Λ * y ^ 2 := h4

theorem AcF_T2 {Λ σ γ x : ℝ} (hs : σ ^ 2 + γ ^ 2 = 1) (hΛ0 : 0 ≤ Λ) :
    -(Λ * (γ ^ 2 - σ ^ 2) * x ^ 2) ≤ Λ * x ^ 2 := by
  have h0 : 0 ≤ 1 + (γ ^ 2 - σ ^ 2) := by nlinarith only [hs, sq_nonneg γ]
  have h1 : 0 ≤ Λ * x ^ 2 * (1 + (γ ^ 2 - σ ^ 2)) :=
    mul_nonneg (mul_nonneg hΛ0 (sq_nonneg x)) h0
  linarith only [h1]

theorem AcF_K {σ γ : ℝ} (hs : σ ^ 2 + γ ^ 2 = 1) :
    -(Rc * δc) * (γ ^ 2 + 3) + 9 / 2 * δc ^ 2 * σ ^ 2
      + δc ^ 2 / 4 * (2 + γ ^ 2) * (γ ^ 2 + 3) ≤ -3 / 1000 + 15 / 2 / 100000000 := by
  have hRδ : Rc * δc = 1 / 1000 := by norm_num [Rc, δc]
  have hδ2 : δc ^ 2 = 1 / 100000000 := by norm_num [δc]
  rw [hRδ, hδ2]
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith only [hs, sq_nonneg σ]
  nlinarith only [hs, hγ2, sq_nonneg γ, mul_nonneg (sq_nonneg γ) (by linarith : (0 : ℝ) ≤ 1 - γ ^ 2)]

theorem AcF_T6 {Λ η x y : ℝ} (hy2 : y ^ 2 ≤ 1) (hη2 : η ^ 2 ≤ 4 * Λ ^ 2) :
    1 / 4 * (1 - y ^ 2) ^ 2 * η ^ 2 * x ^ 2 ≤ Λ ^ 2 * x ^ 2 := by
  have hp1 : (1 - y ^ 2) ^ 2 ≤ 1 := by nlinarith only [hy2, sq_nonneg y]
  have h1 : (1 - y ^ 2) ^ 2 * η ^ 2 ≤ η ^ 2 := by nlinarith only [hp1, sq_nonneg η]
  have h2 : (1 - y ^ 2) ^ 2 * η ^ 2 ≤ 4 * Λ ^ 2 := le_trans h1 hη2
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  linarith only [h3]

theorem AcF_T7 {Λ η y : ℝ} (hy2 : y ^ 2 ≤ 1) (hη2 : η ^ 2 ≤ 4 * Λ ^ 2) :
    1 / 4 * η ^ 2 * (y ^ 2 * (2 - y ^ 2)) ≤ 2 * (Λ ^ 2 * y ^ 2) := by
  have hq0 : 0 ≤ y ^ 2 * (2 - y ^ 2) := by
    apply mul_nonneg (sq_nonneg y); linarith
  have h1 : y ^ 2 * (2 - y ^ 2) ≤ 2 * y ^ 2 := by nlinarith only [sq_nonneg (y ^ 2)]
  have h2 := mul_le_mul hη2 h1 hq0 (by positivity)
  linarith only [h2]

theorem AcF_eta2 {Λ σ γ η : ℝ} (hη : η = -2 * Λ * (2 * σ * γ))
    (hS0 : 0 ≤ 2 * σ * γ) (hS1 : 2 * σ * γ ≤ 1) : η ^ 2 ≤ 4 * Λ ^ 2 := by
  rw [hη]
  have h1 : (2 * σ * γ) ^ 2 ≤ 1 := pow_le_one₀ hS0 hS1
  calc (-2 * Λ * (2 * σ * γ)) ^ 2 = 4 * Λ ^ 2 * (2 * σ * γ) ^ 2 := by ring
    _ ≤ 4 * Λ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * Λ ^ 2 := by ring

/-- The final linear combination, with every nonlinear term abstracted. -/
theorem AcF_final {X Y P T1 T2 T3 T4 T6 T7 Λx Λy Λ2x Λ2y : ℝ}
    (hY : 0 ≤ Y) (hXY : X + Y ≤ 1) (hP0 : 0 ≤ P)
    (hP : Y ≤ 1 / 2 → 1 / 4 * (X + Y) ≤ P)
    (h1 : T1 ≤ Λy) (h2 : T2 ≤ Λx) (h3 : T3 ≤ (-3 / 1000 + 15 / 2 / 100000000) * Y)
    (h4 : 0 ≤ T4) (h6 : T6 ≤ Λ2x) (h7 : T7 ≤ 2 * Λ2y)
    (hLx : Λx ≤ (1 / 1000 + 4 / 100000000) * X) (hLy : Λy ≤ (1 / 1000 + 4 / 100000000) * Y)
    (hL2x : Λ2x ≤ (1 / 1000 + 4 / 100000000) ^ 2 * X)
    (hL2y : Λ2y ≤ (1 / 1000 + 4 / 100000000) ^ 2 * Y) :
    T1 + T2 + T3 - T4 - 1 / 4 * P + T6 + T7 ≤ -(X + Y) / 10000 := by
  rcases le_or_gt Y (1 / 2) with hy | hy
  · have := hP hy
    linarith
  · have hP' : 0 ≤ 1 / 4 * P := by linarith
    have hxy : X ≤ Y := by linarith
    nlinarith

theorem AcF_le {σ γ η x y z : ℝ} (hu : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hs : σ ^ 2 + γ ^ 2 = 1)
    (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (hη : η = -2 * (Rc * δc + δc ^ 2 * (4 - γ ^ 2 / 4)) * (2 * σ * γ)) :
    AcF σ γ η x y z ≤ AcF σ γ η 0 0 1 - (x ^ 2 + y ^ 2) / 10000 := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Rc * δc + δc ^ 2 * (4 - γ ^ 2 / 4) := ⟨_, rfl⟩
  rw [← hΛ] at hη
  have hRδ : Rc * δc = 1 / 1000 := by norm_num [Rc, δc]
  have hδ2 : δc ^ 2 = 1 / 100000000 := by norm_num [δc]
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith only [hs, sq_nonneg σ]
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ, hRδ, hδ2]; nlinarith only [hγ2]
  have hΛL : Λ ≤ 1 / 1000 + 4 / 100000000 := by
    rw [hΛ, hRδ, hδ2]; nlinarith only [sq_nonneg γ]
  have hS0 : 0 ≤ 2 * σ * γ := by positivity
  have hS1 : 2 * σ * γ ≤ 1 := by nlinarith only [hs, sq_nonneg (σ - γ)]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith only [hu, sq_nonneg x, sq_nonneg z]
  have hη2 := AcF_eta2 hη hS0 hS1
  have hd := AcF_diff σ γ Λ η x y z hu hΛ hη
  have hfin := AcF_final (X := x ^ 2) (Y := y ^ 2) (P := (1 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2))
    (sq_nonneg y) (by nlinarith only [hu, sq_nonneg z])
    (mul_nonneg (sq_nonneg _) (by positivity))
    (fun hy => by
      have : 1 / 4 ≤ (1 - y ^ 2) ^ 2 := by nlinarith only [hy, sq_nonneg y]
      nlinarith only [this, sq_nonneg x, sq_nonneg y])
    (AcF_T1 hu hΛ0 hS0 hS1) (AcF_T2 (x := x) hs hΛ0)
    (mul_le_mul_of_nonneg_right (AcF_K hs) (sq_nonneg y))
    (by positivity : (0:ℝ) ≤ δc ^ 2 / 8 *
      (-(γ ^ 2 - σ ^ 2) * x ^ 2 + 2 * σ * γ * (x * z) - (γ ^ 2 + 3) * y ^ 2) ^ 2)
    (AcF_T6 (x := x) hy2 hη2) (AcF_T7 hy2 hη2)
    (mul_le_mul_of_nonneg_right hΛL (sq_nonneg x))
    (mul_le_mul_of_nonneg_right hΛL (sq_nonneg y))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΛ0 hΛL 2) (sq_nonneg x))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΛ0 hΛL 2) (sq_nonneg y))
  have hP : 1 / 4 * ((1 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2)) = 1 / 4 * (1 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2) := by ring
  rw [hP] at hfin
  linarith only [hd, hfin]


theorem inner_bc (θ : ℝ) (u : E3) : ⟪bc θ, u⟫ = sin θ * u 0 + cos θ * u 2 := by
  simp [bc, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_bc' (θ : ℝ) (u : E3) : ⟪bc' θ, u⟫ = cos θ * u 0 - sin θ * u 2 := by
  simp [bc', PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_sq_coords (u : E3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

theorem e3_coords : e3 0 = 0 ∧ e3 1 = 0 ∧ e3 2 = 1 := by
  simp [e3]

theorem norm_e3 : ‖e3‖ = 1 := by
  have h := norm_sq_coords e3
  obtain ⟨h0, h1, h2⟩ := e3_coords
  rw [h0, h1, h2] at h
  have : ‖e3‖ ^ 2 = 1 ^ 2 := by rw [h]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 this

theorem Ac_eq_AcF (θ : ℝ) (u : E3) :
    Ac θ u = π * AcF (sin θ) (cos θ) (ηc θ) (u 0) (u 1) (u 2) := by
  simp only [Ac, tc, AcF, inner_bc, inner_bc']

theorem ηc_eq (θ : ℝ) :
    ηc θ = -2 * (Rc * δc + δc ^ 2 * (4 - cos θ ^ 2 / 4)) * (2 * sin θ * cos θ) := by
  rw [ηc, Λc, sin_two_mul]

theorem Ac_e3 (θ : ℝ) : Ac θ e3 = π * AcF (sin θ) (cos θ) (ηc θ) 0 0 1 := by
  obtain ⟨h0, h1, h2⟩ := e3_coords
  rw [Ac_eq_AcF, h0, h1, h2]

theorem coords_eq_e3 {u : E3} (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 1 ∨ u 2 = -1) :
    u = e3 ∨ u = -e3 := by
  rcases h2 with h2 | h2
  · left
    ext i
    fin_cases i <;> simp [e3, h0, h1, h2]
  · right
    ext i
    fin_cases i <;> simp [e3, h0, h1, h2]

theorem AcF_pos {σ γ η x y z : ℝ} (hu : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hs : σ ^ 2 + γ ^ 2 = 1)
    (hη : η ^ 2 ≤ 1) : 0 < AcF σ γ η x y z := by
  have hA : (σ * x + γ * z) ^ 2 + (σ * z - γ * x) ^ 2 = (σ ^ 2 + γ ^ 2) * (x ^ 2 + z ^ 2) := by
    ring
  have hB : (γ * x - σ * z) ^ 2 + (γ * z + σ * x) ^ 2 = (σ ^ 2 + γ ^ 2) * (x ^ 2 + z ^ 2) := by
    ring
  rw [hs, one_mul] at hA hB
  have hA1 : (σ * x + γ * z) ^ 2 ≤ 1 := by
    nlinarith only [hA, hu, sq_nonneg (σ * z - γ * x), sq_nonneg y]
  have hB1 : (γ * x - σ * z) ^ 2 ≤ 1 := by
    nlinarith only [hB, hu, sq_nonneg (γ * z + σ * x), sq_nonneg y]
  have hy1 : y ^ 2 ≤ 1 := by nlinarith only [hu, sq_nonneg x, sq_nonneg z]
  have hp0 : 0 ≤ (1 - y ^ 2) ^ 2 := sq_nonneg _
  have hp1 : (1 - y ^ 2) ^ 2 ≤ 1 := by nlinarith only [hy1, sq_nonneg y]
  have hQ : 1 + η ^ 2 - (z + η * x) ^ 2 ≤ 2 := by nlinarith only [hη, sq_nonneg (z + η * x)]
  have hpQ : 1 / 4 * (1 - y ^ 2) ^ 2 * (1 + η ^ 2 - (z + η * x) ^ 2) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hQ hp0
    linarith only [this, hp1]
  have hR : Rc = 10 := rfl
  have hδ : δc = 1 / 10000 := rfl
  unfold AcF
  rw [hR, hδ]
  generalize 1 / 4 * (1 - y ^ 2) ^ 2 * (1 + η ^ 2 - (z + η * x) ^ 2) = W at hpQ ⊢
  generalize (γ * x - σ * z) ^ 2 = B at hB1 ⊢
  have hw0 : -1 ≤ 2 + (σ * x + γ * z) ^ 2 - 3 * y ^ 2 := by
    nlinarith only [hy1, sq_nonneg (σ * x + γ * z)]
  have hw1 : 2 + (σ * x + γ * z) ^ 2 - 3 * y ^ 2 ≤ 3 := by
    nlinarith only [hA1, sq_nonneg y]
  generalize 2 + (σ * x + γ * z) ^ 2 - 3 * y ^ 2 = w at hw0 hw1 ⊢
  nlinarith only [hw0, hw1, hpQ, hB1, sq_nonneg (γ * x - σ * z),
    mul_nonneg (by linarith : (0 : ℝ) ≤ w + 1) (by linarith : (0 : ℝ) ≤ 3 - w)]

/-- (P5) The area is uniquely maximal at `±e₃`. -/
theorem A_unique {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) : IsUniqueMaxUpToSign (Ac θ) e3 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hσ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos])
  have hγ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩
  have hs : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  refine ⟨norm_e3, fun u hu => ?_⟩
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  have key := AcF_le hu' hs hσ hγ (ηc_eq θ)
  rw [Ac_eq_AcF, Ac_e3]
  have hnn : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) pi_pos.le, fun hle => ?_⟩
  have h1 := le_of_mul_le_mul_left hle pi_pos
  have hs0 : u 0 ^ 2 + u 1 ^ 2 ≤ 0 := by linarith
  have hx : u 0 = 0 := by nlinarith only [hs0, sq_nonneg (u 0), sq_nonneg (u 1)]
  have hy : u 1 = 0 := by nlinarith only [hs0, sq_nonneg (u 0), sq_nonneg (u 1)]
  have hz : u 2 ^ 2 = 1 := by rw [hx, hy] at hu'; linarith
  have hz' : (u 2 - 1) * (u 2 + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hz' with h | h
  · exact coords_eq_e3 hx hy (Or.inl (by linarith))
  · exact coords_eq_e3 hx hy (Or.inr (by linarith))

theorem Ac_pos (θ : ℝ) {u : E3} (hu : ‖u‖ = 1) : 0 < Ac θ u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  have hs : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hS : (2 * sin θ * cos θ) ^ 2 ≤ 1 := by
    nlinarith only [hs, sq_nonneg (sin θ ^ 2 - cos θ ^ 2)]
  have hγ2 : cos θ ^ 2 ≤ 1 := by nlinarith only [hs, sq_nonneg (sin θ)]
  have hΛ0 : 0 ≤ Rc * δc + δc ^ 2 * (4 - cos θ ^ 2 / 4) := by
    norm_num [Rc, δc]; nlinarith only [hγ2]
  have hΛ1 : Rc * δc + δc ^ 2 * (4 - cos θ ^ 2 / 4) ≤ 1 / 4 := by
    norm_num [Rc, δc]; nlinarith only [sq_nonneg (cos θ)]
  have hη : ηc θ ^ 2 ≤ 1 := by
    rw [ηc_eq]
    generalize Rc * δc + δc ^ 2 * (4 - cos θ ^ 2 / 4) = L at hΛ0 hΛ1
    generalize 2 * sin θ * cos θ = S at hS
    have hL2 : L ^ 2 ≤ 1 / 16 := by nlinarith only [hΛ0, hΛ1]
    have := mul_le_mul hL2 hS (sq_nonneg S) (by norm_num)
    nlinarith only [this]
  rw [Ac_eq_AcF]
  exact mul_pos pi_pos (AcF_pos hu' hs hη)

/-! ## Adapters to the statement's definitions -/

/-- (Q1) The statement's shadow is the orthogonal projection. -/
theorem stmt_shadow_eq (K : Set E3) {u : E3} (hu : ‖u‖ = 1) :
    OMA.S_mo_511069.shadow K u = shadow K u := by
  unfold OMA.S_mo_511069.shadow shadow
  refine Set.image_congr fun x _ => ?_
  rw [projPerp, Submodule.starProjection_orthogonal, sub_apply,
    Submodule.starProjection_singleton, hu]
  simp [real_inner_comm]

/-- (Q2) The unnormalized Hausdorff area is a positive finite multiple of the Euclidean one. -/
theorem muH2_eq : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ S : Set E3, μH[2] S = c * μHE[2] S := by
  set k := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (μH[((2 : ℕ) : ℝ)]) with hk
  have hk0 : (k : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)
  refine ⟨(k : ℝ≥0∞)⁻¹, ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top, ENNReal.inv_ne_top.2 hk0,
    fun S => ?_⟩
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ← hk, ENNReal.smul_def,
    smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top, one_mul]
  norm_num

theorem Q3_shadow_subset (K : Set E3) (u : E3) : shadow K u ⊆ ((ℝ ∙ u)ᗮ : Set E3) := by
  rintro _ ⟨x, -, rfl⟩
  exact (ℝ ∙ u)ᗮ.starProjection_apply_mem x

theorem Q3_perp_subset_span (hh : GoodSupport h) (u : E3) :
    ((ℝ ∙ u)ᗮ : Set E3) ⊆ affineSpan ℝ (shadow (Kh h) u) := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (zero_mem_interior_Kh hh))
  have hmem : ∀ y : E3, y ∈ (ℝ ∙ u)ᗮ → ‖y‖ < ε → y ∈ shadow (Kh h) u := by
    intro y hy hyε
    refine ⟨y, hball (by simpa using hyε), ?_⟩
    show (ℝ ∙ u)ᗮ.starProjection y = y
    exact Submodule.starProjection_eq_self_iff.2 hy
  intro x hx
  set t : ℝ := ε / (2 * (‖x‖ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htx : ‖t • x‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  have h1 : t • x ∈ affineSpan ℝ (shadow (Kh h) u) :=
    subset_affineSpan ℝ _ (hmem _ (Submodule.smul_mem _ _ hx) htx)
  have h0 : (0 : E3) ∈ affineSpan ℝ (shadow (Kh h) u) :=
    subset_affineSpan ℝ _ (hmem 0 (Submodule.zero_mem _) (by simpa using hε))
  have := (affineSpan ℝ (shadow (Kh h) u)).smul_vsub_vadd_mem t⁻¹ h1 h0 h0
  simpa [smul_smul, inv_mul_cancel₀ ht0.ne'] using this

theorem Q3_span_eq (hh : GoodSupport h) (u : E3) :
    (affineSpan ℝ (shadow (Kh h) u) : Set E3) = ((ℝ ∙ u)ᗮ : Set E3) := by
  refine Set.Subset.antisymm ?_ (Q3_perp_subset_span hh u)
  have : affineSpan ℝ (shadow (Kh h) u) ≤ ((ℝ ∙ u)ᗮ).toAffineSubspace :=
    affineSpan_le.2 (Q3_shadow_subset _ u)
  intro x hx
  simpa using this hx

theorem Q3_frontier_congr {A B : Set E3} (hAB : A = B) (S : Set E3) :
    ((↑) : A → E3) '' frontier (((↑) : A → E3) ⁻¹' S) =
      ((↑) : B → E3) '' frontier (((↑) : B → E3) ⁻¹' S) := by
  subst hAB; rfl

/-- (Q3) The intrinsic frontier of the shadow is its frontier in the plane. -/
theorem stmt_perim_eq (hh : GoodSupport h) {u : E3} (hu : ‖u‖ = 1) :
    OMA.S_mo_511069.shadowPerimeter (Kh h) u = shadowPerimeter (Kh h) u := by
  unfold OMA.S_mo_511069.shadowPerimeter shadowPerimeter shadowBoundary intrinsicFrontier
  rw [stmt_shadow_eq _ hu]
  congr 1
  exact Q3_frontier_congr (Q3_span_eq hh u) _

/-- (Q4) From our uniqueness to the statement's strict uniqueness. -/
theorem uniquely_of {G : E3 → ℝ≥0∞} {u₀ : E3} (hG : IsUniqueMaxUpToSign G u₀) :
    OMA.S_mo_511069.uniquelyMaximizes G u₀ := by
  obtain ⟨hu₀, hmax⟩ := hG
  refine ⟨hu₀, fun w hw h1 h2 => ?_⟩
  obtain ⟨hle, heq⟩ := hmax w hw
  refine lt_of_le_of_ne hle fun he => ?_
  rcases heq he.symm.le with h | h
  · exact h1 h
  · exact h2 h

/-- (Q5) Area values of the construction, in the statement's normalization. -/
theorem stmt_area_unique {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) :
    OMA.S_mo_511069.uniquelyMaximizes (OMA.S_mo_511069.shadowArea (Kh (hc θ))) e3 := by
  obtain ⟨c, hc0, hctop, hcS⟩ := muH2_eq
  have key : ∀ w : E3, ‖w‖ = 1 →
      OMA.S_mo_511069.shadowArea (Kh (hc θ)) w = c * ENNReal.ofReal (Ac θ w) := by
    intro w hw
    obtain ⟨a, b, hf⟩ := exists_frame hw
    rw [OMA.S_mo_511069.shadowArea, stmt_shadow_eq _ hw, hcS, ← shadowArea,
      shadowArea_Kh (good_hc hθ) hf, area_closed θ hf]
  obtain ⟨he3, hmax⟩ := A_unique hθ
  refine ⟨he3, fun w hw hne hne' => ?_⟩
  have hlt : Ac θ w < Ac θ e3 := by
    obtain ⟨h1, h2⟩ := hmax w hw
    exact lt_of_le_not_ge h1 (fun h => (h2 h).elim hne hne')
  rw [key w hw, key e3 he3, mul_comm c, mul_comm c]
  exact ENNReal.mul_lt_mul_left hc0 hctop ((ENNReal.ofReal_lt_ofReal_iff (Ac_pos θ he3)).2 hlt)

/-- (Q6) Perimeter values of the construction. -/
theorem stmt_perim_unique {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) :
    OMA.S_mo_511069.uniquelyMaximizes (OMA.S_mo_511069.shadowPerimeter (Kh (hc θ))) (bc θ) := by
  apply uniquely_of
  refine IsUniqueMaxUpToSign.ofReal (P_unique hθ) (fun u hu => (Pc_pos θ hu).le) ?_
  intro w hw
  obtain ⟨a, b, hf⟩ := exists_frame hw
  rw [stmt_perim_eq (good_hc hθ) hw, shadowPerimeter_Kh (good_hc hθ) hf, perim_closed θ hf]

/-- (Q7) The angle. -/
theorem angle_eq {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) : Real.arccos |inner ℝ e3 (bc θ)| = θ := by
  have hi : inner ℝ e3 (bc θ) = cos θ := by
    simp [e3, bc, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  have hc : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [hi, abs_of_nonneg hc, Real.arccos_cos hθ.1 (by linarith [hθ.2, Real.pi_pos])]

end MO511069

open MO511069 in
theorem OMA.solution : type_of% @OMA.S_mo_511069.main := by
  intro θ hθ
  exact ⟨Kh (hc θ), e3, bc θ, isCompact_Kh (good_hc hθ), convex_Kh,
    ⟨0, zero_mem_interior_Kh (good_hc hθ)⟩, stmt_area_unique hθ, stmt_perim_unique hθ, angle_eq hθ⟩
