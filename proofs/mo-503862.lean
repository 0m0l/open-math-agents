import OMAStatements.S_mo_503862
import Mathlib

namespace OMA.Aux503862
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory OMA.S_mo_503862

abbrev E := EuclideanSpace ℝ (Fin 4)

theorem germ {φ ψ : E → ℝ} {x : E} (h : φ =ᶠ[𝓝 x] ψ) :
    absGaussCurvature φ x = absGaussCurvature ψ x := by
  have h1 : fderiv ℝ φ =ᶠ[𝓝 x] fderiv ℝ ψ := h.fderiv
  have h2 : fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ (fderiv ℝ ψ) x := h1.fderiv_eq
  have h3 : fderiv ℝ φ x = fderiv ℝ ψ x := h.fderiv_eq
  have hb : borderedHessian φ x = borderedHessian ψ x := by
    ext a b
    rcases a with _ | i <;> rcases b with _ | j <;> simp [borderedHessian, h2, h3]
  simp only [absGaussCurvature, hb, h3]

theorem cont_abs {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {x : E} (hx : fderiv ℝ φ x ≠ 0) :
    ContinuousAt (absGaussCurvature φ) x := by
  have c1 : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := c1.continuous_fderiv (by simp)
  have c1' := c1.continuous
  have cb : Continuous (borderedHessian φ) := by
    refine continuous_matrix fun a b => ?_
    rcases a with _ | i <;> rcases b with _ | j <;> simp only [borderedHessian]
    · exact continuous_const
    · exact c1'.clm_apply continuous_const
    · exact c1'.clm_apply continuous_const
    · exact (c2.clm_apply continuous_const).clm_apply continuous_const
  unfold absGaussCurvature
  refine ContinuousAt.div (cb.matrix_det.abs).continuousAt (c1'.norm.pow _).continuousAt ?_
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)

theorem fin_meas {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hb : φ ⁻¹' {0} ⊆ Metric.closedBall 0 1) :
    IsCompact (φ ⁻¹' {0}) ∧ μH[3] (φ ⁻¹' {0}) < ⊤ := by
  have hc : IsCompact (φ ⁻¹' {0}) := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_singleton.preimage hφ.continuous) hb
  refine ⟨hc, hc.measure_lt_top_of_nhdsWithin fun x hx => ?_⟩
  have hx0 : φ x = 0 := hx
  have hs : HasStrictFDerivAt φ (fderiv ℝ φ x) x := hφ.contDiffAt.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ φ x).range = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
    intro h
    exact hreg x hx0 (ContinuousLinearMap.coe_injective h)
  obtain ⟨K, s, hs0, hL⟩ := (hs.to_implicitFunction hr).exists_lipschitzOnWith
  have hfr : Module.finrank ℝ (fderiv ℝ φ x).ker = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ φ x : E →ₗ[ℝ] ℝ)
    have h' : Module.finrank ℝ (LinearMap.range (fderiv ℝ φ x : E →ₗ[ℝ] ℝ)) = 1 := by
      have e : LinearMap.range (fderiv ℝ φ x : E →ₗ[ℝ] ℝ) = ⊤ := hr
      rw [e]; simp
    rw [h'] at h
    simp at h
    have : Module.finrank ℝ (LinearMap.ker (fderiv ℝ φ x : E →ₗ[ℝ] ℝ)) = 3 := by omega
    exact this
  let t : Set (fderiv ℝ φ x).ker := s ∩ Metric.ball 0 1
  have ht0 : t ∈ 𝓝 (0 : (fderiv ℝ φ x).ker) := Filter.inter_mem hs0 (Metric.ball_mem_nhds _ one_pos)
  have hm : μH[3] (hs.implicitFunction φ (fderiv ℝ φ x) hr (φ x) '' t) < ⊤ := by
    have h1 := (hL.mono (Set.inter_subset_left : t ⊆ s)).hausdorffMeasure_image_le (d := 3) (by norm_num)
    refine h1.trans_lt (ENNReal.mul_lt_top (by simp) ?_)
    have hfr' : (3 : ℝ) = (Module.finrank ℝ (fderiv ℝ φ x).ker : ℝ) := by rw [hfr]; norm_num
    rw [hfr']
    exact (measure_mono Set.inter_subset_right).trans_lt (Metric.isBounded_ball.measure_lt_top)
  refine ⟨_, ?_, hm⟩
  have hcont : ContinuousAt (fun y => (hs.implicitToOpenPartialHomeomorph φ (fderiv ℝ φ x) hr y).2) x :=
    ((hs.implicitToOpenPartialHomeomorph φ (fderiv ℝ φ x) hr).continuousAt
      (hs.mem_implicitToOpenPartialHomeomorph_source hr)).snd
  have h0 : (hs.implicitToOpenPartialHomeomorph φ (fderiv ℝ φ x) hr x).2 = 0 := by
    rw [hs.implicitToOpenPartialHomeomorph_self hr]
  have hev := hcont.preimage_mem_nhds (t := t) (by rw [h0]; exact ht0)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hev, mem_nhdsWithin_of_mem_nhds (hs.eq_implicitFunction hr),
    self_mem_nhdsWithin] with y hy1 hy2 hy3
  refine ⟨_, hy1, ?_⟩
  have hy0 : φ y = φ x := by rw [hx0]; exact hy3
  rw [← hy0]
  exact hy2

theorem det_lem (u : ℝ) (v : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (hv : v 3 = 1)
    (h1 : ∀ i, h i 3 = 0) (h2 : ∀ i, h 3 i = 0) (M : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ)
    (m1 : ∀ i j, M (some i) (some j) = 2 * (v i * v j) + 2 * u * h i j)
    (m2 : ∀ i, M (some i) none = 2 * u * v i) (m3 : ∀ i, M none (some i) = 2 * u * v i)
    (m4 : M none none = 0) :
    M.det = - ((2 * u) ^ 5 * (h 0 0 * (h 1 1 * h 2 2 - h 1 2 * h 2 1) - h 0 1 * (h 1 0 * h 2 2 - h 1 2 * h 2 0)
      + h 0 2 * (h 1 0 * h 2 1 - h 1 1 * h 2 0))) := by
  let e : Fin 5 ≃ Option (Fin 4) := finSuccEquiv 4
  rw [← Matrix.det_submatrix_equiv_self e M]
  have : M.submatrix e e = !![0, 2*u*v 0, 2*u*v 1, 2*u*v 2, 2*u;
      2*u*v 0, 2*(v 0*v 0)+2*u*h 0 0, 2*(v 0*v 1)+2*u*h 0 1, 2*(v 0*v 2)+2*u*h 0 2, 2*v 0;
      2*u*v 1, 2*(v 1*v 0)+2*u*h 1 0, 2*(v 1*v 1)+2*u*h 1 1, 2*(v 1*v 2)+2*u*h 1 2, 2*v 1;
      2*u*v 2, 2*(v 2*v 0)+2*u*h 2 0, 2*(v 2*v 1)+2*u*h 2 1, 2*(v 2*v 2)+2*u*h 2 2, 2*v 2;
      2*u, 2*v 0, 2*v 1, 2*v 2, 2] := by
    have e0 : e 0 = none := rfl
    have e1 : e 1 = some 0 := rfl
    have e2 : e 2 = some 1 := rfl
    have e3 : e 3 = some 2 := rfl
    have e4 : e 4 = some 3 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, e3, e4, m1, m2, m3, m4, hv, h1, h2]
  rw [this]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- curvature of `U² - c²` at a zero, when `∂₃U = 1`. -/
theorem curv_le {U : E → ℝ} (hU : ContDiff ℝ ∞ U) (c : ℝ) (hc : 0 < c) {x : E}
    (hx : U x ^ 2 = c ^ 2) (m : Fin 4 → E → ℝ)
    (hm : ∀ j y, fderiv ℝ U y (EuclideanSpace.single j 1) = m j y)
    (hm3 : ∀ y, m 3 y = 1) (h : Fin 4 → Fin 4 → ℝ)
    (hh : ∀ i j, fderiv ℝ (m j) x (EuclideanSpace.single i 1) = h i j) (h2 : ∀ j, h 3 j = 0) :
    absGaussCurvature (fun y => U y ^ 2 - c ^ 2) x ≤
      |h 0 0 * (h 1 1 * h 2 2 - h 1 2 * h 2 1) - h 0 1 * (h 1 0 * h 2 2 - h 1 2 * h 2 0)
      + h 0 2 * (h 1 0 * h 2 1 - h 1 1 * h 2 0)| := by
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  have hU1 : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  have hU1d : Differentiable ℝ (fderiv ℝ U) := hU1.differentiable (by simp)
  have f1 : fderiv ℝ (fun y => U y ^ 2 - c ^ 2) = fun y => (2 * U y) • fderiv ℝ U y := by
    funext y
    have := ((hUd y).hasFDerivAt.pow 2).sub_const (c ^ 2)
    rw [this.fderiv]; simp
  have hsec : ∀ i j, fderiv ℝ (fderiv ℝ U) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = h i j := by
    intro i j
    rw [← hh i j]
    have e : m j = fun y => fderiv ℝ U y (EuclideanSpace.single j 1) := funext fun y => (hm j y).symm
    rw [e, fderiv_clm_apply (hU1d x) (differentiableAt_const _)]
    simp
  have f2 : ∀ i j, fderiv ℝ (fderiv ℝ (fun y => U y ^ 2 - c ^ 2)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = 2 * (m i x * m j x) + 2 * U x * h i j := by
    intro i j
    rw [f1]
    have : HasFDerivAt (fun y => (2 * U y) • fderiv ℝ U y) _ x :=
      (((hUd x).hasFDerivAt.const_mul 2).smul (hU1d x).hasFDerivAt)
    rw [this.fderiv]
    simp [hm, hsec]
    ring
  have hd := det_lem (U x) (fun i => m i x) h (hm3 x) (by
      intro i; rw [← hh i 3, show m 3 = fun _ => (1 : ℝ) from funext hm3]; simp) h2
    (borderedHessian (fun y => U y ^ 2 - c ^ 2) x) (fun i j => f2 i j)
    (fun i => by simp [borderedHessian, f1, hm]) (fun i => by simp [borderedHessian, f1, hm]) rfl
  have hUc : |U x| = c := by
    rw [← abs_of_pos hc]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hx
  have hn : 2 * c ≤ ‖fderiv ℝ (fun y => U y ^ 2 - c ^ 2) x‖ := by
    have := (fderiv ℝ (fun y => U y ^ 2 - c ^ 2) x).le_opNorm (EuclideanSpace.single 3 1)
    rw [f1] at this ⊢
    simp [hm, hm3, abs_mul, hUc] at this
    simpa using this
  unfold absGaussCurvature
  rw [hd, abs_neg, abs_mul, abs_pow, abs_mul, hUc, abs_two]
  rw [div_le_iff₀ (pow_pos (by linarith) _), mul_comm]
  gcongr

noncomputable abbrev Pr (i : Fin 4) : E →L[ℝ] ℝ := EuclideanSpace.proj i
noncomputable abbrev e3 : E := EuclideanSpace.single 3 1

theorem hPr (i : Fin 4) (x : E) : HasFDerivAt (fun y : E => y i) (Pr i) x := (Pr i).hasFDerivAt

theorem prod3 {p q r : ℝ → ℝ} {p' q' r' : ℝ} {x : E} (hp : HasDerivAt p p' (x 0))
    (hq : HasDerivAt q q' (x 1)) (hr : HasDerivAt r r' (x 2)) :
    HasFDerivAt (fun y : E => p (y 0) * q (y 1) * r (y 2))
      ((p' * q (x 1) * r (x 2)) • Pr 0 + (p (x 0) * q' * r (x 2)) • Pr 1 + (p (x 0) * q (x 1) * r') • Pr 2) x := by
  have h := ((hp.comp_hasFDerivAt x (hPr 0 x)).mul (hq.comp_hasFDerivAt x (hPr 1 x))).mul
    (hr.comp_hasFDerivAt x (hPr 2 x))
  refine h.congr_fderiv ?_
  ext y
  simp
  ring

noncomputable def θ (t : ℝ) : ℝ := expNegInvGlue (t ^ 2 - 1 / 16)

theorem θ_smooth : ContDiff ℝ ∞ θ := by
  unfold θ
  exact expNegInvGlue.contDiff.comp (by fun_prop)

theorem θ_nonneg (t : ℝ) : 0 ≤ θ t := expNegInvGlue.nonneg _

theorem θ_zero {t : ℝ} (h : |t| ≤ 1 / 4) : θ t = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  have := sq_le_sq' (by linarith [(abs_le.1 h).1] : -(1 / 4) ≤ t) (abs_le.1 h).2
  linarith

theorem θ_deriv (t : ℝ) : ∃ d, HasDerivAt θ d t ∧ (d = 0 → θ t = 0) := by
  have h1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (t ^ 2 - 1 / 16)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h1
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1 / 16) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (1 / 16)
  refine ⟨_, h1.comp t h2, fun h0 => ?_⟩
  by_cases hs : t ^ 2 - 1 / 16 ≤ 0
  · exact expNegInvGlue.zero_of_nonpos hs
  · have : t ≠ 0 := by rintro rfl; norm_num at hs
    have h3 : (t ^ 2 - 1 / 16)⁻¹ ^ 2 ≠ 0 := by
      have : t ^ 2 - 1 / 16 ≠ 0 := fun h => hs h.le
      positivity
    rcases mul_eq_zero.1 h0 with h4 | h4
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 h3
      · exact h5
    · exact absurd (by linarith) this

theorem θ_big {t : ℝ} (h : 1 / 3 < |t|) : θ (1 / 3) ≤ θ t := by
  refine expNegInvGlue.monotone ?_
  have := sq_lt_sq' (by linarith [abs_nonneg t]) h
  rw [sq_abs] at this
  linarith

theorem θ_pos : 0 < θ (1 / 3) := expNegInvGlue.pos_of_pos (by norm_num)

noncomputable def Φ (c : ℝ) (F : E → ℝ) (x : E) : ℝ :=
  θ (x 0) + θ (x 1) + θ (x 2) + ((x 3 - F x) ^ 2 - c ^ 2)

def Q : Set E := {x | |x 0| ≤ 1 / 5 ∧ |x 1| ≤ 1 / 5 ∧ |x 2| ≤ 1 / 5}

theorem Q_closed : IsClosed Q := by
  have h : ∀ i : Fin 4, IsClosed {x : E | |x i| ≤ 1 / 5} := fun i =>
    isClosed_le (by fun_prop) continuous_const
  exact (h 0).inter ((h 1).inter (h 2))

structure Good (F : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  zero : ∀ x ∉ Q, F x = 0
  small : ∀ x, |F x| ≤ 1 / 10
  indep : ∀ (x : E) (t : ℝ), F (x + t • e3) = F x

theorem good_zero : Good (fun _ => 0) :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ => by norm_num, fun _ _ => rfl⟩

theorem Φ_smooth (c : ℝ) {F : E → ℝ} (hF : Good F) : ContDiff ℝ ∞ (Φ c F) := by
  have h := hF.smooth
  have hθ := θ_smooth
  have hi : ∀ i, ContDiff ℝ ∞ (fun y : E => y i) := fun i => (Pr i).contDiff
  unfold Φ
  exact (((hθ.comp (hi 0)).add (hθ.comp (hi 1))).add (hθ.comp (hi 2))).add
    ((((hi 3).sub h).pow 2).sub contDiff_const)

theorem near_core (c : ℝ) (F : E → ℝ) {x : E} (hx : x ∈ Q) :
    Φ c F =ᶠ[𝓝 x] fun y => (y 3 - F y) ^ 2 - c ^ 2 := by
  have ho : ∀ i : Fin 4, |x i| ≤ 1 / 5 → ∀ᶠ y : E in 𝓝 x, |y i| ≤ 1 / 4 := by
    intro i hi
    have : ContinuousAt (fun y : E => |y i|) x := by fun_prop
    filter_upwards [this.eventually_lt continuousAt_const (show |x i| < 1 / 4 by linarith)] with y hy
    exact hy.le
  filter_upwards [ho 0 hx.1, ho 1 hx.2.1, ho 2 hx.2.2] with y h0 h1 h2
  simp [Φ, θ_zero h0, θ_zero h1, θ_zero h2]

theorem near_out (c : ℝ) {F : E → ℝ} (hF : Good F) {x : E} (hx : x ∉ Q) :
    Φ c F =ᶠ[𝓝 x] Φ c (fun _ => 0) := by
  filter_upwards [Q_closed.isOpen_compl.mem_nhds hx] with y hy
  simp [Φ, hF.zero y hy]

theorem Φ_reg {c : ℝ} (hc : 0 < c) {F : E → ℝ} (hF : Good F) (x : E) (hx : Φ c F x = 0) :
    fderiv ℝ (Φ c F) x ≠ 0 := by
  intro h0
  by_cases hQ : x ∈ Q
  · have hn := near_core c F hQ
    rw [hn.fderiv_eq] at h0
    rw [hn.eq_of_nhds] at hx
    have hU : HasFDerivAt (fun y : E => y 3 - F y) (Pr 3 - fderiv ℝ F x) x :=
      (hPr 3 x).sub ((hF.smooth.differentiable (by simp)) x).hasFDerivAt
    have hU2 : HasFDerivAt (fun y : E => (y 3 - F y) ^ 2 - c ^ 2) _ x := (hU.pow 2).sub_const (c ^ 2)
    rw [hU2.fderiv] at h0
    have hF3 : fderiv ℝ F x e3 = 0 := by
      have hd : HasDerivAt (fun t : ℝ => F (x + t • e3)) (fderiv ℝ F x e3) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x + t • e3) e3 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e3).const_add x
        have h2 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e3) := by
          simpa using ((hF.smooth.differentiable (by simp)) x).hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have : (fun t : ℝ => F (x + t • e3)) = fun _ => F x := funext fun t => hF.indep x t
      rw [this] at hd
      exact hd.unique (hasDerivAt_const _ _)
    have := congrArg (fun L : E →L[ℝ] ℝ => L e3) h0
    simp [hF3] at this
    rw [this] at hx
    nlinarith
  · have hn := near_out c hF hQ
    rw [hn.fderiv_eq] at h0
    rw [hn.eq_of_nhds] at hx
    obtain ⟨d0, hd0, z0⟩ := θ_deriv (x 0)
    obtain ⟨d1, hd1, z1⟩ := θ_deriv (x 1)
    obtain ⟨d2, hd2, z2⟩ := θ_deriv (x 2)
    have h : HasFDerivAt (fun y : E => θ (y 0) + θ (y 1) + θ (y 2) + (y 3 ^ 2 - c ^ 2)) _ x :=
      (((hd0.comp_hasFDerivAt x (hPr 0 x)).add (hd1.comp_hasFDerivAt x (hPr 1 x))).add
        (hd2.comp_hasFDerivAt x (hPr 2 x))).add (((hPr 3 x).pow 2).sub_const (c ^ 2))
    have e : Φ c (fun _ => 0) = fun y : E => θ (y 0) + θ (y 1) + θ (y 2) + (y 3 ^ 2 - c ^ 2) := by
      funext y; simp [Φ]
    rw [e] at h0 hx
    rw [h.fderiv] at h0
    have k0 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h0
    have k1 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h0
    have k2 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single 2 1)) h0
    have k3 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single 3 1)) h0
    simp at k0 k1 k2 k3
    simp only [z0 k0, z1 k1, z2 k2, k3] at hx
    nlinarith

theorem Φ_ball {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hcθ : c ^ 2 < θ (1 / 3)) {F : E → ℝ} (hF : Good F) :
    Φ c F ⁻¹' {0} ⊆ Metric.closedBall 0 1 := by
  intro x hx
  have hx0 : Φ c F x = 0 := hx
  unfold Φ at hx0
  have n0 := θ_nonneg (x 0)
  have n1 := θ_nonneg (x 1)
  have n2 := θ_nonneg (x 2)
  have n3 := sq_nonneg (x 3 - F x)
  have b : ∀ t, θ t ≤ c ^ 2 → t ^ 2 ≤ 1 / 9 := by
    intro t ht
    by_contra hcon
    have : 1 / 3 < |t| := by
      by_contra h
      push Not at h
      apply hcon
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    linarith [θ_big this]
  have b0 := b (x 0) (by linarith)
  have b1 := b (x 1) (by linarith)
  have b2 := b (x 2) (by linarith)
  have b3 : |x 3 - F x| ≤ c := abs_le_of_sq_le_sq (by linarith) hc.le
  have b4 : (x 3) ^ 2 ≤ 1 / 4 := by
    have h1 := abs_le.1 b3
    have h2 := abs_le.1 (hF.small x)
    nlinarith
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨zero_le_one, ?_⟩
  simp only [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  simp
  linarith

theorem lip_shear {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    LipschitzWith (1 + L) (fun y : E => y + F y • e3) := by
  refine LipschitzWith.id.add (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_eq_norm, ← sub_smul, norm_smul]
  simpa [dist_eq_norm] using hF.dist_le_mul x y

theorem integral_bound {c : ℝ} {F : E → ℝ} (hF : Good F) {L : ℝ≥0} (hL : LipschitzWith L F) {κ : ℝ}
    (hκ : ∀ x ∈ Q, Φ c F x = 0 → absGaussCurvature (Φ c F) x ≤ κ) :
    ∫⁻ x in Φ c F ⁻¹' {0}, ENNReal.ofReal (absGaussCurvature (Φ c F) x) ∂μH[3] ≤
      (∫⁻ x in Φ c (fun _ => 0) ⁻¹' {0}, ENNReal.ofReal (absGaussCurvature (Φ c fun _ => 0) x) ∂μH[3])
      + ENNReal.ofReal κ * ((1 + L : ℝ≥0) ^ (3 : ℝ) * μH[3] (Φ c (fun _ => 0) ⁻¹' {0})) := by
  have hcl : IsClosed (Φ c F ⁻¹' {0}) := isClosed_singleton.preimage (Φ_smooth c hF).continuous
  have hcover : Φ c F ⁻¹' {0} ⊆ (Φ c F ⁻¹' {0} ∩ Qᶜ) ∪ (Φ c F ⁻¹' {0} ∩ Q) := by
    rw [← Set.inter_union_distrib_left]; simp
  refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · have hmA : MeasurableSet (Φ c F ⁻¹' {0} ∩ Qᶜ) := hcl.measurableSet.inter Q_closed.measurableSet.compl
    rw [setLIntegral_congr_fun (g := fun x => ENNReal.ofReal (absGaussCurvature (Φ c fun _ => 0) x)) hmA
      (fun x hx => by simp only [germ (near_out c hF hx.2)])]
    refine lintegral_mono_set ?_
    rintro x ⟨hx, hxQ⟩
    have := (near_out c hF hxQ).eq_of_nhds
    exact this.symm.trans hx
  · have hmB : MeasurableSet (Φ c F ⁻¹' {0} ∩ Q) := hcl.measurableSet.inter Q_closed.measurableSet
    refine (setLIntegral_mono' hmB (g := fun _ => ENNReal.ofReal κ) fun x hx =>
      ENNReal.ofReal_le_ofReal (hκ x hx.2 hx.1)).trans ?_
    rw [setLIntegral_const]
    refine mul_le_mul_right ?_ _
    refine (measure_mono ?_).trans ((lip_shear hL).hausdorffMeasure_image_le (d := 3) (by norm_num) _)
    rintro x ⟨hx, hxQ⟩
    have hFy : F (x + (-F x) • e3) = F x := hF.indep x _
    refine ⟨x + (-F x) • e3, ?_, ?_⟩
    · have hx0 : Φ c F x = 0 := hx
      change Φ c _ _ = 0
      refine Eq.trans ?_ hx0
      simp [Φ, sub_eq_add_neg]
    · simp only [hFy]
      simp

theorem base_finite {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hcθ : c ^ 2 < θ (1 / 3)) :
    μH[3] (Φ c (fun _ => 0) ⁻¹' {0}) < ⊤ ∧
    (∫⁻ x in Φ c (fun _ => 0) ⁻¹' {0}, ENNReal.ofReal (absGaussCurvature (Φ c fun _ => 0) x) ∂μH[3]) < ⊤ := by
  have hs := Φ_smooth c good_zero
  have hr := Φ_reg hc good_zero
  obtain ⟨hk, hm⟩ := fin_meas hs hr (Φ_ball hc hc4 hcθ good_zero)
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn (f := absGaussCurvature (Φ c fun _ => 0))
    (fun x hx => (cont_abs hs (hr x hx)).continuousWithinAt)
  refine (setLIntegral_mono' hk.measurableSet (g := fun _ => ENNReal.ofReal B) fun x hx =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm

theorem det_bound {K N : ℝ} (hN : 1 ≤ N) (h : Fin 4 → Fin 4 → ℝ) (h00 : |h 0 0| ≤ K * N)
    (h01 : |h 0 1| ≤ K) (h02 : |h 0 2| ≤ K) (h10 : |h 1 0| ≤ K) (h20 : |h 2 0| ≤ K)
    (h11 : |h 1 1| ≤ K / N) (h12 : |h 1 2| ≤ K / N) (h21 : |h 2 1| ≤ K / N) (h22 : |h 2 2| ≤ K / N) :
    |h 0 0 * (h 1 1 * h 2 2 - h 1 2 * h 2 1) - h 0 1 * (h 1 0 * h 2 2 - h 1 2 * h 2 0)
      + h 0 2 * (h 1 0 * h 2 1 - h 1 1 * h 2 0)| ≤ 6 * K ^ 3 / N := by
  have hN0 : 0 < N := by linarith
  have tri : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → A * B * C = K ^ 3 / N →
      |a * b * c| ≤ K ^ 3 / N := by
    intro a b c A B C ha hb hc e
    rw [abs_mul, abs_mul, ← e]
    have := (abs_nonneg a).trans ha
    have := (abs_nonneg b).trans hb
    gcongr
  have e1 : K * N * (K / N) * (K / N) = K ^ 3 / N := by field_simp
  have e2 : K * K * (K / N) = K ^ 3 / N := by ring
  have e3 : K * (K / N) * K = K ^ 3 / N := by ring
  have t1 := abs_le.1 (tri h00 h11 h22 e1)
  have t2 := abs_le.1 (tri h00 h12 h21 e1)
  have t3 := abs_le.1 (tri h01 h10 h22 e2)
  have t4 := abs_le.1 (tri h01 h12 h20 e3)
  have t5 := abs_le.1 (tri h02 h10 h21 e2)
  have t6 := abs_le.1 (tri h02 h11 h20 e3)
  have e : 6 * K ^ 3 / N = 6 * (K ^ 3 / N) := by ring
  rw [e, abs_le]
  constructor <;> nlinarith

/-- lower bound for the volume of the corrugated hypersurface. -/
theorem lower {c k : ℝ} (hk : 0 < k) {N : ℕ} (hN : 0 < N) {β g : ℝ → ℝ}
    (hβ : ∀ t, |t| ≤ 1 / 10 → β t = 1)
    (hg : ∀ t, |t| ≤ 1 / 10 → g t = k / N * Real.sin (20 * Real.pi * N * t))
    (hm : IsClosed (Φ c (fun x : E => g (x 0) * β (x 1) * β (x 2)) ⁻¹' {0})) :
    ENNReal.ofReal (2 * k / 25) ≤ μH[3] (Φ c (fun x : E => g (x 0) * β (x 1) * β (x 2)) ⁻¹' {0}) := by
  set M := Φ c (fun x : E => g (x 0) * β (x 1) * β (x 2)) ⁻¹' {0} with hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let P : ℕ → Set E := fun j => M ∩ {x | (j : ℝ) / (10 * N) ≤ x 0 ∧ x 0 < (j + 1 : ℝ) / (10 * N)}
  have hPm : ∀ j, MeasurableSet (P j) := by
    intro j
    refine hm.measurableSet.inter (MeasurableSet.inter ?_ ?_)
    · exact (isClosed_le continuous_const (by fun_prop : Continuous fun x : E => x 0)).measurableSet
    · exact (isOpen_lt (by fun_prop : Continuous fun x : E => x 0) continuous_const).measurableSet
  have hPd : Set.PairwiseDisjoint (↑(Finset.range N)) P := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    have a1 : (i : ℝ) < j + 1 := by
      have := h1.trans_lt h4
      exact (div_lt_div_iff_of_pos_right (by positivity)).1 this
    have a2 : (j : ℝ) < i + 1 := by
      have := h3.trans_lt h2
      exact (div_lt_div_iff_of_pos_right (by positivity)).1 this
    have b1 : i < j + 1 := by exact_mod_cast a1
    have b2 : j < i + 1 := by exact_mod_cast a2
    exact hij (by omega)
  have hsum : ∑ j ∈ Finset.range N, μH[3] (P j) ≤ μH[3] M := by
    rw [← measure_biUnion_finset hPd (fun j _ => hPm j)]
    exact measure_mono (Set.iUnion₂_subset fun j _ => Set.inter_subset_left)
  let q : E → (Fin 3 → ℝ) := fun x i => x i.succ
  have hq : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    have := PiLp.norm_apply_le (x - y) i.succ
    simpa [dist_eq_norm] using this
  have hP : ∀ j ∈ Finset.range N, ENNReal.ofReal (2 * k / (25 * N)) ≤ μH[3] (P j) := by
    intro j hj
    have hjN : j + 1 ≤ N := Finset.mem_range.1 hj
    have hjr : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    have h1 := hq.hausdorffMeasure_image_le (d := 3) (by norm_num) (P j)
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
    refine le_trans ?_ h1
    have hv : (μH[3] : Measure (Fin 3 → ℝ)) = volume := by
      have := hausdorffMeasure_pi_real (ι := Fin 3)
      simpa using this
    rw [hv]
    have hsub : Set.Icc (![-(1/10), -(1/10), c - k / N] : Fin 3 → ℝ) ![1/10, 1/10, c + k / N] ⊆ q '' P j := by
      rintro z ⟨hz1, hz2⟩
      have l0 := hz1 0
      have l1 := hz1 1
      have l2 := hz1 2
      have u0 := hz2 0
      have u1 := hz2 1
      have u2 := hz2 2
      simp at l0 l1 l2 u0 u1 u2
      have hkN : 0 < k / N := by positivity
      obtain ⟨v, hv⟩ : ∃ v, v = (z 2 - c) / (k / N) := ⟨_, rfl⟩
      have hv1 : -1 ≤ v := by rw [hv, le_div_iff₀ hkN]; linarith
      have hv2 : v ≤ 1 := by rw [hv, div_le_iff₀ hkN]; linarith
      have hvz : k / N * v = z 2 - c := by rw [hv]; field_simp
      obtain ⟨s, hs0, hs1, hs⟩ : ∃ s, 2 * Real.pi * j ≤ s ∧ s < 2 * Real.pi * (j + 1) ∧ Real.sin s = v := by
        have p := Real.pi_pos
        have a1 := Real.neg_pi_div_two_le_arcsin v
        have a2 := Real.arcsin_le_pi_div_two v
        have a3 := Real.sin_arcsin hv1 hv2
        rcases le_or_gt 0 (Real.arcsin v) with h | h
        · refine ⟨Real.arcsin v + j * (2 * Real.pi), by linarith, by linarith, ?_⟩
          rw [Real.sin_add_nat_mul_two_pi, a3]
        · refine ⟨Real.arcsin v + (j + 1 : ℕ) * (2 * Real.pi), ?_, ?_, ?_⟩
          · push_cast; linarith
          · push_cast; linarith
          · rw [Real.sin_add_nat_mul_two_pi, a3]
      obtain ⟨t, ht⟩ : ∃ t, t = s / (20 * Real.pi * N) := ⟨_, rfl⟩
      have hD : 0 < 20 * Real.pi * N := by have := Real.pi_pos; positivity
      have hst : 20 * Real.pi * N * t = s := by rw [ht]; field_simp
      have t0 : (j : ℝ) / (10 * N) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * Real.pi * j ≤ 2 * Real.pi * (t * (10 * N)) := by linarith
        exact le_of_mul_le_mul_left this (by have := Real.pi_pos; positivity)
      have t1 : t < (j + 1 : ℝ) / (10 * N) := by
        rw [lt_div_iff₀ (by positivity)]
        have : 2 * Real.pi * (t * (10 * N)) < 2 * Real.pi * (j + 1) := by linarith
        exact lt_of_mul_lt_mul_left this (by have := Real.pi_pos; positivity)
      have t2 : t ≤ 1 / 10 := by
        refine t1.le.trans ?_
        rw [div_le_iff₀ (by positivity)]; linarith
      have t3 : 0 ≤ t := le_trans (by positivity) t0
      have tb : |t| ≤ 1 / 10 := abs_le.2 ⟨by linarith, t2⟩
      have z0 : |z 0| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
      have z1 : |z 1| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨WithLp.toLp 2 ![t, z 0, z 1, z 2], ⟨?_, ?_⟩, ?_⟩
      · change Φ c _ _ = 0
        simp [Φ, hβ _ z0, hβ _ z1, hg _ tb, hst, hs, hvz, θ_zero (tb.trans (by norm_num)),
          θ_zero (z0.trans (by norm_num)), θ_zero (z1.trans (by norm_num))]
      · exact ⟨by simpa using t0, by simpa using t1⟩
      · ext i; fin_cases i <;> simp [q]
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [Real.volume_Icc_pi]
    simp [Fin.prod_univ_succ]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
    ring
  refine le_trans ?_ ((Finset.sum_le_sum hP).trans hsum)
  rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [nsmul_eq_mul]; field_simp

theorem corr_good {g β : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hβ : ContDiff ℝ ∞ β)
    (hg0 : ∀ t, 1 / 5 < |t| → g t = 0) (hβ0 : ∀ t, 1 / 5 < |t| → β t = 0)
    (hs : ∀ x : E, |g (x 0) * β (x 1) * β (x 2)| ≤ 1 / 10) :
    Good (fun x : E => g (x 0) * β (x 1) * β (x 2)) := by
  have hi : ∀ i, ContDiff ℝ ∞ (fun y : E => y i) := fun i => (Pr i).contDiff
  refine ⟨((hg.comp (hi 0)).mul (hβ.comp (hi 1))).mul (hβ.comp (hi 2)), fun x hx => ?_, hs, fun x t => ?_⟩
  · by_cases h0 : |x 0| ≤ 1 / 5
    · by_cases h1 : |x 1| ≤ 1 / 5
      · by_cases h2 : |x 2| ≤ 1 / 5
        · exact absurd ⟨h0, h1, h2⟩ hx
        · rw [hβ0 _ (not_le.1 h2), mul_zero]
      · rw [hβ0 _ (not_le.1 h1), mul_zero, zero_mul]
    · rw [hg0 _ (not_le.1 h0), zero_mul, zero_mul]
  · simp

theorem corr_curv {c : ℝ} (hc : 0 < c) {g g1 g2 β b1 b2 : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg' : ∀ t, HasDerivAt g1 (g2 t) t) (hβ : ∀ t, HasDerivAt β (b1 t) t) (hβ' : ∀ t, HasDerivAt b1 (b2 t) t)
    (hgs : ContDiff ℝ ∞ g) (hβs : ContDiff ℝ ∞ β)
    {L B N : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hN : 1 ≤ N) (lg : ∀ t, |g t| ≤ L / N) (lg1 : ∀ t, |g1 t| ≤ L)
    (lg2 : ∀ t, |g2 t| ≤ L * N) (lβ : ∀ t, |β t| ≤ B) (lb1 : ∀ t, |b1 t| ≤ B) (lb2 : ∀ t, |b2 t| ≤ B)
    (x : E) (hx : x ∈ Q) (hx0 : Φ c (fun x : E => g (x 0) * β (x 1) * β (x 2)) x = 0) :
    absGaussCurvature (Φ c (fun x : E => g (x 0) * β (x 1) * β (x 2))) x ≤ 6 * (L * B * B) ^ 3 / N := by
  have hN0 : 0 < N := by linarith
  rw [germ (near_core c _ hx)]
  have hU : ContDiff ℝ ∞ (fun y : E => y 3 - g (y 0) * β (y 1) * β (y 2)) := by
    have hi : ∀ i, ContDiff ℝ ∞ (fun y : E => y i) := fun i => (Pr i).contDiff
    exact (hi 3).sub (((hgs.comp (hi 0)).mul (hβs.comp (hi 1))).mul (hβs.comp (hi 2)))
  have hUx : (x 3 - g (x 0) * β (x 1) * β (x 2)) ^ 2 = c ^ 2 := by
    have h := (near_core c (fun x : E => g (x 0) * β (x 1) * β (x 2)) hx).eq_of_nhds
    rw [hx0] at h
    linarith
  let m : Fin 4 → E → ℝ := ![fun y => -(g1 (y 0) * β (y 1) * β (y 2)), fun y => -(g (y 0) * b1 (y 1) * β (y 2)),
    fun y => -(g (y 0) * β (y 1) * b1 (y 2)), fun _ => 1]
  let h : Fin 4 → Fin 4 → ℝ := !![-(g2 (x 0) * β (x 1) * β (x 2)), -(g1 (x 0) * b1 (x 1) * β (x 2)), -(g1 (x 0) * β (x 1) * b1 (x 2)), 0;
    -(g1 (x 0) * b1 (x 1) * β (x 2)), -(g (x 0) * b2 (x 1) * β (x 2)), -(g (x 0) * b1 (x 1) * b1 (x 2)), 0;
    -(g1 (x 0) * β (x 1) * b1 (x 2)), -(g (x 0) * b1 (x 1) * b1 (x 2)), -(g (x 0) * β (x 1) * b2 (x 2)), 0;
    0, 0, 0, 0]
  have hm : ∀ j y, fderiv ℝ (fun y : E => y 3 - g (y 0) * β (y 1) * β (y 2)) y (EuclideanSpace.single j 1) = m j y := by
    intro j y
    have : HasFDerivAt (fun y : E => y 3 - g (y 0) * β (y 1) * β (y 2)) _ y := (hPr 3 y).sub (prod3 (hg (y 0)) (hβ (y 1)) (hβ (y 2)))
    rw [this.fderiv]
    fin_cases j <;> simp [m]
  have hh : ∀ i j, fderiv ℝ (m j) x (EuclideanSpace.single i 1) = h i j := by
    intro i j
    fin_cases j
    · have : HasFDerivAt (m 0) _ x := (prod3 (hg' (x 0)) (hβ (x 1)) (hβ (x 2))).neg
      change fderiv ℝ (m 0) x _ = _
      rw [this.fderiv]
      fin_cases i <;> simp [h]
    · have : HasFDerivAt (m 1) _ x := (prod3 (hg (x 0)) (hβ' (x 1)) (hβ (x 2))).neg
      change fderiv ℝ (m 1) x _ = _
      rw [this.fderiv]
      fin_cases i <;> simp [h]
    · have : HasFDerivAt (m 2) _ x := (prod3 (hg (x 0)) (hβ (x 1)) (hβ' (x 2))).neg
      change fderiv ℝ (m 2) x _ = _
      rw [this.fderiv]
      fin_cases i <;> simp [h]
    · have : HasFDerivAt (m 3) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const (1 : ℝ) x
      change fderiv ℝ (m 3) x _ = _
      rw [this.fderiv]
      fin_cases i <;> simp [h]
  have h3 : ∀ j, h 3 j = 0 := by intro j; fin_cases j <;> simp [h]
  have hc1 := curv_le (U := fun y : E => y 3 - g (y 0) * β (y 1) * β (y 2)) hU c hc hUx m hm (fun _ => rfl) h hh h3
  refine hc1.trans ?_
  have tri : ∀ {a b d A : ℝ}, |a| ≤ A → |b| ≤ B → |d| ≤ B → |-(a * b * d)| ≤ A * B * B := by
    intro a b d A ha hb hd
    rw [abs_neg, abs_mul, abs_mul]
    have := (abs_nonneg a).trans ha
    gcongr
  have eN : L * N * B * B = L * B * B * N := by ring
  have eD : L / N * B * B = L * B * B / N := by ring
  refine det_bound hN h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← eN]; exact tri (lg2 _) (lβ _) (lβ _)
  · exact tri (lg1 _) (lb1 _) (lβ _)
  · exact tri (lg1 _) (lβ _) (lb1 _)
  · exact tri (lg1 _) (lb1 _) (lβ _)
  · exact tri (lg1 _) (lβ _) (lb1 _)
  · rw [← eD]; exact tri (lg _) (lb2 _) (lβ _)
  · rw [← eD]; exact tri (lg _) (lb1 _) (lb1 _)
  · rw [← eD]; exact tri (lg _) (lb1 _) (lb1 _)
  · rw [← eD]; exact tri (lg _) (lβ _) (lb2 _)

theorem corr_lip {g g1 β b1 : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t) (hβ : ∀ t, HasDerivAt β (b1 t) t)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (lg : ∀ t, |g t| ≤ L) (lg1 : ∀ t, |g1 t| ≤ L)
    (lβ : ∀ t, |β t| ≤ B) (lb1 : ∀ t, |b1 t| ≤ B) :
    LipschitzWith (3 * (L * B * B)).toNNReal (fun x : E => g (x 0) * β (x 1) * β (x 2)) := by
  have hd : ∀ y, HasFDerivAt (fun x : E => g (x 0) * β (x 1) * β (x 2)) _ y :=
    fun y => prod3 (hg (y 0)) (hβ (y 1)) (hβ (y 2))
  refine lipschitzWith_of_nnnorm_fderiv_le (fun y => (hd y).differentiableAt) fun y => ?_
  rw [(hd y).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
  have hP : ∀ i, ‖Pr i‖ ≤ 1 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simpa using PiLp.norm_apply_le z i
  have tri : ∀ {a b d A : ℝ} (i : Fin 4), |a| ≤ A → |b| ≤ B → |d| ≤ B → ‖(a * b * d) • Pr i‖ ≤ A * B * B := by
    intro a b d A i ha hb hd
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
    have := (abs_nonneg a).trans ha
    calc _ ≤ A * B * B * 1 := by gcongr; exact hP i
      _ = _ := mul_one _
  have t0 := tri 0 (lg1 (y 0)) (lβ (y 1)) (lβ (y 2))
  have t1 := tri 1 (lg (y 0)) (lb1 (y 1)) (lβ (y 2))
  have t2 := tri 2 (lg (y 0)) (lβ (y 1)) (lb1 (y 2))
  refine (norm_add₃_le).trans ?_
  linarith

theorem bump : ∃ (β b1 b2 : ℝ → ℝ) (B : ℝ), 1 ≤ B ∧ ContDiff ℝ ∞ β ∧ (∀ t, HasDerivAt β (b1 t) t) ∧
    (∀ t, HasDerivAt b1 (b2 t) t) ∧ (∀ t, |β t| ≤ B) ∧ (∀ t, |b1 t| ≤ B) ∧ (∀ t, |b2 t| ≤ B) ∧
    (∀ t, |t| ≤ 1 / 10 → β t = 1) ∧ (∀ t, 1 / 5 < |t| → β t = 0) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1).2
  have k0 : HasCompactSupport (f : ℝ → ℝ) := f.hasCompactSupport
  obtain ⟨B0, h0⟩ := hf.continuous.bounded_above_of_compact_support k0
  obtain ⟨B1, h1⟩ := hf1.continuous.bounded_above_of_compact_support k0.deriv
  obtain ⟨B2, h2⟩ := hf2.continuous.bounded_above_of_compact_support k0.deriv.deriv
  refine ⟨f, deriv f, deriv (deriv f), max 1 (max B0 (max B1 B2)), le_max_left _ _, hf,
    fun t => (hf.differentiable (by simp) t).hasDerivAt, fun t => (hf1.differentiable (by simp) t).hasDerivAt,
    fun t => (h0 t).trans (by simp), fun t => (h1 t).trans (by simp), fun t => (h2 t).trans (by simp), ?_, ?_⟩
  · intro t ht
    refine f.one_of_mem_closedBall ?_
    simpa [f] using ht
  · intro t ht
    refine f.zero_of_le_dist ?_
    simpa [f] using ht.le

theorem final : ¬ (type_of% @OMA.S_mo_503862.main) := by
  intro hmain
  obtain ⟨β, b1, b2, B, hB1, hβs, hβ, hβ', lβ, lb1, lb2, hone, hzero⟩ := bump
  obtain ⟨c, hc, hc4, hcθ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ c ^ 2 < θ (1 / 3) := by
    have h1 := θ_pos
    refine ⟨min (1 / 4) (θ (1 / 3)), lt_min (by norm_num) h1, min_le_left _ _, ?_⟩
    have a1 := min_le_left (1 / 4) (θ (1 / 3))
    have a2 := min_le_right (1 / 4) (θ (1 / 3))
    have a3 : 0 < min (1 / 4) (θ (1 / 3)) := lt_min (by norm_num) h1
    nlinarith
  obtain ⟨hm0, hC0⟩ := base_finite hc hc4 hcθ
  set m0 := μH[3] (Φ c (fun _ => 0) ⁻¹' {0}) with hm0d
  set C0 := ∫⁻ x in Φ c (fun _ => 0) ⁻¹' {0}, ENNReal.ofReal (absGaussCurvature (Φ c fun _ => 0) x) ∂μH[3] with hC0d
  obtain ⟨A, hA, hbd⟩ := hmain 4 (C0 + 1) (ENNReal.add_lt_top.2 ⟨hC0, ENNReal.one_lt_top⟩)
  have h43 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  rw [h43] at hbd
  -- parameters
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 25 * (A.toReal + 1) := ⟨_, rfl⟩
  have hk0 : 0 < k := by have := ENNReal.toReal_nonneg (a := A); rw [hk]; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 5000 * B * k := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = L * B * B := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (((1 + (3 * D).toNNReal : ℝ≥0) : ℝ≥0∞) ^ (3 : ℝ) * m0).toReal := ⟨_, rfl⟩
  have hRtop : ((1 + (3 * D).toNNReal : ℝ≥0) : ℝ≥0∞) ^ (3 : ℝ) * m0 < ⊤ :=
    ENNReal.mul_lt_top (by simp) hm0
  have hR0 : 0 ≤ R := by rw [hR]; exact ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + 10 * D + 6 * D ^ 3 * R)
  have hNr : (1 : ℝ) ≤ N := by have : 0 ≤ 6 * D ^ 3 * R := by positivity
                               linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNn : 0 < N := by exact_mod_cast hN0
  -- the corrugation
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 20 * Real.pi * N := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; have := Real.pi_pos; positivity
  have hwN : w ≤ 64 * N * (1 : ℝ) := by
    rw [hw]; have := Real.pi_lt_d2; nlinarith
  let g : ℝ → ℝ := fun t => β t * (k / N * Real.sin (w * t))
  let g1 : ℝ → ℝ := fun t => b1 t * (k / N * Real.sin (w * t)) + β t * (k / N * (Real.cos (w * t) * w))
  let g2 : ℝ → ℝ := fun t => (b2 t * (k / N * Real.sin (w * t)) + b1 t * (k / N * (Real.cos (w * t) * w))) +
    (b1 t * (k / N * (Real.cos (w * t) * w)) + β t * (k / N * (-Real.sin (w * t) * w * w)))
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => w * t) w t := fun t => by
    simpa using (hasDerivAt_id t).const_mul w
  have hsin : ∀ t, HasDerivAt (fun t => k / N * Real.sin (w * t)) (k / N * (Real.cos (w * t) * w)) t :=
    fun t => ((hlin t).sin).const_mul _
  have hcos : ∀ t, HasDerivAt (fun t => k / N * (Real.cos (w * t) * w)) (k / N * (-Real.sin (w * t) * w * w)) t :=
    fun t => (((hlin t).cos).mul_const w).const_mul _
  have hg : ∀ t, HasDerivAt g (g1 t) t := fun t => (hβ t).mul (hsin t)
  have hg' : ∀ t, HasDerivAt g1 (g2 t) t := fun t => ((hβ' t).mul (hsin t)).add ((hβ t).mul (hcos t))
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => w * t) := contDiff_const.mul contDiff_id
    have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (w * t)) := Real.contDiff_sin.comp h1
    have h3 : ContDiff ℝ ∞ (fun t : ℝ => k / N * Real.sin (w * t)) := contDiff_const.mul h2
    exact hβs.mul h3
  have hkN : 0 < k / N := by positivity
  have s0 : ∀ t, |k / N * Real.sin (w * t)| ≤ k / N := fun t => by
    rw [abs_mul, abs_of_pos hkN]; exact mul_le_of_le_one_right hkN.le (Real.abs_sin_le_one _)
  have hw' : k / N * w ≤ 64 * k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]; nlinarith
  have s1 : ∀ t, |k / N * (Real.cos (w * t) * w)| ≤ 64 * k := fun t => by
    rw [abs_mul, abs_mul, abs_of_pos hkN, abs_of_pos hw0]
    refine le_trans ?_ hw'
    gcongr
    exact mul_le_of_le_one_left hw0.le (Real.abs_cos_le_one _)
  have s2 : ∀ t, |k / N * (-Real.sin (w * t) * w * w)| ≤ 4096 * k * N := fun t => by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hkN, abs_of_pos hw0]
    calc k / N * (|Real.sin (w * t)| * w * w) ≤ k / N * (1 * w * w) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (k / N * w) * w := by ring
      _ ≤ (64 * k) * (64 * N * 1) := by gcongr
      _ = _ := by ring
  have mulb : ∀ {a b X : ℝ}, |a| ≤ B → |b| ≤ X → |a * b| ≤ B * X := by
    intro a b X ha hb
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hB0.le
  have hkNk : k / N ≤ k := div_le_self hk0.le hNr
  have hBk : 0 < B * k := by positivity
  have lg : ∀ t, |g t| ≤ L / N := fun t => by
    refine (mulb (lβ t) (s0 t)).trans ?_
    rw [hL, ← mul_div_assoc]
    gcongr
    nlinarith
  have lg1 : ∀ t, |g1 t| ≤ L := fun t => by
    refine (abs_add_le _ _).trans ((add_le_add (mulb (lb1 t) (s0 t)) (mulb (lβ t) (s1 t))).trans ?_)
    rw [hL]
    have : B * (k / N) ≤ B * k := by gcongr
    nlinarith
  have lg2 : ∀ t, |g2 t| ≤ L * N := fun t => by
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (mulb (lb2 t) (s0 t)) (mulb (lb1 t) (s1 t))))
      ((abs_add_le _ _).trans (add_le_add (mulb (lb1 t) (s1 t)) (mulb (lβ t) (s2 t))))).trans ?_)
    rw [hL]
    have h1 : B * (k / N) ≤ B * k := by gcongr
    have h2 : B * k ≤ B * k * N := le_mul_of_one_le_right hBk.le hNr
    nlinarith
  have hLN : L / N ≤ L := div_le_self hL0.le hNr
  have lg' : ∀ t, |g t| ≤ L := fun t => (lg t).trans hLN
  have hsmall : ∀ x : E, |g (x 0) * β (x 1) * β (x 2)| ≤ 1 / 10 := by
    intro x
    rw [abs_mul, abs_mul]
    have hLN0 : 0 ≤ L / N := by positivity
    calc _ ≤ L / N * B * B := by gcongr; exacts [lg _, lβ _, lβ _]
      _ = D / N := by rw [hD]; ring
      _ ≤ 1 / 10 := by
        rw [div_le_iff₀ hN0]
        have : 0 ≤ 6 * D ^ 3 * R := by positivity
        linarith
  have hG : Good (fun x : E => g (x 0) * β (x 1) * β (x 2)) :=
    corr_good hgs hβs (fun t ht => by simp [g, hzero t ht]) hzero hsmall
  have hLip := corr_lip hg hβ hL0.le hB0.le lg' lg1 lβ lb1
  rw [← hD] at hLip
  have hint := integral_bound (c := c) hG hLip (κ := 6 * D ^ 3 / N) (by
    intro x hx hx0
    rw [hD]
    exact corr_curv hc hg hg' hβ hβ' hgs hβs hL0.le hB0.le hNr lg lg1 lg2 lβ lb1 lb2 x hx hx0)
  have hle : ENNReal.ofReal (6 * D ^ 3 / N) * (((1 + (3 * D).toNNReal : ℝ≥0) : ℝ≥0∞) ^ (3 : ℝ) * m0) ≤ 1 := by
    rw [← ENNReal.ofReal_toReal hRtop.ne, ← hR, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_one hN0]
    linarith
  have hup := hbd _ (Φ_smooth c hG) (Φ_reg hc hG) (Φ_ball hc hc4 hcθ hG)
    (hint.trans (add_le_add le_rfl (by simpa using hle)))
  have hlow := lower (c := c) hk0 hNn (β := β) (g := g) hone (fun t ht => by simp [g, hone t ht, hw])
    (isClosed_singleton.preimage (Φ_smooth c hG).continuous)
  have := hlow.trans hup
  rw [← ENNReal.ofReal_toReal hA.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hk] at this
  linarith [ENNReal.toReal_nonneg (a := A)]

end OMA.Aux503862

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503862.main) := OMA.Aux503862.final
