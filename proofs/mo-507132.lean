import OMAStatements.S_mo_507132
import Mathlib

/-!
A disproof. Transverse double points of a sphere in a four-manifold are stable under small
changes, so a continuous map with one such point is not a uniform limit of injective maps.
This has nothing to do with the homotopy class of the map. We use the four-dimensional torus as a
target. It is a closed smooth manifold with nontrivial fundamental group, and every map of the
sphere into it satisfies the hypothesis on the second homotopy group, because that group vanishes.
The map sends a cap around the north pole to a disc in the first two coordinates and a cap around
the south pole to a disc in the last two coordinates. If a map is close to it and injective, the
difference of its lifts over the two caps is a map from a ball of dimension four that is close to
the identity and has no zero. That contradicts the theorem that a ball does not retract to its
boundary, which is proved here from scratch by comparing volumes.
-/

namespace OMA.mo_507132_proof

/-! ## No retraction of a ball onto its boundary sphere

The proof compares volumes. For a smooth map `s` into the unit sphere that is radial near the
boundary, the maps `x + t (s x - x)` are bijections of the ball for small `t`, so the integral of
their Jacobian determinant is the volume of the ball. This integral is a polynomial in `t`, and at
`t = 1` the determinant vanishes identically. -/

namespace NoRetract

open MeasureTheory Metric Set Filter Topology Polynomial
open scoped ContDiff NNReal RealInnerProductSpace

section interpolation

theorem lag (N : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c t : Fin (N + 1) → ℝ,
    (∀ i, 0 ≤ t i ∧ t i ≤ ε) ∧
    ∀ P : ℝ[X], P.natDegree ≤ N → P.eval 1 = ∑ i, c i * P.eval (t i) := by
  classical
  let v : Fin (N + 1) → ℝ := fun i => ε * ((i : ℕ) : ℝ) / ((N : ℝ) + 1)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinj : Function.Injective v := by
    intro i j h
    have h1 : ε * ((i : ℕ) : ℝ) / ((N : ℝ) + 1) = ε * ((j : ℕ) : ℝ) / ((N : ℝ) + 1) := h
    have h2 : ε * ((i : ℕ) : ℝ) = ε * ((j : ℕ) : ℝ) := by
      have h3 := congrArg (fun z => z * ((N : ℝ) + 1)) h1
      simpa only [div_mul_cancel₀ _ hN.ne'] using h3
    have h4 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_left_cancel₀ hε.ne' h2
    exact Fin.ext (Nat.cast_injective h4)
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval 1, v, fun i => ⟨?_, ?_⟩, fun P hP => ?_⟩
  · have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg hε.le this) hN.le
  · have h5 : ((i : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    show ε * ((i : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ ε
    rw [div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  · have hd : P.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP)
    have h := congrArg (fun p : ℝ[X] => p.eval 1)
      (Lagrange.eq_interpolate (s := Finset.univ) (v := v) (f := P) hinj.injOn hd)
    rw [Lagrange.interpolate_apply] at h
    refine h.trans ?_
    show Polynomial.eval 1 (∑ i, C (P.eval (v i)) * Lagrange.basis Finset.univ v i) = _
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_poly (A : E →L[ℝ] E) : ∃ P : ℝ[X], P.natDegree ≤ Module.finrank ℝ E ∧
    ∀ t : ℝ, P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  let M₀ := LinearMap.toMatrix b b (LinearMap.id : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + M₀.map C), ?_, fun t => ?_⟩
  · have h := natDegree_det_X_add_C_le M M₀
    rwa [Fintype.card_fin] at h
  · have h1 : Polynomial.eval t (Matrix.det ((X : ℝ[X]) • M.map C + M₀.map C)) =
        Matrix.det (t • M + M₀) := by
      have h2 := RingHom.map_det (Polynomial.evalRingHom t) ((X : ℝ[X]) • M.map C + M₀.map C)
      refine h2.trans (congrArg Matrix.det ?_)
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
      exact mul_comm _ _
    have h3 : t • M + M₀ = LinearMap.toMatrix b b (t • (A : E →ₗ[ℝ] E) + LinearMap.id) := by
      rw [map_add, map_smul]
    rw [h1, h3, LinearMap.det_toMatrix]
    show _ = LinearMap.det ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E)
    refine congrArg LinearMap.det ?_
    ext x
    simp [add_comm]

theorem det_pos (A : E →L[ℝ] E) (t : ℝ) (ht : 0 ≤ t) (h : t * ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  by_contra hc
  obtain ⟨P, -, hP⟩ := det_poly A
  have h0 : P.eval 0 = 1 := by
    rw [hP, zero_smul, add_zero]
    show LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  have h1 : (0 : ℝ) ∈ Icc (P.eval t) (P.eval 0) := by
    refine ⟨?_, by rw [h0]; exact zero_le_one⟩
    rw [hP]
    exact not_lt.mp hc
  obtain ⟨τ, hτ, hz⟩ := intermediate_value_Icc' ht P.continuous.continuousOn h1
  have hz' : LinearMap.det ((ContinuousLinearMap.id ℝ E + τ • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
    rw [← hz]; exact (hP τ).symm
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero hz'
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hk.ne'
  have h2 : x + τ • A x = 0 := LinearMap.mem_ker.mp hx
  have h3 : ‖x‖ ≤ τ * ‖A‖ * ‖x‖ := by
    have h4 : x = -(τ • A x) := eq_neg_of_add_eq_zero_left h2
    calc ‖x‖ = ‖-(τ • A x)‖ := congrArg norm h4
      _ = τ * ‖A x‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ.1]
      _ ≤ τ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) hτ.1
      _ = τ * ‖A‖ * ‖x‖ := by ring
  have h5 : τ * ‖A‖ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)) h
  have h6 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  nlinarith

end interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bijection part: for small times the ball is mapped onto itself. -/
theorem image_ball (k s : E → E) (K : ℝ≥0) (hK : LipschitzWith K k) (β : E → ℝ)
    (hβ : ∀ x, 0 ≤ β x ∧ β x ≤ 1) (hk : ∀ x, k x = β x • (s x - x))
    (hs1 : ∀ x, ‖s x‖ = 1) (hs2 : ∀ x : E, 1 ≤ ‖x‖ → s x = ‖x‖⁻¹ • x)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) (htK : t * K < 1) :
    InjOn (fun x => x + t • k x) (closedBall (0 : E) 1) ∧
      (fun x => x + t • k x) '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
  have hu : ∀ x, 0 ≤ t * β x ∧ t * β x < 1 := fun x =>
    ⟨mul_nonneg ht (hβ x).1, lt_of_le_of_lt (mul_le_of_le_one_right ht (hβ x).2) ht1⟩
  have hform : ∀ x, x + t • k x = (1 - t * β x) • x + (t * β x) • s x := fun x => by
    rw [hk, smul_smul, smul_sub, sub_smul, one_smul]; abel
  have hin : ∀ x : E, ‖x‖ ≤ 1 → ‖x + t • k x‖ ≤ 1 := fun x hx => by
    rw [hform]
    calc ‖(1 - t * β x) • x + (t * β x) • s x‖ ≤ ‖(1 - t * β x) • x‖ + ‖(t * β x) • s x‖ :=
          norm_add_le _ _
      _ = (1 - t * β x) * ‖x‖ + t * β x := by
          rw [norm_smul, norm_smul, hs1, mul_one, Real.norm_of_nonneg (hu x).1,
            Real.norm_of_nonneg (by linarith [(hu x).2])]
      _ ≤ 1 := by nlinarith [(hu x).1, (hu x).2]
  have hout : ∀ x : E, 1 < ‖x‖ → 1 < ‖x + t • k x‖ := fun x hx => by
    have h0 : 0 < ‖x‖ := by linarith
    have e : x + t • k x = ((1 - t * β x) + t * β x * ‖x‖⁻¹) • x := by
      rw [hform, hs2 x hx.le, smul_smul, ← add_smul]
    have hp : 0 ≤ (1 - t * β x) + t * β x * ‖x‖⁻¹ :=
      add_nonneg (by linarith [(hu x).2]) (mul_nonneg (hu x).1 (inv_nonneg.mpr h0.le))
    rw [e, norm_smul, Real.norm_of_nonneg hp, add_mul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
    nlinarith [(hu x).1, (hu x).2]
  refine ⟨fun x _ y _ hxy => ?_, Subset.antisymm ?_ ?_⟩
  · have hxy' : x + t • k x = y + t • k y := hxy
    have h1 : x - y = t • (k y - k x) := by
      rw [smul_sub]
      calc x - y = (x + t • k x) - t • k x - y := by abel
        _ = t • k y - t • k x := by rw [hxy']; abel
    have h2 : ‖x - y‖ ≤ t * K * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖k y - k x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht]
        _ ≤ t * (K * ‖y - x‖) := mul_le_mul_of_nonneg_left (hK.norm_sub_le y x) ht
        _ = t * K * ‖x - y‖ := by rw [norm_sub_rev, mul_assoc]
    have h3 : ‖x - y‖ = 0 := by
      by_contra h4
      have h5 : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h4)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hin x (mem_closedBall_zero_iff.mp hx))
  · intro y hy
    -- solve by the contraction principle
    have hc : ContractingWith (Real.toNNReal t * K) (fun x => y - t • k x) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal t ht, NNReal.coe_one]
        exact htK
      · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal t ht]
        have h1 : y - t • k a - (y - t • k b) = t • (k b - k a) := by rw [smul_sub]; abel
        rw [h1, norm_smul, Real.norm_of_nonneg ht, mul_assoc, norm_sub_rev a b]
        exact mul_le_mul_of_nonneg_left (hK.norm_sub_le b a) ht
    let x := ContractingWith.fixedPoint _ hc
    have hx : y - t • k x = x := hc.fixedPoint_isFixedPt
    have hx' : x + t • k x = y := by
      calc x + t • k x = (y - t • k x) + t • k x := by rw [hx]
        _ = y := by abel
    refine ⟨x, ?_, hx'⟩
    by_contra hn
    have h1 : 1 < ‖x‖ := by
      rw [mem_closedBall_zero_iff] at hn; exact not_le.mp hn
    have h2 := hout x h1
    rw [hx'] at h2
    exact absurd (mem_closedBall_zero_iff.mp hy) (not_le.mpr h2)

/-- A smooth map into the sphere cannot be radial outside of the ball. -/
theorem smooth_case (s : E → E) (hs : ContDiff ℝ ∞ s) (hs1 : ∀ x, ‖s x‖ = 1)
    (hs2 : ∀ x : E, 1 ≤ ‖x‖ → s x = ‖x‖⁻¹ • x) : False := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let β : ContDiffBump (0 : E) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let k : E → E := fun x => β x • (s x - x)
  have hk : ContDiff ℝ ∞ k := β.contDiff.smul (hs.sub contDiff_id)
  have hkc : HasCompactSupport k := HasCompactSupport.smul_right β.hasCompactSupport
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hkc hk (by simp)
  have hkd : ∀ x, HasFDerivAt k (fderiv ℝ k x) x := fun x =>
    ((hk.differentiable (by simp)) x).hasFDerivAt
  have hcont : Continuous (fderiv ℝ k) := hk.continuous_fderiv (by simp)
  let ε : ℝ := 1 / ((K : ℝ) + 2)
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hε : 0 < ε := by positivity
  have hε2 : ε * ((K : ℝ) + 2) = 1 := by
    show 1 / ((K : ℝ) + 2) * ((K : ℝ) + 2) = 1
    exact one_div_mul_cancel (by positivity)
  have hint : ∀ t : ℝ, Continuous fun x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det :=
    fun t => ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (hcont.const_smul t))
  have hvol : ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      ∫ x in closedBall (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det ∂μ =
        μ.real (closedBall (0 : E) 1) := by
    intro t ht hte
    have htK : t * K < 1 := by nlinarith
    have ht1 : t < 1 := by nlinarith
    obtain ⟨h1, h2⟩ := image_ball k s K hK β (fun x => ⟨β.nonneg, β.le_one⟩) (fun x => rfl)
      hs1 hs2 t ht ht1 htK
    have h3 : ∀ x ∈ closedBall (0 : E) 1, HasFDerivWithinAt (fun x => x + t • k x)
        (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x) (closedBall (0 : E) 1) x := fun x _ =>
      ((hasFDerivAt_id x).add ((hkd x).const_smul t)).hasFDerivWithinAt
    have h4 := integral_image_eq_integral_abs_det_fderiv_smul μ
      (measurableSet_closedBall (x := (0 : E)) (ε := 1)) h3 h1 (fun _ => (1 : ℝ))
    rw [h2, setIntegral_const, smul_eq_mul, mul_one] at h4
    rw [h4]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    have h5 : 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det := by
      refine det_pos _ t ht (lt_of_le_of_lt ?_ htK)
      exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hK) ht
    show (ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det =
      |(ContinuousLinearMap.id ℝ E + t • fderiv ℝ k x).det| • (1 : ℝ)
    rw [abs_of_pos h5, smul_eq_mul, mul_one]
  -- at time one the determinant vanishes
  have hone : ∀ x ∈ closedBall (0 : E) 1,
      (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ k x).det = 0 := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hx' : x ∈ ball (0 : E) (3 / 2) := by
      rw [mem_ball_zero_iff]; linarith
    have h1 : HasFDerivAt s (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ k x) x := by
      refine ((hasFDerivAt_id x).add ((hkd x).const_smul (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [β.eventuallyEq_one_of_mem_ball hx'] with y hy
      have hy' : β y = 1 := hy
      show s y = y + (1 : ℝ) • (β y • (s y - y))
      rw [hy', one_smul, one_smul]; abel
    by_contra hd
    generalize (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ k x) = L at h1 hd
    have h2 : HasFDerivAt (fun y => ‖s y‖ ^ 2) (2 • (innerSL ℝ (s x)).comp L) x := h1.norm_sq
    have h3 : HasFDerivAt (fun y => ‖s y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
      have : (fun y => ‖s y‖ ^ 2) = fun _ => (1 : ℝ) := by
        funext y; rw [hs1, one_pow]
      rw [this]; exact hasFDerivAt_const _ _
    have h4 := h2.unique h3
    have hd' : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := hd
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero (L : E →ₗ[ℝ] E) hd').surjective (s x)
    have hv' : L v = s x := hv
    have h5 : (2 • (innerSL ℝ (s x)).comp L) v = 0 := by rw [h4]; rfl
    have h6 : (2 • (innerSL ℝ (s x)).comp L) v = 2 * ⟪s x, L v⟫ := by
      simp [two_mul, two_smul]
    rw [h6, hv', real_inner_self_eq_norm_sq, hs1] at h5
    norm_num at h5
  obtain ⟨c, τ, hτ, hP⟩ := lag (Module.finrank ℝ E) ε hε
  have hpt : ∀ x ∈ closedBall (0 : E) 1,
      ∑ i, c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det = 0 := by
    intro x hx
    obtain ⟨P, hPd, hPe⟩ := det_poly (fderiv ℝ k x)
    have h := hP P hPd
    rw [hPe, hone x hx] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [hPe]
  have hsum : ∑ i, c i = 1 := by
    have h := hP 1 (by rw [natDegree_one]; exact Nat.zero_le _)
    simp only [eval_one, mul_one] at h
    exact h.symm
  have hI : ∫ x in closedBall (0 : E) 1,
      ∑ i, c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det ∂μ =
        μ.real (closedBall (0 : E) 1) := by
    rw [integral_finsetSum _ fun i _ => ?_]
    · calc ∑ i, ∫ x in closedBall (0 : E) 1,
            c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det ∂μ
          = ∑ i, c i * μ.real (closedBall (0 : E) 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_const_mul, hvol (τ i) (hτ i).1 (hτ i).2]
        _ = μ.real (closedBall (0 : E) 1) := by rw [← Finset.sum_mul, hsum, one_mul]
    · exact ((hint (τ i)).const_mul (c i)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) 1)
  have hZ : ∫ x in closedBall (0 : E) 1,
      ∑ i, c i * (ContinuousLinearMap.id ℝ E + τ i • fderiv ℝ k x).det ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (0 : ℝ)) hpt]
    simp
  have hpos : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ (0 : E) one_pos).ne'
      (isCompact_closedBall (0 : E) 1).measure_ne_top
  rw [hZ] at hI
  exact hpos.ne hI

/-- There is no continuous map from the closed ball to the unit sphere fixing the sphere. -/
theorem no_retraction (r : E → E) (hr : ContinuousOn r (closedBall (0 : E) 1))
    (h1 : ∀ x : E, ‖x‖ ≤ 1 → ‖r x‖ = 1) (h2 : ∀ x : E, ‖x‖ = 1 → r x = x) : False := by
  -- the radial projection to the ball
  let P : E → E := fun x => (max 1 ‖x‖)⁻¹ • x
  have hmax : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hPc : Continuous P :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hmax x).ne').smul continuous_id
  have hPn : ∀ x, ‖P x‖ ≤ 1 := fun x => by
    show ‖(max 1 ‖x‖)⁻¹ • x‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hmax x).le, inv_mul_le_iff₀ (hmax x), mul_one]
    exact le_max_right _ _
  let R : E → E := fun x => r (P ((2 : ℝ) • x))
  have hRc : Continuous R := by
    refine hr.comp_continuous (hPc.comp (continuous_const_smul (2 : ℝ))) fun x => ?_
    exact mem_closedBall_zero_iff.mpr (hPn _)
  have hR1 : ∀ x, ‖R x‖ = 1 := fun x => h1 _ (hPn _)
  have hR2 : ∀ x : E, 1 / 2 ≤ ‖x‖ → R x = ‖x‖⁻¹ • x := fun x hx => by
    have hx0 : 0 < ‖x‖ := by linarith
    have hn : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have e : P ((2 : ℝ) • x) = ‖x‖⁻¹ • x := by
      show (max 1 ‖(2 : ℝ) • x‖)⁻¹ • (2 : ℝ) • x = ‖x‖⁻¹ • x
      rw [hn, max_eq_right (by linarith), smul_smul]
      congr 1
      field_simp
    show r (P ((2 : ℝ) • x)) = _
    rw [e]
    refine h2 _ ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  -- a smooth approximation on the unit ball
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : ContDiffBump (0 : E) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  have hfc : Continuous fun x => ψ x • R x := ψ.continuous.smul hRc
  have hfs : HasCompactSupport fun x => ψ x • R x :=
    HasCompactSupport.smul_right ψ.hasCompactSupport
  obtain ⟨p, hp, hpd⟩ := (hfs.uniformContinuous_of_continuous hfc).exists_contDiff_dist_le
    (ε := 1 / 2) (by norm_num)
  have hpR : ∀ x : E, ‖x‖ ≤ 1 → ‖p x - R x‖ < 1 / 2 := fun x hx => by
    have h := hpd x
    have hψ : ψ x = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
    rw [dist_eq_norm, hψ, one_smul] at h
    exact h
  let Q : E → E := fun x => χ x • p x + (1 - χ x) • (‖x‖⁻¹ • x)
  have hχ0 : ∀ x : E, 3 / 4 ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have hQ2 : ∀ x : E, 3 / 4 ≤ ‖x‖ → Q x = ‖x‖⁻¹ • x := fun x hx => by
    show χ x • p x + (1 - χ x) • (‖x‖⁻¹ • x) = _
    rw [hχ0 x hx, zero_smul, zero_add, sub_zero, one_smul]
  have hQ0 : ∀ x, Q x ≠ 0 := by
    intro x h0
    rcases le_or_gt (3 / 4) ‖x‖ with hx | hx
    · rw [hQ2 x hx] at h0
      have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; norm_num at hx
      rcases smul_eq_zero.mp h0 with h | h
      · exact hx0 (norm_eq_zero.mp (inv_eq_zero.mp h))
      · exact hx0 h
    · have hle : ‖x‖ ≤ 1 := by linarith
      have hc : (1 - χ x) • (‖x‖⁻¹ • x) = (1 - χ x) • R x := by
        rcases le_or_gt (1 / 2) ‖x‖ with hy | hy
        · rw [hR2 x hy]
        · have : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
            show ‖x‖ ≤ 5 / 8
            linarith))
          rw [this, sub_self, zero_smul, zero_smul]
      have h3 : R x = -(χ x • (p x - R x)) := by
        have h4 : χ x • p x + (1 - χ x) • R x = 0 := by rw [← hc]; exact h0
        rw [smul_sub]
        rw [sub_smul, one_smul] at h4
        calc R x = (χ x • p x + (R x - χ x • R x)) - (χ x • p x - χ x • R x) := by abel
          _ = -(χ x • p x - χ x • R x) := by rw [h4, zero_sub]
      have h5 : ‖R x‖ ≤ 1 / 2 := by
        rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg χ.nonneg]
        have h6 : χ x ≤ 1 := χ.le_one
        have h7 : 0 ≤ χ x := χ.nonneg
        nlinarith [hpR x hle, norm_nonneg (p x - R x)]
      rw [hR1] at h5
      norm_num at h5
  have hQs : ContDiff ℝ ∞ Q := by
    refine (χ.contDiff.smul hp).add (contDiff_iff_contDiffAt.mpr fun x => ?_)
    by_cases hx : x = 0
    · have hx' : x ∈ ball (0 : E) (5 / 8) := by rw [hx]; exact mem_ball_self (by norm_num)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hx'] with y hy
      have hy' : χ y = 1 := hy
      show (1 - χ y) • (‖y‖⁻¹ • y) = 0
      rw [hy', sub_self, zero_smul]
    · have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖⁻¹) x :=
        (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
      exact (contDiffAt_const.sub χ.contDiffAt).smul (hn.smul contDiffAt_id)
  -- normalise
  refine smooth_case (fun x => ‖Q x‖⁻¹ • Q x) ?_ ?_ ?_
  · exact ((hQs.norm ℝ hQ0).inv fun x => norm_ne_zero_iff.mpr (hQ0 x)).smul hQs
  · intro x
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hQ0 x))]
  · intro x hx
    have hx0 : ‖x‖ ≠ 0 := by linarith
    have hq := hQ2 x (by linarith)
    have hn : ‖Q x‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
    show ‖Q x‖⁻¹ • Q x = _
    rw [hn, inv_one, one_smul, hq]

end NoRetract

/-! ## The target: the four-dimensional torus -/

open MeasureTheory Metric Set Filter Topology unitInterval
open scoped ContDiff Manifold

universe u

abbrev C := AddCircle (1 : ℝ)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The torus, lifted to an arbitrary universe. -/
abbrev T4 := ULift.{u} (Fin 4 → C)
abbrev S2 := ↥(Metric.sphere (0 : E3) 1)

instance fact01 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem cov : IsCoveringMap ((↑) : ℝ → C) := AddCircle.isCoveringMap_coe (1 : ℝ)

theorem coe_surj (a : C) : ∃ x : ℝ, (x : C) = a := QuotientAddGroup.mk_surjective a

theorem coe_int (n : ℤ) : (((n : ℤ) : ℝ) : C) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩

theorem coe_eq {x y : ℝ} (h : (x : C) = (y : C)) : ∃ n : ℤ, x - y = n := by
  have h1 : ((x - y : ℝ) : C) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  exact ⟨n, by rw [← hn]; simp⟩

theorem cont_coord (i : Fin 4) : Continuous fun x : E4 => x i :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous

theorem cont_coord3 (i : Fin 3) : Continuous fun x : E3 => x i :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous

/-- The quotient map. -/
def Q (x : E4) : T4.{u} := ⟨fun i => ((x i : ℝ) : C)⟩

theorem Q_cont : Continuous Q.{u} :=
  continuous_uliftUp.comp (continuous_pi fun i => cov.continuous.comp (cont_coord i))

theorem Q_surj : Function.Surjective Q.{u} := by
  intro m
  choose c hc using fun i => coe_surj (m.down i)
  refine ⟨WithLp.toLp 2 c, ?_⟩
  apply ULift.ext
  funext i
  exact hc i

/-- Charts are local inverses of the quotient map. -/
def IsChart (e : OpenPartialHomeomorph T4.{u} E4) : Prop := ∀ y ∈ e.target, e.symm y = Q y

theorem exists_chart (m : T4.{u}) :
    ∃ e : OpenPartialHomeomorph T4.{u} E4, m ∈ e.source ∧ IsChart e := by
  choose c hc using fun i => coe_surj (m.down i)
  choose e hce he using fun i => (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) (c i)
  let E1 : OpenPartialHomeomorph (Fin 4 → C) (Fin 4 → ℝ) :=
    OpenPartialHomeomorph.pi fun i => (e i).symm
  let H1 : T4.{u} ≃ₜ (Fin 4 → C) := Homeomorph.ulift
  let H2 : (Fin 4 → ℝ) ≃ₜ E4 := (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm
  let full : OpenPartialHomeomorph T4.{u} E4 :=
    (H1.toOpenPartialHomeomorph.trans E1).trans H2.toOpenPartialHomeomorph
  refine ⟨full, ?_, ?_⟩
  · have h1 : ∀ i, m.down i ∈ (e i).target := fun i => by
      have h2 := (e i).map_source (hce i)
      rw [← he i, hc i] at h2
      exact h2
    refine ⟨⟨Set.mem_univ _, ?_⟩, Set.mem_univ _⟩
    intro i _
    exact h1 i
  · intro y _
    apply ULift.ext
    funext i
    show (e i) (y i) = ((y i : ℝ) : C)
    rw [← he i]

noncomputable instance chartedT4 : ChartedSpace E4 T4.{u} where
  atlas := {e | IsChart e}
  chartAt m := (exists_chart m).choose
  mem_chart_source m := (exists_chart m).choose_spec.1
  chart_mem_atlas m := (exists_chart m).choose_spec.2

theorem coord_le (v : E4) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

theorem transition (e e' : OpenPartialHomeomorph T4.{u} E4) (he : IsChart e) (he' : IsChart e')
    (y : E4) (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) :
    ∀ᶠ z in 𝓝 y, e' (e.symm z) = z + (e' (e.symm y) - y) := by
  have c1 : ContinuousAt e.symm y := e.continuousAt_symm hy
  have c2 : ContinuousAt (fun z => e' (e.symm z)) y :=
    ContinuousAt.comp (f := e.symm) (g := e') (e'.continuousAt hy') c1
  have c3 : ContinuousAt (fun z => (e' (e.symm z) - z) - (e' (e.symm y) - y)) y :=
    (c2.sub continuousAt_id).sub continuousAt_const
  have key : ∀ z ∈ e.target, e.symm z ∈ e'.source → Q.{u} (e' (e.symm z)) = Q z := by
    intro z hz hz'
    rw [← he' _ (e'.map_source hz'), e'.left_inv hz', he z hz]
  have key2 : ∀ z ∈ e.target, e.symm z ∈ e'.source → ∀ i,
      ∃ n : ℤ, (e' (e.symm z)) i - z i = n := by
    intro z hz hz' i
    have h := congrFun (congrArg ULift.down (key z hz hz')) i
    exact coe_eq h
  have h1 : ∀ᶠ z in 𝓝 y, z ∈ e.target := e.open_target.mem_nhds hy
  have h2 : ∀ᶠ z in 𝓝 y, e.symm z ∈ e'.source := c1.preimage_mem_nhds (e'.open_source.mem_nhds hy')
  have h3 : ∀ᶠ z in 𝓝 y, ‖(e' (e.symm z) - z) - (e' (e.symm y) - y)‖ < 1 := by
    have h0 : ‖(e' (e.symm y) - y) - (e' (e.symm y) - y)‖ < 1 := by
      rw [sub_self, norm_zero]; exact one_pos
    exact c3.norm.eventually (gt_mem_nhds h0)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  ext i
  obtain ⟨n, hn⟩ := key2 z hz1 hz2 i
  obtain ⟨k, hk⟩ := key2 y hy hy' i
  have h5 := coord_le ((e' (e.symm z) - z) - (e' (e.symm y) - y)) i
  have h6 : ((e' (e.symm z) - z) - (e' (e.symm y) - y)) i = (n : ℝ) - k := by
    rw [← hn, ← hk]; rfl
  rw [h6] at h5
  have h7 : |(n : ℝ) - k| < 1 := lt_of_le_of_lt h5 hz3
  have h8 : |n - k| < 1 := by
    have : ((|n - k| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact h7
    exact Int.cast_lt.mp this
  have h9 : n = k := by
    have := Int.abs_lt_one_iff.mp h8
    omega
  show (e' (e.symm z)) i = z i + ((e' (e.symm y)) i - y i)
  rw [hk, ← h9, ← hn]; ring

theorem manifoldT4 : IsManifold (𝓡 4) ∞ T4.{u} := by
  refine isManifold_of_contDiffOn (𝓡 4) ∞ T4.{u} fun e e' he he' => ?_
  intro y hy
  have hy1 : y ∈ e.target := hy.1.1
  have hy2 : e.symm y ∈ e'.source := hy.1.2
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiffAt ℝ ∞ (fun z : E4 => z + (e' (e.symm y) - y)) y :=
    contDiffAt_id.add contDiffAt_const
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [transition e e' he he' y hy1 hy2] with z hz
  exact hz

theorem pathT4 : PathConnectedSpace T4.{u} := Q_surj.pathConnectedSpace Q_cont

/-! ## Homotopy groups of the torus -/

/-- The first coordinate. -/
def pr : C(T4.{u}, C) := ⟨fun m => m.down 0, (continuous_apply 0).comp continuous_uliftDown⟩

theorem pi1 (b : T4.{u}) : Nontrivial (FundamentalGroup T4.{u} b) := by
  obtain ⟨c, hc⟩ := coe_surj (b.down 0)
  let γ : Path b b :=
    { toFun := fun t => ⟨fun i => b.down i + (((if i = 0 then (t : ℝ) else 0 : ℝ)) : C)⟩
      continuous_toFun := by
        refine continuous_uliftUp.comp (continuous_pi fun i => ?_)
        refine continuous_const.add (cov.continuous.comp ?_)
        by_cases h : i = 0
        · simp only [h, if_true]; exact continuous_subtype_val
        · simp only [h, if_false]; exact continuous_const
      source' := by
        apply ULift.ext
        funext i
        show b.down i + (((if i = 0 then ((0 : I) : ℝ) else 0 : ℝ)) : C) = b.down i
        have : (if i = 0 then ((0 : I) : ℝ) else 0 : ℝ) = 0 := by split_ifs <;> simp
        rw [this]
        simp
      target' := by
        apply ULift.ext
        funext i
        show b.down i + (((if i = 0 then ((1 : I) : ℝ) else 0 : ℝ)) : C) = b.down i
        by_cases h : i = 0
        · rw [if_pos h]
          have : (((1 : I) : ℝ) : C) = 0 := by
            have h1 := coe_int 1
            simpa using h1
          rw [this, add_zero]
        · rw [if_neg h]
          simp }
  refine ⟨⟨Path.Homotopic.Quotient.mk γ, Path.Homotopic.Quotient.mk (Path.refl b), fun h => ?_⟩⟩
  have h1 : Path.Homotopic γ (Path.refl b) := Path.Homotopic.Quotient.eq.mp h
  obtain ⟨F⟩ := h1
  have h2 : ((pr.{u}).comp (γ : C(I, T4.{u}))).HomotopicRel
      ((pr.{u}).comp ((Path.refl b : Path b b) : C(I, T4.{u}))) {0, 1} := ⟨F.compContinuousMap _⟩
  have e0 : ((pr.{u}).comp (γ : C(I, T4.{u}))) 0 = (c : C) := by
    rw [hc]
    exact congrArg (fun m : T4.{u} => m.down 0) γ.source
  have e1 : ((pr.{u}).comp ((Path.refl b : Path b b) : C(I, T4.{u}))) 0 = (c : C) := hc.symm
  have h3 := cov.liftPath_apply_one_eq_of_homotopicRel h2 c e0 e1
  let Γ₀ : C(I, ℝ) := ⟨fun t => c + (t : ℝ), continuous_const.add continuous_subtype_val⟩
  let Γ₁ : C(I, ℝ) := ContinuousMap.const I c
  have g0 : Γ₀ = cov.liftPath _ c e0 := by
    refine (cov.eq_liftPath_iff' e0).mpr ⟨?_, ?_⟩
    · funext t
      show ((c + (t : ℝ) : ℝ) : C) = b.down 0 + (((if (0 : Fin 4) = 0 then (t : ℝ) else 0 : ℝ)) : C)
      rw [if_pos rfl, AddCircle.coe_add, hc]
    · show c + ((0 : I) : ℝ) = c
      simp
  have g1 : Γ₁ = cov.liftPath _ c e1 := by
    refine (cov.eq_liftPath_iff' e1).mpr ⟨?_, rfl⟩
    funext t
    exact hc
  rw [← g0, ← g1] at h3
  have h4 : c + ((1 : I) : ℝ) = c := h3
  simp at h4

theorem bd_cases (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) :
    (y 0 = 0 ∨ y 0 = 1) ∨ (y 1 = 0 ∨ y 1 = 1) := by
  obtain ⟨j, hj⟩ := hy
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj

/-- Two entries as a point of the square. -/
def sq (p : I × I) : Fin 2 → I := fun j => if j = 0 then p.1 else p.2

theorem sq_cont : Continuous sq := by
  refine continuous_pi fun j => ?_
  by_cases h : j = 0
  · simp only [sq, h, if_true]; exact continuous_fst
  · simp only [sq, h, if_false]; exact continuous_snd

theorem sq_eta (y : Fin 2 → I) : sq (y 0, y 1) = y := by
  funext j
  fin_cases j
  · rfl
  · rfl

theorem lift_loop (b : C) (q : C(Fin 2 → I, C)) (hq : ∀ y ∈ Cube.boundary (Fin 2), q y = b)
    (c : ℝ) (hc : (c : C) = b) : ∃ Φ : C(I × I, ℝ), (∀ p, ((Φ p : ℝ) : C) = q (sq p)) ∧
      ∀ y ∈ Cube.boundary (Fin 2), Φ (y 0, y 1) = c := by
  let H : C(I × I, C) := q.comp ⟨sq, sq_cont⟩
  have b0 : ∀ s : I, sq (0, s) ∈ Cube.boundary (Fin 2) := fun s => ⟨0, Or.inl rfl⟩
  have b1 : ∀ s : I, sq (1, s) ∈ Cube.boundary (Fin 2) := fun s => ⟨0, Or.inr rfl⟩
  have b2 : ∀ t : I, sq (t, 0) ∈ Cube.boundary (Fin 2) := fun t => ⟨1, Or.inl rfl⟩
  have b3 : ∀ t : I, sq (t, 1) ∈ Cube.boundary (Fin 2) := fun t => ⟨1, Or.inr rfl⟩
  have h0 : ∀ a : I, H (0, a) = ((ContinuousMap.const I c a : ℝ) : C) := fun a =>
    (hq _ (b0 a)).trans hc.symm
  let Φ : C(I × I, ℝ) := cov.liftHomotopy H (ContinuousMap.const I c) h0
  have hΦ : ∀ p, ((Φ p : ℝ) : C) = q (sq p) := fun p =>
    congrFun (cov.liftHomotopy_lifts H (ContinuousMap.const I c) h0) p
  have hz : ∀ a : I, Φ (0, a) = c := fun a =>
    cov.liftHomotopy_zero H (ContinuousMap.const I c) h0 a
  have edge : ∀ s : I, (∀ t : I, sq (t, s) ∈ Cube.boundary (Fin 2)) → ∀ t, Φ (t, s) = c := by
    intro s hs t
    have hcont : Continuous fun t : I => Φ (t, s) :=
      Φ.continuous.comp (continuous_id.prodMk continuous_const)
    have := cov.const_of_comp hcont (fun a a' => by
      show ((Φ (a, s) : ℝ) : C) = ((Φ (a', s) : ℝ) : C)
      rw [hΦ, hΦ, hq _ (hs a), hq _ (hs a')]) t 0
    exact this.trans (hz s)
  have last : ∀ s : I, Φ (1, s) = c := by
    intro s
    have hcont : Continuous fun s : I => Φ (1, s) :=
      Φ.continuous.comp (continuous_const.prodMk continuous_id)
    have := cov.const_of_comp hcont (fun a a' => by
      show ((Φ (1, a) : ℝ) : C) = ((Φ (1, a') : ℝ) : C)
      rw [hΦ, hΦ, hq _ (b1 a), hq _ (b1 a')]) s 0
    exact this.trans (edge 0 b2 1)
  refine ⟨Φ, hΦ, fun y hy => ?_⟩
  rcases bd_cases y hy with (h | h) | (h | h)
  · rw [h]; exact hz _
  · rw [h]; exact last _
  · rw [h]; exact edge 0 b2 _
  · rw [h]; exact edge 1 b3 _

theorem pi2 (b : T4.{u}) (q : GenLoop (Fin 2) T4.{u} b) :
    GenLoop.Homotopic (GenLoop.const : GenLoop (Fin 2) T4.{u} b) q := by
  choose c hc using fun i => coe_surj (b.down i)
  have hqb : ∀ i, ∀ y ∈ Cube.boundary (Fin 2), (q.1 y).down i = b.down i := fun i y hy =>
    congrFun (congrArg ULift.down (q.2 y hy)) i
  choose Φ hΦ hb using fun i => lift_loop (b.down i)
    ⟨fun y => (q.1 y).down i,
      (continuous_apply i).comp (continuous_uliftDown.comp q.1.continuous)⟩ (hqb i) (c i) (hc i)
  let K : I × (Fin 2 → I) → T4.{u} := fun p =>
    ⟨fun i => (((1 - (p.1 : ℝ)) * c i + (p.1 : ℝ) * Φ i (p.2 0, p.2 1) : ℝ) : C)⟩
  have hK : Continuous K := by
    refine continuous_uliftUp.comp (continuous_pi fun i => cov.continuous.comp ?_)
    have h1 : Continuous fun p : I × (Fin 2 → I) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × (Fin 2 → I) => Φ i (p.2 0, p.2 1) :=
      (Φ i).continuous.comp (((continuous_apply 0).comp continuous_snd).prodMk
        ((continuous_apply 1).comp continuous_snd))
    exact ((continuous_const.sub h1).mul continuous_const).add (h1.mul h2)
  have k0 : ∀ y, K (0, y) = b := by
    intro y
    apply ULift.ext
    funext i
    show (((1 - ((0 : I) : ℝ)) * c i + ((0 : I) : ℝ) * Φ i (y 0, y 1) : ℝ) : C) = b.down i
    rw [← hc i]
    congr 1
    simp
  have k1 : ∀ y, K (1, y) = q.1 y := by
    intro y
    apply ULift.ext
    funext i
    show (((1 - ((1 : I) : ℝ)) * c i + ((1 : I) : ℝ) * Φ i (y 0, y 1) : ℝ) : C) = (q.1 y).down i
    have h1 : (1 - ((1 : I) : ℝ)) * c i + ((1 : I) : ℝ) * Φ i (y 0, y 1) = Φ i (y 0, y 1) := by
      simp
    rw [h1, hΦ i, sq_eta]
    rfl
  have kb : ∀ t, ∀ y ∈ Cube.boundary (Fin 2), K (t, y) = b := by
    intro t y hy
    apply ULift.ext
    funext i
    show (((1 - (t : ℝ)) * c i + (t : ℝ) * Φ i (y 0, y 1) : ℝ) : C) = b.down i
    rw [hb i y hy, ← hc i]
    congr 1
    ring
  exact ⟨{ toFun := K
           continuous_toFun := hK
           map_zero_left := k0
           map_one_left := k1
           prop' := fun t y hy => kb t y hy }⟩

/-! ## The sphere with one double point -/

/-- A cutoff. -/
noncomputable def tau (z : ℝ) : ℝ := min 1 (2 * max z 0)

theorem tau_cont : Continuous tau :=
  continuous_const.min (continuous_const.mul (continuous_id.max continuous_const))

theorem tau_one {z : ℝ} (h : 1 / 2 ≤ z) : tau z = 1 := by
  unfold tau
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem tau_zero {z : ℝ} (h : z ≤ 0) : tau z = 0 := by
  unfold tau
  rw [max_eq_right h, mul_zero, min_eq_right zero_le_one]

/-- The map to Euclidean four-space. -/
noncomputable def F (x : E3) : Fin 4 → ℝ :=
  ![tau (x 2) * x 0 / (1 + |x 2|), tau (x 2) * x 1 / (1 + |x 2|),
    tau (-x 2) * x 0 / (1 + |x 2|), tau (-x 2) * x 1 / (1 + |x 2|)]

theorem F_cont (i : Fin 4) : Continuous fun x : E3 => F x i := by
  have h0 := cont_coord3 0
  have h1 := cont_coord3 1
  have h2 := cont_coord3 2
  have hd : ∀ x : E3, 1 + |x 2| ≠ 0 := fun x => by positivity
  have hc : Continuous fun x : E3 => 1 + |x 2| := continuous_const.add h2.abs
  have t1 : Continuous fun x : E3 => tau (x 2) := tau_cont.comp h2
  have t2 : Continuous fun x : E3 => tau (-x 2) := tau_cont.comp h2.neg
  fin_cases i
  · exact (t1.mul h0).div hc hd
  · exact (t1.mul h1).div hc hd
  · exact (t2.mul h0).div hc hd
  · exact (t2.mul h1).div hc hd

/-- The map to the torus. -/
noncomputable def f : C(S2, T4.{u}) :=
  ⟨fun x => ⟨fun i => ((F x.1 i : ℝ) : C)⟩, continuous_uliftUp.comp
    (continuous_pi fun i => cov.continuous.comp ((F_cont i).comp continuous_subtype_val))⟩

/-- Inverse stereographic coordinates around the poles. -/
noncomputable def pt (a b s : ℝ) : E3 :=
  WithLp.toLp 2 ![2 * a / (1 + a ^ 2 + b ^ 2), 2 * b / (1 + a ^ 2 + b ^ 2),
    s * ((1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2))]

theorem pt_mem (a b s : ℝ) (hs : s ^ 2 = 1) : pt a b s ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hk : (0 : ℝ) < 1 + a ^ 2 + b ^ 2 := by positivity
  have h : ‖pt a b s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    show (2 * a / (1 + a ^ 2 + b ^ 2)) ^ 2 + (2 * b / (1 + a ^ 2 + b ^ 2)) ^ 2 +
      (s * ((1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2))) ^ 2 = 1
    rw [mul_pow s, hs, one_mul]
    field_simp
    ring
  have h0 := norm_nonneg (pt a b s)
  nlinarith

theorem pt_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (s : ℝ) : Continuous fun x => pt (a x) (b x) s := by
  have hk : ∀ x, 1 + a x ^ 2 + b x ^ 2 ≠ 0 := fun x => by positivity
  have hc : Continuous fun x => 1 + a x ^ 2 + b x ^ 2 :=
    (continuous_const.add (ha.pow 2)).add (hb.pow 2)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact (continuous_const.mul ha).div hc hk
  · exact (continuous_const.mul hb).div hc hk
  · exact continuous_const.mul (((continuous_const.sub (ha.pow 2)).sub (hb.pow 2)).div hc hk)

theorem height {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1 / 4) :
    1 / 2 ≤ (1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2) := by
  have hk : (0 : ℝ) < 1 + a ^ 2 + b ^ 2 := by positivity
  rw [le_div_iff₀ hk]; linarith

theorem frac {a b : ℝ} (c : ℝ) :
    1 * (2 * c / (1 + a ^ 2 + b ^ 2)) / (1 + (1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2)) = c := by
  have hk : (0 : ℝ) < 1 + a ^ 2 + b ^ 2 := by positivity
  have h2 : 1 + (1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2) = 2 / (1 + a ^ 2 + b ^ 2) := by
    field_simp; ring
  rw [h2]
  field_simp

theorem F_north {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1 / 4) : F (pt a b 1) = ![a, b, 0, 0] := by
  have hz := height h
  have e2 : (pt a b 1) 2 = (1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2) := one_mul _
  have e0 : (pt a b 1) 0 = 2 * a / (1 + a ^ 2 + b ^ 2) := rfl
  have e1 : (pt a b 1) 1 = 2 * b / (1 + a ^ 2 + b ^ 2) := rfl
  unfold F
  rw [e0, e1, e2, tau_one hz, tau_zero (by linarith), abs_of_nonneg (by linarith), frac, frac,
    zero_mul, zero_mul, zero_div]

theorem F_south {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1 / 4) : F (pt a b (-1)) = ![0, 0, a, b] := by
  have hz := height h
  have e2 : (pt a b (-1)) 2 = -((1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2)) := neg_one_mul _
  have e0 : (pt a b (-1)) 0 = 2 * a / (1 + a ^ 2 + b ^ 2) := rfl
  have e1 : (pt a b (-1)) 1 = 2 * b / (1 + a ^ 2 + b ^ 2) := rfl
  unfold F
  rw [e0, e1, e2, neg_neg, tau_one hz, tau_zero (by linarith), abs_neg, abs_of_nonneg (by linarith),
    frac, frac, zero_mul, zero_mul, zero_div]

/-- A continuous choice of small representatives. -/
theorem small_lift : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧ ∃ sg : C → ℝ, ∀ a : C, ‖a‖ < ε →
    ((sg a : ℝ) : C) = a ∧ |sg a| < ε ∧ ContinuousAt sg a := by
  obtain ⟨e, h0, he⟩ := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) 0
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp e.open_source 0 h0
  refine ⟨min ρ (1 / 16), lt_min hρ (by norm_num), min_le_right _ _, e.symm, fun a ha => ?_⟩
  obtain ⟨x0, hx0⟩ := coe_surj a
  have hx : ((x0 - round x0 : ℝ) : C) = a := by
    rw [AddCircle.coe_sub, coe_int, sub_zero, hx0]
  have hn : ‖a‖ = |x0 - round x0| := by rw [← hx0]; exact UnitAddCircle.norm_eq
  generalize x0 - (round x0 : ℝ) = x at hx hn
  have hxs : x ∈ e.source := by
    refine hball ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs, ← hn]
    exact lt_of_lt_of_le ha (min_le_left _ _)
  have hex : e x = a := by rw [← hx, he]
  have hs : e.symm a = x := by rw [← hex, e.left_inv hxs]
  have hat : a ∈ e.target := by rw [← hex]; exact e.map_source hxs
  refine ⟨by rw [hs, hx], by rw [hs, ← hn]; exact ha, e.continuousAt_symm hat⟩

theorem zero_of_close (D : E4 → E4) (hD : ContinuousOn D (closedBall (0 : E4) 1))
    (hb : ∀ y : E4, ‖y‖ ≤ 1 → ‖D y‖ ≤ 1 / 2) : ∃ y : E4, ‖y‖ ≤ 1 ∧ y + D y = 0 := by
  by_contra hcon
  let l : E4 → ℝ := fun y => min 1 (2 - 2 * ‖y‖)
  have hlc : Continuous l :=
    continuous_const.min (continuous_const.sub (continuous_const.mul continuous_norm))
  let A : E4 → E4 := fun y => y + l y • D y
  have hAc : ContinuousOn A (closedBall (0 : E4) 1) :=
    continuousOn_id.add (hlc.continuousOn.smul hD)
  have hl0 : ∀ y : E4, ‖y‖ ≤ 1 → 0 ≤ l y ∧ l y ≤ 1 := fun y hy =>
    ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
  have hA0 : ∀ y : E4, ‖y‖ ≤ 1 → A y ≠ 0 := by
    intro y hy h0
    rcases le_or_gt ‖y‖ (1 / 2) with h | h
    · have hl : l y = 1 := min_eq_left (by linarith)
      refine hcon ⟨y, hy, ?_⟩
      have h1 : y + l y • D y = 0 := h0
      rwa [hl, one_smul] at h1
    · have h1 : y = -(l y • D y) := eq_neg_of_add_eq_zero_left h0
      have h2 : ‖y‖ = l y * ‖D y‖ := by
        calc ‖y‖ = ‖-(l y • D y)‖ := congrArg norm h1
          _ = l y * ‖D y‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg (hl0 y hy).1]
      nlinarith [hb y hy, (hl0 y hy).1, (hl0 y hy).2, norm_nonneg (D y)]
  refine NoRetract.no_retraction (E := E4) (fun y => ‖A y‖⁻¹ • A y) ?_ ?_ ?_
  · refine (hAc.norm.inv₀ fun y hy => ?_).smul hAc
    exact norm_ne_zero_iff.mpr (hA0 y (mem_closedBall_zero_iff.mp hy))
  · intro y hy
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hA0 y hy))]
  · intro y hy
    have hl : l y = 0 := by
      show min 1 (2 - 2 * ‖y‖) = 0
      rw [hy]; norm_num
    have hA : A y = y := by
      show y + l y • D y = y
      rw [hl, zero_smul, add_zero]
    show ‖A y‖⁻¹ • A y = y
    rw [hA, hy, inv_one, one_smul]

theorem no_embedding : ∃ ε : ℝ, 0 < ε ∧ ¬ ∃ e : S2 → T4.{u},
    Continuous e ∧ Function.Injective e ∧ ∀ x, dist (e x) (f x) < ε := by
  obtain ⟨ε, hε, hε1, sg, hsg⟩ := small_lift
  refine ⟨ε, hε, ?_⟩
  rintro ⟨e, hec, hei, hed⟩
  let δ : S2 → Fin 4 → ℝ := fun x i => sg ((e x).down i - ((f.{u} x).down i))
  have hsm : ∀ x i, ‖(e x).down i - (f.{u} x).down i‖ < ε := fun x i => by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (dist_le_pi_dist (e x).down (f.{u} x).down i) (hed x)
  have hδb : ∀ x i, |δ x i| < ε := fun x i => (hsg _ (hsm x i)).2.1
  have hδl : ∀ x i, ((F x.1 i + δ x i : ℝ) : C) = (e x).down i := fun x i => by
    rw [AddCircle.coe_add, (hsg _ (hsm x i)).1]
    show (f.{u} x).down i + ((e x).down i - (f.{u} x).down i) = _
    abel
  have hδc : ∀ i, Continuous fun x => δ x i := fun i => by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h1 : Continuous fun x => (e x).down i - (f.{u} x).down i :=
      ((continuous_apply i).comp (continuous_uliftDown.comp hec)).sub
        ((continuous_apply i).comp (continuous_uliftDown.comp f.{u}.continuous))
    exact ContinuousAt.comp (f := fun x => (e x).down i - (f.{u} x).down i) (g := sg)
      (hsg _ (hsm x i)).2.2 h1.continuousAt
  let N : E4 → S2 := fun y => ⟨pt (y 0 / 2) (y 1 / 2) 1, pt_mem _ _ _ (by norm_num)⟩
  let S : E4 → S2 := fun y => ⟨pt (-(y 2 / 2)) (-(y 3 / 2)) (-1), pt_mem _ _ _ (by norm_num)⟩
  have hNc : Continuous N := Continuous.subtype_mk
    (pt_cont ((cont_coord 0).div_const 2) ((cont_coord 1).div_const 2) 1) _
  have hSc : Continuous S := Continuous.subtype_mk
    (pt_cont ((cont_coord 2).div_const 2).neg ((cont_coord 3).div_const 2).neg (-1)) _
  let D : E4 → E4 := fun y => WithLp.toLp 2 fun i => 2 * (δ (N y) i - δ (S y) i)
  have hDc : Continuous D := (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun i => continuous_const.mul
      (((hδc i).comp hNc).sub ((hδc i).comp hSc)))
  have hDb : ∀ y : E4, ‖y‖ ≤ 1 → ‖D y‖ ≤ 1 / 2 := fun y _ => by
    have h1 : ∀ i, (D y i) ^ 2 ≤ 1 / 16 := fun i => by
      show (2 * (δ (N y) i - δ (S y) i)) ^ 2 ≤ 1 / 16
      have h2 := abs_lt.mp (hδb (N y) i)
      have h3 := abs_lt.mp (hδb (S y) i)
      have h4 : -(1 / 4) ≤ 2 * (δ (N y) i - δ (S y) i) := by linarith [h2.1, h3.2]
      have h5 : 2 * (δ (N y) i - δ (S y) i) ≤ 1 / 4 := by linarith [h2.2, h3.1]
      nlinarith
    have h6 : ‖D y‖ ^ 2 ≤ 1 / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      linarith [h1 0, h1 1, h1 2, h1 3]
    have h7 := norm_nonneg (D y)
    nlinarith
  obtain ⟨y, hy, hz⟩ := zero_of_close D hDc.continuousOn hDb
  have hsq : ∑ i, (y i) ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    have h7 := norm_nonneg y
    nlinarith
  rw [Fin.sum_univ_four] at hsq
  have hn : (y 0 / 2) ^ 2 + (y 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
  have hs : (-(y 2 / 2)) ^ 2 + (-(y 3 / 2)) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hFN : F (N y).1 = ![y 0 / 2, y 1 / 2, 0, 0] := F_north hn
  have hFS : F (S y).1 = ![0, 0, -(y 2 / 2), -(y 3 / 2)] := F_south hs
  have hzi : ∀ i, y i + 2 * (δ (N y) i - δ (S y) i) = 0 := fun i =>
    congrArg (fun v : E4 => v i) hz
  have hG : ∀ i, F (N y).1 i + δ (N y) i = F (S y).1 i + δ (S y) i := by
    intro i
    rw [hFN, hFS]
    fin_cases i
    · show y 0 / 2 + δ (N y) 0 = 0 + δ (S y) 0
      linarith [hzi 0]
    · show y 1 / 2 + δ (N y) 1 = 0 + δ (S y) 1
      linarith [hzi 1]
    · show 0 + δ (N y) 2 = -(y 2 / 2) + δ (S y) 2
      linarith [hzi 2]
    · show 0 + δ (N y) 3 = -(y 3 / 2) + δ (S y) 3
      linarith [hzi 3]
  have heq : e (N y) = e (S y) := by
    apply ULift.ext
    funext i
    rw [← hδl, ← hδl, hG]
  have hNS := congrArg (fun x : S2 => x.1 2) (hei heq)
  have e1 : (N y).1 2 = (1 - (y 0 / 2) ^ 2 - (y 1 / 2) ^ 2) / (1 + (y 0 / 2) ^ 2 + (y 1 / 2) ^ 2) :=
    one_mul _
  have e2 : (S y).1 2 = -((1 - (-(y 2 / 2)) ^ 2 - (-(y 3 / 2)) ^ 2) /
      (1 + (-(y 2 / 2)) ^ 2 + (-(y 3 / 2)) ^ 2)) := neg_one_mul _
  have hNS' : (N y).1 2 = (S y).1 2 := hNS
  rw [e1, e2] at hNS'
  linarith [height hn, height hs]

theorem refute : ¬ (type_of% @OMA.S_mo_507132.main.{u}) := by
  intro h
  obtain ⟨ε, hε, hno⟩ := no_embedding.{u}
  haveI := manifoldT4.{u}
  haveI := pathT4.{u}
  let p : S2 := ⟨pt 0 0 1, pt_mem _ _ _ (by norm_num)⟩
  obtain ⟨e, he, -, hd⟩ := h T4.{u} p f.{u} (pi1 _)
    (fun q => ⟨GenLoop.const, pi2 _ q⟩) ε hε
  exact hno ⟨e, he.continuous, he.injective, hd⟩

end OMA.mo_507132_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507132.main) := OMA.mo_507132_proof.refute
