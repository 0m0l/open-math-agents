import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Dual


/-! # Finite-sample lift to reflection-paired unit slopes -/

namespace MaxwellPositiveBall

open InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared ellipsoid level with axial center `M + ε / 4`, axial semiaxis `M`,
and transverse semiaxis `√(M / 2)`. -/
noncomputable def ellipsoidLevel (M ε t : ℝ) (x : E) : ℝ :=
  ((t - (M + ε / 4)) / M) ^ 2 + 2 * ‖x‖ ^ 2 / M

/-- The affine inverse-square-root profile determined by a site `a`. -/
noncomputable def liftedProfile (a : E) (t : ℝ) (x : E) : ℝ := t - 2 * ⟪a, x⟫_ℝ + ‖a‖ ^ 2

/-- The lift profile as a bundled affine map. -/
noncomputable def liftedProfileAffine (a : E) : (ℝ × E) →ᵃ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ E - (2 : ℝ) • ((innerSL ℝ a).toLinearMap.comp (LinearMap.snd ℝ ℝ E))).toAffineMap +
    AffineMap.const ℝ (ℝ × E) (‖a‖ ^ 2)

@[simp] theorem liftedProfileAffine_apply (a : E) (z : ℝ × E) :
    liftedProfileAffine a z = liftedProfile a z.1 z.2 := rfl

omit [InnerProductSpace ℝ E] in
private theorem ellipsoidLevel_sub_one (M ε t : ℝ) (x : E) (hM : M ≠ 0) :
    ellipsoidLevel M ε t x - 1 =
      ((t - ε / 4) ^ 2 - 2 * M * (t - ε / 4 - ‖x‖ ^ 2)) / M ^ 2 := by
  unfold ellipsoidLevel
  field_simp [hM]
  ring

omit [InnerProductSpace ℝ E] in
/-- The closed ellipsoid stays above the paraboloid translated by `ε / 4`. -/
theorem paraboloid_le_of_ellipsoidLevel_le_one {M ε t : ℝ} {x : E} (hM : 0 < M)
    (hLevel : ellipsoidLevel M ε t x ≤ 1) : ‖x‖ ^ 2 + ε / 4 ≤ t := by
  have h : ellipsoidLevel M ε t x - 1 ≤ 0 := sub_nonpos.mpr hLevel
  rw [ellipsoidLevel_sub_one M ε t x hM.ne', div_le_iff₀ (sq_pos_of_pos hM), zero_mul] at h
  have hProduct : 0 ≤ (2 * M) * (t - ε / 4 - ‖x‖ ^ 2) := le_trans (sq_nonneg _) (sub_nonpos.mp h)
  have hGap := nonneg_of_mul_nonneg_right hProduct (by positivity : 0 < 2 * M)
  linarith

/-- Every lifted profile has the same positive margin on the closed ellipsoid. -/
theorem profile_lower_bound {M ε t : ℝ} {x : E} (hM : 0 < M)
    (hLevel : ellipsoidLevel M ε t x ≤ 1) (a : E) : ε / 4 ≤ liftedProfile a t x := by
  have hAbove := paraboloid_le_of_ellipsoidLevel_le_one hM hLevel
  have hSq : 0 ≤ ‖x - a‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm a x] at hSq
  unfold liftedProfile
  linarith

omit [InnerProductSpace ℝ E] in
/-- One ellipsoid contains the whole softened paraboloid over a bounded base set. -/
theorem ellipsoidLevel_lt_one_of_norm_sq_le {M ε R : ℝ} {x : E} (hM : 0 < M)
    (hε : 0 < ε) (hx : ‖x‖ ^ 2 ≤ R) (hSize : (R + 3 * ε / 4) ^ 2 < 2 * M * (3 * ε / 4)) :
    ellipsoidLevel M ε (‖x‖ ^ 2 + ε) x < 1 := by
  have hSq : (‖x‖ ^ 2 + 3 * ε / 4) ^ 2 ≤ (R + 3 * ε / 4) ^ 2 := by
    gcongr
  have h : ellipsoidLevel M ε (‖x‖ ^ 2 + ε) x - 1 < 0 := by
    rw [ellipsoidLevel_sub_one M ε _ x hM.ne', div_lt_iff₀ (sq_pos_of_pos hM), zero_mul]
    linarith [lt_of_le_of_lt hSq hSize]
  exact sub_neg.mp h

/-- The lower ellipsoid graph at a transverse squared radius `r`. -/
noncomputable def lowerGraph (M ε r : ℝ) : ℝ := ε / 4 + M * (1 - √(1 - 2 * r / M))

omit [InnerProductSpace ℝ E] in
theorem ellipsoidLevel_lowerGraph {M ε : ℝ} (hM : 0 < M) (x : E) (hx : 2 * ‖x‖ ^ 2 ≤ M) :
    ellipsoidLevel M ε (lowerGraph M ε (‖x‖ ^ 2)) x = 1 := by
  have hInput : 0 ≤ 1 - 2 * ‖x‖ ^ 2 / M := sub_nonneg.mpr ((div_le_iff₀ hM).mpr (by simpa using hx))
  let s := √(1 - 2 * ‖x‖ ^ 2 / M)
  have hAxial : (ε / 4 + M * (1 - s) - (M + ε / 4)) / M = -s := by
    field_simp [hM.ne']
    ring
  change ((ε / 4 + M * (1 - s) - (M + ε / 4)) / M) ^ 2 + 2 * ‖x‖ ^ 2 / M = 1
  rw [hAxial, neg_sq, show s ^ 2 = 1 - 2 * ‖x‖ ^ 2 / M from Real.sq_sqrt hInput]
  ring

/-- Explicit error bound for the lower graph, uniform over bounded squared radii. -/
theorem lowerGraph_error {M ε r : ℝ} (hM : 0 < M) (hr : 0 ≤ r) (hrM : 2 * r ≤ M) :
    0 ≤ lowerGraph M ε r - (r + ε / 4) ∧
      lowerGraph M ε r - (r + ε / 4) ≤ 2 * r ^ 2 / M := by
  let s := √(1 - 2 * r / M)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hInput : 0 ≤ 1 - 2 * r / M := sub_nonneg.mpr ((div_le_iff₀ hM).mpr (by simpa using hrM))
  have hsLe : s ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    linarith [div_nonneg (by positivity : 0 ≤ 2 * r) hM.le]
  have hsSq : s ^ 2 = 1 - 2 * r / M := Real.sq_sqrt hInput
  have hRationalized : (M * (1 - s)) * (1 + s) = 2 * r := by
    calc
      _ = M * (1 - s ^ 2) := by ring
      _ = _ := by
        rw [hsSq]
        field_simp [hM.ne']
        ring
  have hTerm : 0 ≤ M * (1 - s) := mul_nonneg hM.le (sub_nonneg.mpr hsLe)
  have hTermLe : M * (1 - s) ≤ 2 * r := by
    rw [← hRationalized]
    exact le_mul_of_one_le_right hTerm (by linarith)
  have hError : lowerGraph M ε r - (r + ε / 4) = (M * (1 - s)) ^ 2 / (2 * M) := by
    change ε / 4 + M * (1 - s) - (r + ε / 4) = (M * (1 - s)) ^ 2 / (2 * M)
    apply (eq_div_iff (by positivity : 2 * M ≠ 0)).2
    linear_combination M * hRationalized
  rw [hError]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (2 * r) ^ 2 / (2 * M) := by gcongr
    _ = _ := by ring

theorem tendstoUniformlyOn_lowerGraph (ε R : ℝ) :
    TendstoUniformlyOn (fun M r => lowerGraph M ε r) (fun r => r + ε / 4)
      Filter.atTop (Set.Icc 0 R) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro δ hδ
  let bound := max 1 (max (2 * R) (2 * R ^ 2 / δ + 1))
  refine (Filter.eventually_ge_atTop bound).mono ?_
  intro M hM r hr
  obtain ⟨hr, hrR⟩ := hr
  have hMpos : 0 < M := zero_lt_one.trans_le ((le_max_left _ _).trans hM)
  have hMR : 2 * R ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMδ : 2 * R ^ 2 / δ + 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hR : 0 ≤ R := hr.trans hrR
  have hDomain : 2 * r ≤ M := (mul_le_mul_of_nonneg_left hrR (by positivity)).trans hMR
  have hError := lowerGraph_error (ε := ε) hMpos hr hDomain
  have hRadial : 2 * r ^ 2 / M ≤ 2 * R ^ 2 / M := by gcongr
  have hδBound : 2 * R ^ 2 / M < δ := by
    apply (div_lt_iff₀ hMpos).mpr
    rw [mul_comm δ M]
    exact (div_lt_iff₀ hδ).mp (by linarith)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hError.1]
  exact (hError.2.trans hRadial).trans_lt hδBound

/-- Affine coordinates sending the ellipsoid to the ball for the Euclidean product norm. -/
noncomputable def ballCoordinate (M ε t : ℝ) (x : E) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 ((t - (M + ε / 4)) / M, √(2 / M) • x)

/-- The coordinate formula is an invertible affine map. -/
noncomputable def ballChart (M ε : ℝ) (hM : 0 < M) : (ℝ × E) ≃ᵃ[ℝ] WithLp 2 (ℝ × E) :=
  (AffineEquiv.constVAdd ℝ (ℝ × E) (-(M + ε / 4), 0)).trans
    (((LinearEquiv.smulOfNeZero ℝ ℝ M⁻¹ (inv_ne_zero hM.ne')).prodCongr
        (LinearEquiv.smulOfNeZero ℝ E (√(2 / M)) (by positivity))).trans
      (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm).toAffineEquiv

theorem ballChart_apply {M ε : ℝ} (hM : 0 < M) (z : ℝ × E) :
    ballChart M ε hM z = ballCoordinate M ε z.1 z.2 := by
  simp only [ballChart, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.smulOfNeZero_apply, WithLp.coe_symm_linearEquiv, ballCoordinate]
  change WithLp.toLp 2 (M⁻¹ * (-(M + ε / 4) + z.1), √(2 / M) • ((0 : E) + z.2)) = _
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · simp only
    ring
  · simp only [zero_add]

theorem norm_sq_ballCoordinate {M ε t : ℝ} (hM : 0 < M) (x : E) :
    ‖ballCoordinate M ε t x‖ ^ 2 = ellipsoidLevel M ε t x := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(t - (M + ε / 4)) / M‖ ^ 2 + ‖√(2 / M) • x‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) / M)]
  unfold ellipsoidLevel
  ring

/-- A single affine chart captures every softened lift in the given bounded region,
with a positive lower bound for all site profiles on its closed unit ball. -/
theorem exists_positive_ball (ε R : ℝ) (hε : 0 < ε) :
    ∃ M > 0,
      (∀ x : E, ‖x‖ ^ 2 ≤ R → ‖ballCoordinate M ε (‖x‖ ^ 2 + ε) x‖ < 1) ∧
      (∀ (t : ℝ) (x : E), ‖ballCoordinate M ε t x‖ ≤ 1 → ∀ a : E,
        ε / 4 ≤ liftedProfile a t x) := by
  let M := (R + 3 * ε / 4) ^ 2 / (2 * (3 * ε / 4)) + 1
  have hM : 0 < M := by positivity
  have hSize : (R + 3 * ε / 4) ^ 2 < 2 * M * (3 * ε / 4) := by
    have hDen : 0 < 2 * (3 * ε / 4) := by positivity
    dsimp [M]
    calc
      _ < (R + 3 * ε / 4) ^ 2 + 2 * (3 * ε / 4) := lt_add_of_pos_right _ hDen
      _ = _ := by field_simp [hDen.ne']
  refine ⟨M, hM, ?_, ?_⟩
  · intro x hx
    have hInterior := ellipsoidLevel_lt_one_of_norm_sq_le hM hε hx hSize
    rw [← norm_sq_ballCoordinate hM x] at hInterior
    nlinarith [sq_nonneg (‖ballCoordinate M ε (‖x‖ ^ 2 + ε) x‖ - 1)]
  · intro t x hNorm a
    apply profile_lower_bound hM _ a
    rw [← norm_sq_ballCoordinate hM x]
    nlinarith [norm_nonneg (ballCoordinate M ε t x)]

/-- The softened lifts lie in the open unit ball after an affine change of coordinates.
All pulled-back site profiles have a common positive margin on its closed unit ball. -/
theorem exists_affine_positive_ball (ε R : ℝ) (hε : 0 < ε) :
    ∃ A : (ℝ × E) ≃ᵃ[ℝ] WithLp 2 (ℝ × E),
      (∀ x : E, ‖x‖ ^ 2 ≤ R → A (‖x‖ ^ 2 + ε, x) ∈ Metric.ball 0 1) ∧
      (∀ y ∈ Metric.closedBall 0 1, ∀ a : E,
        ε / 4 ≤ ((liftedProfileAffine a).comp A.symm.toAffineMap) y) := by
  obtain ⟨M, hM, hInterior, hClosed⟩ := exists_positive_ball (E := E) ε R hε
  let A := ballChart (E := E) M ε hM
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right, ballChart_apply hM]
    exact hInterior x hx
  · intro y hy a
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hNorm : ‖A (A.symm y)‖ ≤ 1 := by simpa only [AffineEquiv.apply_symm_apply] using hy
    rw [ballChart_apply hM] at hNorm
    simpa only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, liftedProfileAffine_apply] using
      hClosed _ _ hNorm a

end MaxwellPositiveBall


namespace MaxwellPositiveBall

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- The closed lifted ellipsoid has radius at most `3 * M` in the product norm. -/
theorem norm_le_of_ellipsoidLevel_le_one {M ε : ℝ} {z : ℝ × E}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hεM : ε ≤ M)
    (hLevel : ellipsoidLevel M ε z.1 z.2 ≤ 1) : ‖z‖ ≤ 3 * M := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  unfold ellipsoidLevel at hLevel
  have hRadialNonneg : 0 ≤ 2 * ‖z.2‖ ^ 2 / M := by positivity
  have hAxialSq : ((z.1 - (M + ε / 4)) / M) ^ 2 ≤ 1 := by linarith
  have hAxialRatio : |(z.1 - (M + ε / 4)) / M| ≤ 1 := by
    rw [← sq_abs] at hAxialSq
    nlinarith [abs_nonneg ((z.1 - (M + ε / 4)) / M)]
  have hAxialGap : |z.1 - (M + ε / 4)| ≤ M := by
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos, one_mul] at hAxialRatio
    exact hAxialRatio
  have hAxial : |z.1| ≤ 3 * M := calc
    |z.1| = |(z.1 - (M + ε / 4)) + (M + ε / 4)| := by
      rw [sub_add_cancel]
    _ ≤ |z.1 - (M + ε / 4)| + |M + ε / 4| := abs_add_le _ _
    _ ≤ 3 * M := by
      rw [abs_of_nonneg (by positivity : 0 ≤ M + ε / 4)]
      linarith
  have hRadialSq : 2 * ‖z.2‖ ^ 2 ≤ M := by
    rw [← one_mul M, ← div_le_iff₀ hMpos]
    linarith [sq_nonneg ((z.1 - (M + ε / 4)) / M)]
  have hM_sq : M ≤ M ^ 2 := by
    nlinarith [mul_nonneg hMpos.le (sub_nonneg.mpr hM)]
  have hRadial : ‖z.2‖ ≤ 3 * M := by
    nlinarith [norm_nonneg z.2, sq_nonneg (‖z.2‖ - 3 * M)]
  exact norm_prod_le_iff.mpr ⟨by simpa only [Real.norm_eq_abs] using hAxial, hRadial⟩

/-- A cubic step preserves positivity of each affine difference profile on the whole ellipsoid. -/
theorem cubic_difference_profile_lower_bound (L : (ℝ × E) →L[ℝ] ℝ) (j : ℕ)
    {C ε : ℝ} {z : ℝ × E} (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hStep : 3 * (j : ℝ) * C * ‖L‖ * ε ^ 2 ≤ 1 / 2)
    (hLevel : ellipsoidLevel (C / ε) ε z.1 z.2 ≤ 1) :
    (1 / 2 : ℝ) ≤ 1 - (j : ℝ) * ε ^ 3 * L z := by
  have hM : 1 ≤ C / ε := (le_div_iff₀ hε).2 (by simpa using hε1.trans hC)
  have hNorm := norm_le_of_ellipsoidLevel_le_one hM hε.le (hε1.trans hM) hLevel
  have hOperator : |L z| ≤ ‖L‖ * (3 * (C / ε)) := by
    calc
      |L z| = ‖L z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ ‖L‖ * (3 * (C / ε)) := mul_le_mul_of_nonneg_left hNorm L.opNorm_nonneg
  have hTerm : |(j : ℝ) * ε ^ 3 * L z| ≤ 3 * (j : ℝ) * C * ‖L‖ * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * ε ^ 3)]
    calc
      (j : ℝ) * ε ^ 3 * |L z| ≤ (j : ℝ) * ε ^ 3 * (‖L‖ * (3 * (C / ε))) := by
        gcongr
      _ = 3 * (j : ℝ) * C * ‖L‖ * ε ^ 2 := by
        field_simp [hε.ne']
  linarith [(abs_le.mp (hTerm.trans hStep)).2]

/-- A fixed finite family of cubic-step profiles has a common positive margin. -/
theorem eventually_cubic_difference_profiles_lower_bound {ι : Type*} [Finite ι]
    (L : ι → (ℝ × E) →L[ℝ] ℝ) (j : ι → ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0,
      ∀ z : ℝ × E, ellipsoidLevel (C / ε) ε z.1 z.2 ≤ 1 →
        ∀ i, (1 / 2 : ℝ) ≤ 1 - (j i : ℝ) * ε ^ 3 * L i z := by
  have hEach (i : ι) : ∀ᶠ ε : ℝ in 𝓝 0, 3 * (j i : ℝ) * C * ‖L i‖ * ε ^ 2 ≤ 1 / 2 := by
    have hContinuous : ContinuousAt (fun ε : ℝ => 3 * (j i : ℝ) * C * ‖L i‖ * ε ^ 2) 0 := by
      fun_prop
    exact (hContinuous.eventually_lt continuousAt_const (by norm_num)).mono fun _ h => h.le
  have hAll := (eventually_all.mpr hEach).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hUpper : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 := continuousAt_id.eventually_lt continuousAt_const zero_lt_one
  have hPositive : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hAll, hUpper.filter_mono nhdsWithin_le_nhds, hPositive] with ε hStep hε1 hε
  intro z hz i
  exact cubic_difference_profile_lower_bound (L i) (j i) hC hε hε1.le (hStep i) hz

omit [InnerProductSpace ℝ E] in
/-- The ellipsoid also contains nearby lifts whose paraboloid gap is comparable to `ε`. -/
theorem ellipsoidLevel_lt_one_of_layer {C ε R s : ℝ} {x : E}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : ‖x‖ ^ 2 ≤ R)
    (hC : 2 * (R + 2) ^ 2 < C) (hLow : ε / 2 ≤ s) (hHigh : s ≤ 2 * ε) :
    ellipsoidLevel (C / ε) ε (‖x‖ ^ 2 + s) x < 1 := by
  let M := C / ε
  have hCpos : 0 < C := (by positivity : 0 ≤ 2 * (R + 2) ^ 2).trans_lt hC
  have hM : 0 < M := by positivity
  have hUpper : (‖x‖ ^ 2 + s - ε / 4) ^ 2 ≤ (R + 2) ^ 2 := by
    have hNonneg : 0 ≤ ‖x‖ ^ 2 + s - ε / 4 := by linarith [sq_nonneg ‖x‖]
    have hLe : ‖x‖ ^ 2 + s - ε / 4 ≤ R + 2 := by linarith
    exact pow_le_pow_left₀ hNonneg hLe 2
  have hLower : C / 2 ≤ 2 * M * (s - ε / 4) := calc
    C / 2 = 2 * M * (ε / 4) := by
      dsimp [M]
      field_simp [hε.ne']
      ring
    _ ≤ 2 * M * (s - ε / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hStrict : (‖x‖ ^ 2 + s - ε / 4) ^ 2 < 2 * M * (s - ε / 4) := by linarith
  change ellipsoidLevel M ε (‖x‖ ^ 2 + s) x < 1
  have hIdentity : ellipsoidLevel M ε (‖x‖ ^ 2 + s) x - 1 =
      ((‖x‖ ^ 2 + s - ε / 4) ^ 2 - 2 * M * (s - ε / 4)) / M ^ 2 := by
    unfold ellipsoidLevel
    field_simp [hM.ne']
    ring
  apply sub_neg.mp
  rw [hIdentity]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hStrict) (sq_pos_of_pos hM)

end MaxwellPositiveBall


namespace MaxwellAffinePowerApproximation

open Filter Finset
open scoped BigOperators Topology

private def differenceCoeff (k j : ℕ) : ℝ := (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)

/-- Scaled finite difference with shifts `j * t * u`, for `0 ≤ j ≤ k`. -/
noncomputable def scaledDifference (g : ℝ → ℝ) (k : ℕ) (t u : ℝ) : ℝ :=
  (∑ j ∈ range (k + 1), differenceCoeff k j * g ((j : ℝ) * t * u)) / t ^ k

private theorem differenceMoment (k i : ℕ) (hi : i ≤ k) :
    ∑ j ∈ range (k + 1), differenceCoeff k j * (j : ℝ) ^ i =
      if i = k then (k.factorial : ℝ) else 0 := by
  have hDiff := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) (fun u : ℝ => u ^ i) k (0 : ℝ)
  have hValue : (fwdDiff (1 : ℝ))^[k] (fun u : ℝ => u ^ i) (0 : ℝ) =
      if i = k then (k.factorial : ℝ) else 0 := by
    split_ifs with h
    · subst i
      rw [fwdDiff_iter_eq_factorial]
      rfl
    · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hi h)]
      rfl
  rw [hValue] at hDiff
  rw [hDiff]
  apply sum_congr rfl
  intro j _
  simp [differenceCoeff, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, nsmul_eq_mul]

private theorem sum_scaled_taylor (k : ℕ) (w : ℝ) (d : ℕ → ℝ) :
    (∑ j ∈ range (k + 1), differenceCoeff k j *
      ∑ i ∈ range (k + 1), ((j : ℝ) * w) ^ i / (i.factorial : ℝ) * d i) = w ^ k * d k := by
  calc
    _ = ∑ i ∈ range (k + 1), (w ^ i / (i.factorial : ℝ) * d i) *
        ∑ j ∈ range (k + 1), differenceCoeff k j * (j : ℝ) ^ i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = _ := by
      rw [sum_eq_single k]
      · rw [differenceMoment k k le_rfl, if_pos rfl]
        have hFact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp [hFact]
      · intro i hi hne
        rw [differenceMoment k i (Nat.le_of_lt_succ (mem_range.mp hi)), if_neg hne, mul_zero]
      · intro h
        exact (h (mem_range.mpr (Nat.lt_succ_self k))).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- After removing the leading pure power, a scaled difference is the step times a
jointly analytic remainder along the whole zero-step slice. -/
theorem exists_analytic_remainder {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (k : ℕ) (ℓ : E →L[ℝ] ℝ) :
    ∃ R : ℝ × E → ℝ, (∀ x, AnalyticAt ℝ R (0, x)) ∧
      ∀ t ≠ 0, ∀ x, scaledDifference g k t (ℓ x) = ℓ x ^ k * iteratedDeriv k g 0 + t * R (t, x) := by
  obtain ⟨R, hR, hTaylor⟩ := hg.exists_eq_sum_add_pow_mul (k + 1)
  let rest (z : ℝ × E) := ∑ j ∈ range (k + 1), differenceCoeff k j *
    (j : ℝ) ^ (k + 1) * R ((j : ℝ) * z.1 * ℓ z.2)
  let remainder (z : ℝ × E) := ℓ z.2 ^ (k + 1) * rest z
  refine ⟨remainder, ?_, ?_⟩
  · intro x
    have hFst : AnalyticAt ℝ (fun z : ℝ × E => z.1) (0, x) :=
      (ContinuousLinearMap.fst ℝ ℝ E).analyticAt _
    have hℓ : AnalyticAt ℝ (fun z : ℝ × E => ℓ z.2) (0, x) :=
      (ℓ.comp (ContinuousLinearMap.snd ℝ ℝ E)).analyticAt _
    have hRest : AnalyticAt ℝ rest (0, x) := by
      apply Finset.analyticAt_fun_sum
      intro j _
      let u (z : ℝ × E) : ℝ := (j : ℝ) * z.1 * ℓ z.2
      have hu : AnalyticAt ℝ u (0, x) := (analyticAt_const.fun_mul hFst).fun_mul hℓ
      have hRu : AnalyticAt ℝ R (u (0, x)) := by simpa [u] using hR
      have hComp : AnalyticAt ℝ (fun z => R (u z)) (0, x) := hRu.comp hu
      change AnalyticAt ℝ (fun z => differenceCoeff k j * (j : ℝ) ^ (k + 1) * R (u z)) (0, x)
      exact analyticAt_const.fun_mul hComp
    exact (hℓ.fun_pow (k + 1)).fun_mul hRest
  · intro t ht x
    symm
    apply (eq_div_iff (pow_ne_zero _ ht)).mpr
    change (ℓ x ^ k * iteratedDeriv k g 0 + t * remainder (t, x)) * t ^ k =
      ∑ j ∈ range (k + 1), differenceCoeff k j * g ((j : ℝ) * t * ℓ x)
    simp_rw [hTaylor, smul_eq_mul, mul_add, sum_add_distrib]
    have hPolynomial : (∑ j ∈ range (k + 1), differenceCoeff k j *
        ∑ i ∈ range (k + 1), ((j : ℝ) * t * ℓ x) ^ i / (i.factorial : ℝ) * iteratedDeriv i g 0) =
        (t * ℓ x) ^ k * iteratedDeriv k g 0 := by
      simpa only [mul_assoc] using sum_scaled_taylor k (t * ℓ x) (fun i => iteratedDeriv i g 0)
    rw [hPolynomial]
    have hRemainder : (∑ j ∈ range (k + 1), differenceCoeff k j *
        (((j : ℝ) * t * ℓ x) ^ (k + 1) * R ((j : ℝ) * t * ℓ x))) =
        t ^ (k + 1) * ℓ x ^ (k + 1) * rest (t, x) := by
      simp only [rest, mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [mul_pow]
      ring
    rw [hRemainder]
    simp only [remainder, mul_pow, pow_succ t]
    ring

/-- A scaled difference of any analytic one-variable function admits a joint analytic extension
in the step and the observation point along the whole zero-step slice. -/
theorem exists_analytic_extension {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (k : ℕ) (ℓ : E →L[ℝ] ℝ) :
    ∃ G : ℝ × E → ℝ, (∀ x, AnalyticAt ℝ G (0, x)) ∧
      (∀ x, G (0, x) = ℓ x ^ k * iteratedDeriv k g 0) ∧
      ∀ t ≠ 0, ∀ x, G (t, x) = scaledDifference g k t (ℓ x) := by
  obtain ⟨R, hR, hAgree⟩ := exists_analytic_remainder hg k ℓ
  let G (z : ℝ × E) := ℓ z.2 ^ k * iteratedDeriv k g 0 + z.1 * R z
  refine ⟨G, ?_, fun x => by simp [G], fun t ht x => (hAgree t ht x).symm⟩
  intro x
  have hFst : AnalyticAt ℝ (fun z : ℝ × E => z.1) (0, x) :=
    (ContinuousLinearMap.fst ℝ ℝ E).analyticAt _
  have hℓ : AnalyticAt ℝ (fun z : ℝ × E => ℓ z.2) (0, x) :=
    (ℓ.comp (ContinuousLinearMap.snd ℝ ℝ E)).analyticAt _
  exact ((hℓ.fun_pow k).fun_mul analyticAt_const).fun_add (hFst.fun_mul (hR x))

private theorem iteratedFDeriv_slice {G : ℝ × E → ℝ} {z : ℝ × E} {m : ℕ}
    (h : ContDiffAt ℝ m G z) :
    iteratedFDeriv ℝ m (fun x => G (z.1, x)) z.2 =
      (iteratedFDeriv ℝ m G z).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let a : ℝ × E := (z.1, 0)
  let ι := ContinuousLinearMap.inr ℝ ℝ E
  let H (w : ℝ × E) := G (a + w)
  have hPoint : a + ι z.2 = z := by simp [a, ι]
  have hH : ContDiffAt ℝ m H (ι z.2) := by
    have hOuter : ContDiffAt ℝ m G (a + ι z.2) := hPoint.symm ▸ h
    exact hOuter.comp (ι z.2) (by fun_prop)
  obtain ⟨U, hU, hHU⟩ := hH.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.mp hU
  have hPre := hV.preimage ι.continuous
  have hComp := ι.iteratedFDerivWithin_comp_right (hHU.mono hVU)
    hV.uniqueDiffOn hPre.uniqueDiffOn hzV le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hPre hzV,
    iteratedFDerivWithin_of_isOpen m hV hzV] at hComp
  change iteratedFDeriv ℝ m (H ∘ ι) z.2 = _ at hComp
  have hSlice : (H ∘ ι) = fun x => G (z.1, x) := by
    funext x
    simp [H, ι, a]
  rw [hSlice, show H = (fun w => G (a + w)) from rfl, iteratedFDeriv_comp_add_left, hPoint] at hComp
  exact hComp

private theorem continuousAt_iteratedFDeriv_slice {G : ℝ × E → ℝ} {z : ℝ × E} {m : ℕ}
    (h : ContDiffAt ℝ m G z) :
    ContinuousAt (fun w : ℝ × E => iteratedFDeriv ℝ m (fun x => G (w.1, x)) w.2) z := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)
  obtain ⟨U, hU, hGU⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.mp hU
  have hRight : ContinuousAt (fun w => L (iteratedFDeriv ℝ m G w)) z :=
    L.continuous.continuousAt.comp (h.continuousAt_iteratedFDeriv le_rfl)
  apply hRight.congr
  filter_upwards [hV.mem_nhds hzV] with w hw
  exact (iteratedFDeriv_slice ((hGU.mono hVU).contDiffAt (hV.mem_nhds hw))).symm

/-- Scaled differences converge uniformly with every fixed derivative order on a compact set. -/
theorem tendstoUniformlyOn_iteratedFDeriv {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (k m : ℕ) (ℓ : E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun t x => iteratedFDeriv ℝ m (fun y => scaledDifference g k t (ℓ y)) x)
      (fun x => iteratedFDeriv ℝ m (fun y => ℓ y ^ k * iteratedDeriv k g 0) x)
      (𝓝[≠] (0 : ℝ)) K := by
  obtain ⟨G, hG, hZero, hAgree⟩ := exists_analytic_extension hg k ℓ
  let H (z : ℝ × E) := iteratedFDeriv ℝ m (fun x => G (z.1, x)) z.2
  have hH (x : E) : ContinuousAt H (0, x) :=
    continuousAt_iteratedFDeriv_slice (hG x).contDiffAt
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro δ hδ
  have hEvent : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, dist (H (0, x)) (H (t, x)) < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hSnd : ContinuousAt (fun z : ℝ × E => ((0 : ℝ), z.2)) (0, x) := by fun_prop
    have hFixed : ContinuousAt (fun z : ℝ × E => H (0, z.2)) (0, x) :=
      ContinuousAt.comp' (f := fun z : ℝ × E => ((0 : ℝ), z.2)) (hH x) hSnd
    have hDist : ContinuousAt (fun z : ℝ × E => dist (H (0, z.2)) (H z)) (0, x) :=
      continuous_dist.continuousAt.comp' (hFixed.prodMk (hH x))
    have hValue : dist (H (0, x)) (H (0, x)) < δ := by simpa using hδ
    exact hDist.eventually (Iio_mem_nhds hValue)
  have hNonzero : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := by
    change ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0} : Set ℝ)ᶜ
    exact self_mem_nhdsWithin
  filter_upwards [hEvent.filter_mono nhdsWithin_le_nhds, hNonzero] with t ht ht0 x hx
  have hDist := ht x hx
  change dist (iteratedFDeriv ℝ m (fun y => G (0, y)) x)
    (iteratedFDeriv ℝ m (fun y => G (t, y)) x) < δ at hDist
  rwa [funext hZero, funext (hAgree t ht0)] at hDist

/-- The inverse square root as a function of its displacement from one. -/
noncomputable def inverseRoot (s : ℝ) : ℝ := (1 - s) ^ (-(1 / 2) : ℝ)

theorem scaledDifference_inverseRoot_eq_sum (k : ℕ) (t u : ℝ) :
    scaledDifference inverseRoot k t u = ∑ j ∈ range (k + 1),
      (((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) / t ^ k) *
        (1 - (j : ℝ) * t * u) ^ (-(1 / 2) : ℝ) := by
  rw [scaledDifference, sum_div]
  apply sum_congr rfl
  intro j _
  unfold inverseRoot differenceCoeff
  ring

private theorem inverseRoot_analyticAt : AnalyticAt ℝ inverseRoot 0 := by
  have hAffine : AnalyticAt ℝ (fun s : ℝ => 1 - s) 0 := by fun_prop
  have hLog : AnalyticAt ℝ (fun s : ℝ => Real.log (1 - s)) 0 := hAffine.log (by norm_num)
  have hExponent : AnalyticAt ℝ (fun s : ℝ => Real.log (1 - s) * (-(1 / 2) : ℝ)) 0 := by
    fun_prop
  apply hExponent.rexp.congr
  filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
  exact (Real.rpow_def_of_pos (sub_pos.mpr hs) _).symm

private theorem iteratedDeriv_shiftedPower (k : ℕ) (b : ℝ) :
    iteratedDeriv k (fun s : ℝ => (1 - s) ^ (-b)) =ᶠ[𝓝 0]
      (fun s => (∏ i ∈ range k, (b + (i : ℝ))) * (1 - s) ^ (-b - (k : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv, Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hsDeriv hs
    rw [hsDeriv, prod_range_succ]
    have hPos : 0 < 1 - s := sub_pos.mpr hs
    have hDeriv := (((hasDerivAt_id s).const_sub 1).rpow_const (p := -b - (k : ℝ))
      (Or.inl hPos.ne')).const_mul (∏ i ∈ range k, (b + (i : ℝ)))
    simp only [id_eq] at hDeriv
    rw [hDeriv.deriv]
    rw [show -b - (k : ℝ) - 1 = -b - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    ring

/-- The limit coefficient of the scaled difference is positive. -/
theorem iteratedDeriv_inverseRoot_pos (k : ℕ) : 0 < iteratedDeriv k inverseRoot 0 := by
  have hAtZero := (iteratedDeriv_shiftedPower k (1 / 2)).eq_of_nhds
  change iteratedDeriv k inverseRoot 0 = _ at hAtZero
  rw [hAtZero]
  simp only [sub_zero, Real.one_rpow, mul_one]
  exact prod_pos fun i _ => by positivity

/-- Normalization to a pure power preserves the exact factor of the step in the remainder. -/
theorem exists_normalized_inverseRoot_remainder (k : ℕ) (ℓ : E →L[ℝ] ℝ) :
    ∃ R : ℝ × E → ℝ, (∀ x, AnalyticAt ℝ R (0, x)) ∧ ∀ t ≠ 0, ∀ x,
      scaledDifference inverseRoot k t (ℓ x) / iteratedDeriv k inverseRoot 0 = ℓ x ^ k + t * R (t, x) := by
  obtain ⟨R, hR, hEq⟩ := exists_analytic_remainder inverseRoot_analyticAt k ℓ
  let c := iteratedDeriv k inverseRoot 0
  refine ⟨fun z => R z / c, fun x => (hR x).div_const, ?_⟩
  intro t ht x
  rw [hEq t ht x, add_div, mul_div_assoc, mul_div_assoc,
    div_self (iteratedDeriv_inverseRoot_pos k).ne', mul_one]

/-- A finite sum of normalized differences has an analytic remainder divisible by the step,
also when its coefficients depend analytically on a separate parameter. -/
theorem exists_sum_analytic_remainder {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (ℓ : ι → E →L[ℝ] ℝ) (c : ι → ℝ → ℝ) (hc : ∀ i, AnalyticAt ℝ (c i) 0) :
    ∃ R : ℝ × (ℝ × E) → ℝ, (∀ x, AnalyticAt ℝ R (0, 0, x)) ∧
      ∀ t ≠ 0, ∀ e x,
        (∑ i, c i e * (scaledDifference inverseRoot (k i) t (ℓ i x) /
          iteratedDeriv (k i) inverseRoot 0)) =
        (∑ i, c i e * (ℓ i x) ^ k i) + t * R (t, e, x) := by
  choose R hR hEq using fun i => exists_normalized_inverseRoot_remainder (k i) (ℓ i)
  let rest (z : ℝ × (ℝ × E)) := ∑ i, c i z.2.1 * R i (z.1, z.2.2)
  refine ⟨rest, ?_, ?_⟩
  · intro x
    apply Finset.analyticAt_fun_sum
    intro i _
    let tail := ContinuousLinearMap.snd ℝ ℝ (ℝ × E)
    let mid := (ContinuousLinearMap.fst ℝ ℝ E).comp tail
    let keep := (ContinuousLinearMap.fst ℝ ℝ (ℝ × E)).prod
      ((ContinuousLinearMap.snd ℝ ℝ E).comp tail)
    have hCoeffOuter : AnalyticAt ℝ (c i) (mid (0, 0, x)) := hc i
    have hRestOuter : AnalyticAt ℝ (R i) (keep (0, 0, x)) := hR i x
    have hCoeff : AnalyticAt ℝ (fun z : ℝ × (ℝ × E) => c i z.2.1) (0, 0, x) :=
      hCoeffOuter.comp (mid.analyticAt (0, 0, x))
    have hRest : AnalyticAt ℝ (fun z : ℝ × (ℝ × E) => R i (z.1, z.2.2)) (0, 0, x) :=
      hRestOuter.comp (keep.analyticAt (0, 0, x))
    exact hCoeff.fun_mul hRest
  · intro t ht e x
    simp only [hEq _ t ht, mul_add, sum_add_distrib, rest, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

/-- The approximating affine profiles are strictly positive throughout a compact set for every
sufficiently small parameter. -/
theorem eventually_positive_profiles (k : ℕ) (ℓ : E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, ∀ j ∈ range (k + 1), 0 < 1 - (j : ℝ) * t * ℓ x := by
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  rw [eventually_all_finset]
  intro j _
  have hContinuous : ContinuousAt (fun z : ℝ × E => 1 - (j : ℝ) * z.1 * ℓ z.2) (0, x) := by
    fun_prop
  have hValue : 0 < 1 - (j : ℝ) * (0 : ℝ) * ℓ x := by simp
  exact hContinuous.eventually (Ioi_mem_nhds hValue)

/-- Signed sums of `k + 1` inverse affine square roots approximate a nonzero multiple of a
pure power, uniformly with each fixed derivative order on a compact set. -/
theorem inverseRoot_approximation (k m : ℕ) (ℓ : E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun t x => iteratedFDeriv ℝ m (fun y => scaledDifference inverseRoot k t (ℓ y)) x)
      (fun x => iteratedFDeriv ℝ m (fun y => ℓ y ^ k * iteratedDeriv k inverseRoot 0) x)
      (𝓝[≠] (0 : ℝ)) K :=
  tendstoUniformlyOn_iteratedFDeriv inverseRoot_analyticAt k m ℓ hK

end MaxwellAffinePowerApproximation


namespace MaxwellLiftQuartic

open Finset
open scoped BigOperators

/-- Pure powers of degrees `0`, `1`, and `2` from the axial part, quadratic and
cubic powers from each transverse coordinate, and quartic powers from each pair. -/
abbrev Term (d : ℕ) := Fin 3 ⊕ ((Fin d × Fin 4) ⊕ ((Fin d × Fin d) × Fin 4))

def degree {d : ℕ} : Term d → ℕ
  | .inl k => ![0, 1, 2] k
  | .inr (.inl (_, k)) => ![2, 3, 3, 3] k
  | .inr (.inr _) => 4

noncomputable def coefficient {d : ℕ} (ε : ℝ) : Term d → ℝ
  | .inl k => ![ε ^ 2, -2 * ε, 1] k
  | .inr (.inl (_, k)) => ![2 * ε, -1 / 3, -1 / 3, 2 / 3] k
  | .inr (.inr (_, k)) => ![1 / 12, 1 / 12, -1 / 6, -1 / 6] k

theorem coefficient_analyticAt {d : ℕ} (j : Term d) (ε : ℝ) :
    AnalyticAt ℝ (fun e => coefficient e j) ε := by
  rcases j with k | ⟨i, k⟩ | ⟨ij, k⟩
  all_goals
    fin_cases k <;> simp [coefficient] <;> fun_prop

abbrev Lift (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

private def axial (d : ℕ) : Lift d →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _

private noncomputable def transverse {d : ℕ} (i : Fin d) : Lift d →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _)

noncomputable def form {d : ℕ} : Term d → Lift d →L[ℝ] ℝ
  | .inl _ => axial d
  | .inr (.inl (i, k)) => ![transverse i, axial d + transverse i, axial d - transverse i, axial d] k
  | .inr (.inr ((i, j), k)) =>
    ![transverse i + transverse j, transverse i - transverse j, transverse i, transverse j] k

/-- Explicit decomposition of the softened-paraboloid penalty into finitely many pure powers. -/
theorem penalty_eq_powers {d : ℕ} (ε : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    (z.1 - ‖z.2‖ ^ 2 - ε) ^ 2 = ∑ j : Term d, coefficient ε j * (form j z) ^ (degree j) := by
  have hAxial : (∑ k : Fin 3, coefficient ε (.inl k : Term d) *
      (form (.inl k : Term d) z) ^ (degree (.inl k : Term d))) =
      ε ^ 2 - 2 * ε * z.1 + z.1 ^ 2 := by
    simp [Fin.sum_univ_three, coefficient, form, degree, axial]
    ring
  have hCubic (i : Fin d) : (∑ k : Fin 4, coefficient ε (.inr (.inl (i, k))) *
      (form (.inr (.inl (i, k))) z) ^ (degree (.inr (.inl (i, k))))) =
      2 * ε * (z.2 i) ^ 2 - 2 * z.1 * (z.2 i) ^ 2 := by
    simp [Fin.sum_univ_four, coefficient, form, degree, axial, transverse]
    ring
  have hQuartic (i j : Fin d) : (∑ k : Fin 4, coefficient ε (.inr (.inr ((i, j), k))) *
      (form (.inr (.inr ((i, j), k))) z) ^ (degree (.inr (.inr ((i, j), k))))) =
      (z.2 i) ^ 2 * (z.2 j) ^ 2 := by
    simp [Fin.sum_univ_four, coefficient, form, degree, transverse]
    ring
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  simp_rw [hAxial, hCubic, hQuartic]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hProduct : (∑ i : Fin d, ∑ j : Fin d, (z.2 i) ^ 2 * (z.2 j) ^ 2) =
      (∑ i : Fin d, (z.2 i) ^ 2) ^ 2 := by
    simp_rw [← mul_sum, ← sum_mul]
    ring
  rw [hProduct]
  ring

/-- Approximating each degree-`k` power with `k + 1` profiles gives this total budget. -/
theorem profile_count (d : ℕ) :
    (∑ j : Term d, (degree j + 1)) = 6 + 15 * d + 20 * d ^ 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, degree]
  ring

end MaxwellLiftQuartic


namespace MaxwellLiftQuartic

open MaxwellAffinePowerApproximation
open scoped BigOperators

/-- The penalty with each pure power replaced by its normalized inverse-affine difference. -/
noncomputable def approximant {d : ℕ} (step ε : ℝ) (z : Lift d) : ℝ :=
  ∑ j : Term d, coefficient ε j * (scaledDifference inverseRoot (degree j) step (form j z) /
    iteratedDeriv (degree j) inverseRoot 0)

/-- Index of a shift in the finite difference for a single pure power. -/
abbrev Profile (d : ℕ) := Σ j : Term d, Fin (degree j + 1)

noncomputable def profileAffine {d : ℕ} (step : ℝ) (p : Profile d) : Lift d →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Lift d) 1 - (((p.2.val : ℝ) * step) • form p.1).toLinearMap.toAffineMap

@[simp] theorem profileAffine_apply {d : ℕ} (step : ℝ) (p : Profile d) (z : Lift d) :
    profileAffine step p z = 1 - (p.2.val : ℝ) * step * form p.1 z := rfl

noncomputable def profileCoefficient {d : ℕ} (step ε : ℝ) (p : Profile d) : ℝ :=
  coefficient ε p.1 * (((-1 : ℝ) ^ (degree p.1 - p.2.val) * ((degree p.1).choose p.2.val : ℝ)) /
    step ^ degree p.1) / iteratedDeriv (degree p.1) inverseRoot 0

theorem approximant_eq_sum {d : ℕ} (step ε : ℝ) (z : Lift d) :
    approximant step ε z = ∑ p : Profile d,
      profileCoefficient step ε p * (profileAffine step p z) ^ (-(1 / 2) : ℝ) := by
  rw [Fintype.sum_sigma]
  unfold approximant
  apply Finset.sum_congr rfl
  intro j _
  rw [scaledDifference_inverseRoot_eq_sum, ← Fin.sum_univ_eq_sum_range, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [profileAffine_apply, profileCoefficient]
  ring

theorem card_profile (d : ℕ) : Fintype.card (Profile d) = 6 + 15 * d + 20 * d ^ 2 := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using profile_count d

/-- The quartic penalty approximation has a joint analytic remainder after dividing its
error by the finite-difference step. -/
theorem approximant_analytic_remainder (d : ℕ) :
    ∃ R : ℝ × (ℝ × Lift d) → ℝ, (∀ z, AnalyticAt ℝ R (0, 0, z)) ∧
      ∀ step ≠ 0, ∀ ε z,
        approximant step ε z = (z.1 - ‖z.2‖ ^ 2 - ε) ^ 2 + step * R (step, ε, z) := by
  obtain ⟨R, hR, hEq⟩ := exists_sum_analytic_remainder (degree (d := d)) form
    (fun j ε => coefficient ε j) (fun j => coefficient_analyticAt j 0)
  refine ⟨R, hR, ?_⟩
  intro step hStep ε z
  rw [penalty_eq_powers]
  exact hEq step hStep ε z

/-- The cubic step makes the penalty error divided by `ε²` an analytic multiple of `ε`. -/
theorem approximant_cubic_step_remainder (d : ℕ) :
    ∃ R : ℝ × Lift d → ℝ, (∀ z, AnalyticAt ℝ R (0, z)) ∧
      ∀ ε ≠ 0, ∀ z,
        (approximant (ε ^ 3) ε z - (z.1 - ‖z.2‖ ^ 2 - ε) ^ 2) / ε ^ 2 = ε * R (ε, z) := by
  obtain ⟨R, hR, hEq⟩ := approximant_analytic_remainder d
  let cubicStep (z : ℝ × Lift d) := (z.1 ^ (3 : ℕ), z)
  refine ⟨R ∘ cubicStep, ?_, ?_⟩
  · intro z
    have hFst : AnalyticAt ℝ (fun x : ℝ × Lift d => x.1) (0, z) :=
      (ContinuousLinearMap.fst ℝ ℝ (Lift d)).analyticAt _
    have hArg : AnalyticAt ℝ cubicStep (0, z) := (hFst.fun_pow 3).prod analyticAt_id
    have hOuter : AnalyticAt ℝ R (cubicStep (0, z)) := by simpa [cubicStep] using hR z
    exact hOuter.comp hArg
  · intro ε hε z
    rw [hEq (ε ^ 3) (pow_ne_zero _ hε) ε z]
    simp only [add_sub_cancel_left, Function.comp_apply, cubicStep]
    field_simp [hε]

end MaxwellLiftQuartic


namespace MaxwellRegularCriticalPersistence

open Filter
open scoped Topology ContDiff
open ContinuousLinearMap

section ImplicitBranch

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Fréchet derivative in the second variable of a parameterized system. -/
noncomputable def partialJacobian (F : P × X → Y) (u : P × X) : X →L[ℝ] Y :=
  fderiv ℝ F u ∘L inr ℝ P X

theorem fderiv_slice_eq_partialJacobian {F : P × X → Y} {u : P × X}
    (hF : DifferentiableAt ℝ F u) :
    fderiv ℝ (fun x => F (u.1, x)) u.2 = partialJacobian F u := by
  have hSlice : HasFDerivAt (fun x : X => (u.1, x)) (inr ℝ P X) u.2 :=
    (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  exact (hF.hasFDerivAt.comp u.2 hSlice).fderiv

variable [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]

/-- An invertible state Jacobian at a zero gives a local branch of zeros with invertible
state Jacobians. The branch has the differentiability of the original system. -/
theorem exists_regular_implicitBranch {F : P × X → Y} {u : P × X} {n : ℕ∞ω}
    (hF : ContDiffAt ℝ n F u) (hn : 1 ≤ n) (hZero : F u = 0)
    (hJac : (partialJacobian F u).IsInvertible) :
    ∃ b : P → X, b u.1 = u.2 ∧ ContDiffAt ℝ n b u.1 ∧
      ∀ᶠ p in 𝓝 u.1, F (p, b p) = 0 ∧
        (fderiv ℝ (fun x => F (p, x)) (b p)).IsInvertible := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  let b := hF.implicitFunction hn0 hJac
  have hAt : b u.1 = u.2 := hF.implicitFunction_apply_self hn0 hJac
  have hSmooth : ContDiffAt ℝ n b u.1 := hF.contDiffAt_implicitFunction hn0 hJac
  have hBranch : ∀ᶠ p in 𝓝 u.1, F (p, b p) = 0 := by
    simpa only [hZero] using hF.eventually_apply_implicitFunction hn0 hJac
  have hPath : Tendsto (fun p => (p, b p)) (𝓝 u.1) (𝓝 u) := by
    simpa only [id_eq, hAt, Prod.eta] using
      ((continuousAt_id (x := u.1)).prodMk hSmooth.continuousAt).tendsto
  have hNearbyDiff : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ F v :=
    ((hF.of_le hn).eventually (by simp)).mono fun _ h => h.differentiableAt_one
  have hJacCont : ContinuousAt (partialJacobian F) u :=
    (hF.continuousAt_fderiv hn0).clm_comp continuousAt_const
  have hNearbyJac : ∀ᶠ v in 𝓝 u, (partialJacobian F v).IsInvertible := by
    obtain ⟨A, hA⟩ := hJac
    have hMem : Set.range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y) ∈ 𝓝 (partialJacobian F u) :=
      hA ▸ ContinuousLinearEquiv.nhds A
    exact hJacCont.eventually hMem
  refine ⟨b, hAt, hSmooth, ?_⟩
  filter_upwards [hBranch, hPath.eventually hNearbyDiff, hPath.eventually hNearbyJac] with p hp hDiff hInv
  exact ⟨hp, (fderiv_slice_eq_partialJacobian hDiff).symm ▸ hInv⟩

end ImplicitBranch

section TriangularJacobian

variable {X Y X' Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- A lower triangular two-by-two block operator with invertible diagonal blocks is invertible. -/
theorem isInvertible_blockLowerTriangular {A : X →L[ℝ] X'} {D : Y →L[ℝ] Y'}
    (B : X →L[ℝ] Y') (hA : A.IsInvertible) (hD : D.IsInvertible) :
    ((A ∘L fst ℝ X Y).prod (B ∘L fst ℝ X Y + D ∘L snd ℝ X Y)).IsInvertible := by
  obtain ⟨Aₑ, rfl⟩ := hA
  obtain ⟨Dₑ, rfl⟩ := hD
  let Ainv := (Aₑ.symm : X' →L[ℝ] X) ∘L fst ℝ X' Y'
  let Linv := Ainv.prod ((Dₑ.symm : Y' →L[ℝ] Y) ∘L (snd ℝ X' Y' - B ∘L Ainv))
  apply IsInvertible.of_inverse (g := Linv)
  · apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · simp [Linv, Ainv]
    · simp [Linv, Ainv]
  · apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · simp [Linv, Ainv]
    · simp [Linv, Ainv]

end TriangularJacobian

section CoordinateChanges

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A smooth coordinate change with invertible first derivative preserves regular criticality. -/
theorem regularCritical_comp_iff {V : Y → ℝ} {chart : X → Y} {x : X}
    (hV : ContDiffAt ℝ 2 V (chart x)) (hChart : ContDiffAt ℝ 2 chart x)
    (hInv : (fderiv ℝ chart x).IsInvertible) :
    (fderiv ℝ (V ∘ chart) x = 0 ∧ (fderiv ℝ (fderiv ℝ (V ∘ chart)) x).IsInvertible) ↔
      (fderiv ℝ V (chart x) = 0 ∧ (fderiv ℝ (fderiv ℝ V) (chart x)).IsInvertible) := by
  obtain ⟨L, hL⟩ := hInv
  let dual := L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hEvent : fderiv ℝ (V ∘ chart) =ᶠ[𝓝 x]
      fun z => fderiv ℝ V (chart z) ∘L fderiv ℝ chart z := by
    filter_upwards [hChart.eventually (by simp), hChart.continuousAt.eventually (hV.eventually (by simp))]
      with z hC hW
    exact ((hW.differentiableAt (by simp)).hasFDerivAt.comp z
      (hC.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hGradient : fderiv ℝ (V ∘ chart) x = dual (fderiv ℝ V (chart x)) := by
    rw [hEvent.eq_of_nhds, ← hL]
    rfl
  have hHessian (hZero : fderiv ℝ V (chart x) = 0) :
      fderiv ℝ (fderiv ℝ (V ∘ chart)) x =
        (dual : (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) ∘L
          (fderiv ℝ (fderiv ℝ V) (chart x) ∘L (L : X →L[ℝ] Y)) := by
    have hV' := ((hV.fderiv_right_succ (n := 1)).differentiableAt_one.hasFDerivAt.comp x
      (hChart.differentiableAt (by simp)).hasFDerivAt)
    have hChart' := (hChart.fderiv_right_succ (n := 1)).differentiableAt_one.hasFDerivAt
    rw [hEvent.fderiv_eq (𝕜 := ℝ)]
    change fderiv ℝ (fun y => (fderiv ℝ V ∘ chart) y ∘L fderiv ℝ chart y) x = _
    rw [(hV'.clm_comp hChart').fderiv, Function.comp_apply, hZero, ← hL]
    simp only [map_zero, zero_comp, zero_add]
    rfl
  constructor
  · intro ⟨hGrad, hHess⟩
    have hZero : fderiv ℝ V (chart x) = 0 := dual.injective (by simpa only [map_zero, hGradient] using hGrad)
    exact ⟨hZero, by simpa only [hHessian hZero, isInvertible_equiv_comp, isInvertible_comp_equiv] using hHess⟩
  · intro ⟨hZero, hHess⟩
    exact ⟨by simp only [hGradient, hZero, map_zero],
      by simpa only [hHessian hZero, isInvertible_equiv_comp, isInvertible_comp_equiv] using hHess⟩

end CoordinateChanges

section ScaledStationarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The two components of a covector on the axial and transverse coordinates. -/
noncomputable def splitCovector (L : (ℝ × E) →L[ℝ] ℝ) : ℝ × (E →L[ℝ] ℝ) :=
  (L (1, 0), L ∘L inr ℝ ℝ E)

/-- The scaled stationary equations for a lifted potential with an `ε³` penalty remainder. -/
noncomputable def scaledSystem (U : ℝ × E → ℝ) (R : ℝ × (ℝ × E) → ℝ)
    (p : ℝ × (ℝ × E)) : ℝ × (E →L[ℝ] ℝ) :=
  let dU := splitCovector (fderiv ℝ U p.2)
  let dR := splitCovector (partialJacobian R p)
  (2 * (p.2.1 - p.1) + p.1 ^ 2 * dU.1 + p.1 ^ 3 * dR.1, dU.2 + p.1 • dR.2)

omit [CompleteSpace E] in
private theorem scaledSystem_contDiffAt {U : ℝ × E → ℝ} {R : ℝ × (ℝ × E) → ℝ} {x : E}
    (hU : ContDiffAt ℝ 2 U (0, x)) (hR : ContDiffAt ℝ 2 R (0, 0, x)) :
    ContDiffAt ℝ 1 (scaledSystem U R) (0, 0, x) := by
  have hDU : ContDiffAt ℝ 1 (fun p : ℝ × (ℝ × E) => fderiv ℝ U p.2) (0, 0, x) :=
    (hU.fderiv_right_succ (n := 1)).comp (0, 0, x) contDiffAt_snd
  have hDR : ContDiffAt ℝ 1 (partialJacobian R) (0, 0, x) :=
    (hR.fderiv_right_succ (n := 1)).clm_comp contDiffAt_const
  unfold scaledSystem splitCovector
  fun_prop

private theorem twoMul_isInvertible : ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  apply IsInvertible.of_inverse (g := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro x
    norm_num [smul_eq_mul, ← mul_assoc]
  · apply ContinuousLinearMap.ext
    intro x
    norm_num [smul_eq_mul, ← mul_assoc]

omit [CompleteSpace E] in
/-- The base state Jacobian is block lower triangular with axial block `2` and
the Hessian of the physical slice as transverse block. -/
theorem scaledSystem_baseJacobian {U : ℝ × E → ℝ} (R : ℝ × (ℝ × E) → ℝ) {x : E}
    (hU : ContDiffAt ℝ 2 U (0, x)) :
    ∃ B : ℝ →L[ℝ] (E →L[ℝ] ℝ),
      fderiv ℝ (fun z => scaledSystem U R (0, z)) (0, x) =
        (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘L fst ℝ ℝ E).prod
          (B ∘L fst ℝ ℝ E + (fderiv ℝ (fun y => fderiv ℝ (fun w => U (0, w)) y) x) ∘L snd ℝ ℝ E) := by
  let G := partialJacobian U
  have hG : ContDiffAt ℝ 1 G (0, x) :=
    (hU.fderiv_right_succ (n := 1)).clm_comp contDiffAt_const
  let D := fderiv ℝ G (0, x)
  refine ⟨D ∘L inl ℝ ℝ E, ?_⟩
  have hSlice : (fun z => scaledSystem U R (0, z)) = fun z : ℝ × E => (2 * z.1, G z) := by
    funext z
    simp [scaledSystem, splitCovector, G, partialJacobian]
  have hAxial : HasFDerivAt (fun z : ℝ × E => 2 * z.1)
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘L fst ℝ ℝ E) (0, x) := by
    exact (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘L fst ℝ ℝ E).hasFDerivAt
  rw [hSlice, (hAxial.prodMk hG.differentiableAt_one.hasFDerivAt).fderiv]
  have hEvent : (fun y => G (0, y)) =ᶠ[𝓝 x] (fun y => fderiv ℝ (fun w => U (0, w)) y) := by
    have hCont : ContinuousAt (fun y : E => ((0 : ℝ), y)) x := by fun_prop
    filter_upwards [hCont.tendsto.eventually (hU.eventually (by simp))] with y hy
    exact (fderiv_slice_eq_partialJacobian (hy.differentiableAt (by simp))).symm
  have hTrans := hEvent.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_slice_eq_partialJacobian hG.differentiableAt_one] at hTrans
  change D ∘L inr ℝ ℝ E = _ at hTrans
  rw [← hTrans]
  congr 1
  apply ContinuousLinearMap.ext
  intro z
  change D z = D (z.1, 0) + D (0, z.2)
  rw [← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- A regular physical zero yields a local branch of regular zeros of the scaled system. -/
theorem exists_scaledSystem_regular_branch {U : ℝ × E → ℝ} {R : ℝ × (ℝ × E) → ℝ} {x : E}
    (hU : ContDiffAt ℝ 2 U (0, x)) (hR : ContDiffAt ℝ 2 R (0, 0, x))
    (hCrit : fderiv ℝ (fun y => U (0, y)) x = 0)
    (hHess : (fderiv ℝ (fun y => fderiv ℝ (fun w => U (0, w)) y) x).IsInvertible) :
    ∃ b : ℝ → ℝ × E, b 0 = (0, x) ∧ ContDiffAt ℝ 1 b 0 ∧
      ∀ᶠ ε in 𝓝 0, scaledSystem U R (ε, b ε) = 0 ∧
        (fderiv ℝ (fun z => scaledSystem U R (ε, z)) (b ε)).IsInvertible := by
  have hSmooth := scaledSystem_contDiffAt hU hR
  apply exists_regular_implicitBranch hSmooth le_rfl
  · have hG := fderiv_slice_eq_partialJacobian (hU.differentiableAt (by simp))
    rw [hCrit] at hG
    simp only [partialJacobian] at hG
    simp [scaledSystem, splitCovector, ← hG]
  · rw [← fderiv_slice_eq_partialJacobian hSmooth.differentiableAt_one]
    obtain ⟨B, hBlock⟩ := scaledSystem_baseJacobian R hU
    rw [hBlock]
    exact isInvertible_blockLowerTriangular B twoMul_isInvertible hHess

private noncomputable def splitCovectorEquiv : ((ℝ × E) →L[ℝ] ℝ) ≃L[ℝ] ℝ × (E →L[ℝ] ℝ) := by
  let forward := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).prod
    ((compL ℝ E (ℝ × E) ℝ).flip (inr ℝ ℝ E))
  let backward := ((fst ℝ ℝ (E →L[ℝ] ℝ)).smulRight (fst ℝ ℝ E)) +
    ((compL ℝ (ℝ × E) E ℝ).flip (snd ℝ ℝ E)) ∘L snd ℝ ℝ (E →L[ℝ] ℝ)
  refine ContinuousLinearEquiv.equivOfInverse' forward backward ?_ ?_
  · apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · change p.1 * 1 + p.2 0 = p.1
      simp
    · apply ContinuousLinearMap.ext
      intro y
      change p.1 * 0 + p.2 y = p.2 y
      simp
  · apply ContinuousLinearMap.ext
    intro L
    apply ContinuousLinearMap.ext
    intro z
    change L (1, 0) * z.1 + L (0, z.2) = L z
    rw [mul_comm (L (1, 0)) z.1, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)

private noncomputable def scaleCovectorEquiv (ε : ℝ) (hε : ε ≠ 0) :
    ((ℝ × E) →L[ℝ] ℝ) ≃L[ℝ] ℝ × (E →L[ℝ] ℝ) :=
  splitCovectorEquiv.trans ((ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (ε ^ 2) (pow_ne_zero _ hε))).prodCongr (ContinuousLinearEquiv.refl ℝ _))

omit [CompleteSpace E] in
private theorem scaleCovectorEquiv_apply (ε : ℝ) (hε : ε ≠ 0) (L : (ℝ × E) →L[ℝ] ℝ) :
    scaleCovectorEquiv ε hε L = (ε ^ 2 * L (1, 0), L ∘L inr ℝ ℝ E) := by
  change (L (1, 0) * ε ^ 2, L ∘L inr ℝ ℝ E) = _
  rw [mul_comm (L (1, 0))]

/-- Lifted potential with penalty scale `ε⁻²` and a cubic-step penalty remainder. -/
noncomputable def correctedPotential (U : ℝ × E → ℝ) (R : ℝ × (ℝ × E) → ℝ)
    (ε : ℝ) (z : ℝ × E) : ℝ := U z + (z.1 - ε) ^ 2 / ε ^ 2 + ε * R (ε, z)

omit [CompleteSpace E] in
private theorem scaledSystem_eq_correctedPotential_fderiv {U : ℝ × E → ℝ}
    {R : ℝ × (ℝ × E) → ℝ} {ε : ℝ} {z : ℝ × E} (hε : ε ≠ 0)
    (hU : DifferentiableAt ℝ U z) (hR : DifferentiableAt ℝ R (ε, z)) :
    scaledSystem U R (ε, z) = scaleCovectorEquiv ε hε (fderiv ℝ (correctedPotential U R ε) z) := by
  have hPenalty : HasFDerivAt (fun w : ℝ × E => (w.1 - ε) ^ 2 / ε ^ 2)
      ((2 * (z.1 - ε) / ε ^ 2) • fst ℝ ℝ E) z := by
    have h := ((((fst ℝ ℝ E).hasFDerivAt (x := z)).sub_const ε).pow 2).const_smul (ε ^ 2)⁻¹
    have hFunction : (fun w : ℝ × E => (w.1 - ε) ^ 2 / ε ^ 2) =
        (ε ^ 2)⁻¹ • (fun w => ((fst ℝ ℝ E) w - ε) ^ 2) := by
      funext w
      change (w.1 - ε) ^ 2 / ε ^ 2 = (ε ^ 2)⁻¹ * (w.1 - ε) ^ 2
      ring
    rw [hFunction]
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  have hRslice : HasFDerivAt (fun w => R (ε, w)) (partialJacobian R (ε, z)) z :=
    hR.hasFDerivAt.comp z ((hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z))
  have hDerivative : fderiv ℝ (correctedPotential U R ε) z =
      (fderiv ℝ U z + (2 * (z.1 - ε) / ε ^ 2) • fst ℝ ℝ E) + ε • partialJacobian R (ε, z) :=
    ((hU.hasFDerivAt.add hPenalty).add (hRslice.const_smul ε)).fderiv
  rw [scaleCovectorEquiv_apply, hDerivative]
  unfold scaledSystem splitCovector
  apply Prod.ext
  · simp [smul_eq_mul]
    field_simp [hε]
    ring
  · apply ContinuousLinearMap.ext
    intro w
    simp

omit [CompleteSpace E] in
private theorem exists_axial_correction {U : ℝ × E → ℝ} {R : ℝ × (ℝ × E) → ℝ}
    {x : E} (hU : ContDiffAt ℝ 2 U (0, x)) (hR : ContDiffAt ℝ 2 R (0, 0, x))
    {b : ℝ → ℝ × E} (hb : b 0 = (0, x)) (hbCont : ContinuousAt b 0)
    (hZero : ∀ᶠ ε in 𝓝 0, scaledSystem U R (ε, b ε) = 0) :
    ∃ c : ℝ → ℝ, ContinuousAt c 0 ∧ ∀ᶠ ε in 𝓝 0, (b ε).1 = ε + ε ^ 2 * c ε := by
  let dU (ε : ℝ) := (fderiv ℝ U (b ε)) (1, 0)
  let dR (ε : ℝ) := (partialJacobian R (ε, b ε)) (1, 0)
  let c (ε : ℝ) := -(dU ε + ε * dR ε) / 2
  have hPath : ContinuousAt (fun ε : ℝ => (ε, b ε)) 0 := continuousAt_id.prodMk hbCont
  have hDU : ContinuousAt dU 0 := by
    have h := (hU.continuousAt_fderiv (by simp)).comp_of_eq hbCont hb
    exact h.clm_apply continuousAt_const
  have hDR : ContinuousAt dR 0 := by
    have h : ContinuousAt (partialJacobian R) (0, 0, x) :=
      (hR.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
    have hComp := h.comp_of_eq hPath (by simp only [hb])
    exact hComp.clm_apply continuousAt_const
  refine ⟨c, ?_, ?_⟩
  · unfold c
    fun_prop
  · filter_upwards [hZero] with ε hε
    have hAxial := congrArg Prod.fst hε
    change 2 * ((b ε).1 - ε) + ε ^ 2 * dU ε + ε ^ 3 * dR ε = 0 at hAxial
    unfold c
    linear_combination hAxial / 2

/-- Regular critical points persist for the corrected penalized potentials on the punctured
parameter neighborhood. The axial coordinate differs from the parameter by a quadratic
factor times a continuous function. -/
theorem exists_correctedPotential_regular_branch {U : ℝ × E → ℝ}
    {R : ℝ × (ℝ × E) → ℝ} {x : E} (hU : ContDiffAt ℝ 2 U (0, x))
    (hR : ContDiffAt ℝ 2 R (0, 0, x)) (hCrit : fderiv ℝ (fun y => U (0, y)) x = 0)
    (hHess : (fderiv ℝ (fun y => fderiv ℝ (fun w => U (0, w)) y) x).IsInvertible) :
    ∃ b : ℝ → ℝ × E, b 0 = (0, x) ∧ ContDiffAt ℝ 1 b 0 ∧
      (∃ c : ℝ → ℝ, ContinuousAt c 0 ∧ ∀ᶠ ε in 𝓝 0, (b ε).1 = ε + ε ^ 2 * c ε) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℝ), fderiv ℝ (correctedPotential U R ε) (b ε) = 0 ∧
        (fderiv ℝ (fderiv ℝ (correctedPotential U R ε)) (b ε)).IsInvertible) := by
  obtain ⟨b, hb, hSmooth, hBranch⟩ := exists_scaledSystem_regular_branch hU hR hCrit hHess
  have hPath : Tendsto (fun ε => (ε, b ε)) (𝓝 0) (𝓝 (0, 0, x)) := by
    simpa only [id_eq, hb] using (continuousAt_id.prodMk hSmooth.continuousAt).tendsto
  have hBranchU : ∀ᶠ ε in 𝓝 0, ContDiffAt ℝ 2 U (b ε) := by
    have hB : Tendsto b (𝓝 0) (𝓝 (0, x)) := by simpa only [hb] using hSmooth.continuousAt.tendsto
    exact hB.eventually (hU.eventually (by simp))
  have hBranchR : ∀ᶠ ε in 𝓝 0, ContDiffAt ℝ 2 R (ε, b ε) :=
    hPath.eventually (hR.eventually (by simp))
  have hNonzero : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := by
    change ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ∈ ({0} : Set ℝ)ᶜ
    exact self_mem_nhdsWithin
  refine ⟨b, hb, hSmooth, exists_axial_correction hU hR hb hSmooth.continuousAt
    (hBranch.mono fun _ h => h.1), ?_⟩
  filter_upwards [hBranch.filter_mono nhdsWithin_le_nhds, hBranchU.filter_mono nhdsWithin_le_nhds,
    hBranchR.filter_mono nhdsWithin_le_nhds, hNonzero] with ε hεBranch hεU hεR hε
  let A := scaleCovectorEquiv (E := E) ε hε
  have hSection : ContinuousAt (fun z : ℝ × E => (ε, z)) (b ε) := by fun_prop
  have hEq : (fun z => scaledSystem U R (ε, z)) =ᶠ[𝓝 (b ε)] ⇑A ∘ fderiv ℝ (correctedPotential U R ε) := by
    filter_upwards [hεU.eventually (by simp), hSection.tendsto.eventually (hεR.eventually (by simp))]
      with z hZU hZR
    exact scaledSystem_eq_correctedPotential_fderiv hε (hZU.differentiableAt (by simp))
      (hZR.differentiableAt (by simp))
  constructor
  · apply A.injective
    simpa only [Function.comp_apply, map_zero, hεBranch.1] using hEq.eq_of_nhds.symm
  · have hEqDerivative := hEq.fderiv_eq (𝕜 := ℝ)
    rw [A.comp_fderiv] at hEqDerivative
    simpa only [hEqDerivative, isInvertible_equiv_comp] using hεBranch.2

/-- A finite family of distinct regular physical critical points gives one family of branches
that remains distinct and regular for the same sufficiently small positive parameter. -/
theorem exists_correctedPotential_regular_branches {ι : Type*} [Finite ι]
    {U : ℝ × E → ℝ} {R : ℝ × (ℝ × E) → ℝ} (x : ι → E) (hx : Function.Injective x)
    (hU : ∀ i, ContDiffAt ℝ 2 U (0, x i)) (hR : ∀ i, ContDiffAt ℝ 2 R (0, 0, x i))
    (hCrit : ∀ i, fderiv ℝ (fun y => U (0, y)) (x i) = 0)
    (hHess : ∀ i, (fderiv ℝ (fun y => fderiv ℝ (fun w => U (0, w)) y) (x i)).IsInvertible) :
    ∃ b : ι → ℝ → ℝ × E, ∃ c : ι → ℝ → ℝ,
      (∀ i, b i 0 = (0, x i) ∧ ContinuousAt (b i) 0 ∧ ContinuousAt (c i) 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective (fun i => (b i ε).2) ∧
        ∀ i, (b i ε).1 = ε + ε ^ 2 * c i ε ∧
          fderiv ℝ (correctedPotential U R ε) (b i ε) = 0 ∧
          (fderiv ℝ (fderiv ℝ (correctedPotential U R ε)) (b i ε)).IsInvertible := by
  have hEach (i : ι) := exists_correctedPotential_regular_branch (hU i) (hR i) (hCrit i) (hHess i)
  choose b hb hSmooth hAxial hBranch using hEach
  choose c hc hAxialEq using hAxial
  have hpunc : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ h => ne_of_gt h
  have hDistinct : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → (b i ε).2 ≠ (b j ε).2 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hAt : (b i 0).2 ≠ (b j 0).2 := by simpa only [hb] using fun h => hij (hx h)
      have hEvent := ((hSmooth i).continuousAt.snd.ne_iff_eventually_ne
        (hSmooth j).continuousAt.snd).mp hAt
      exact (hEvent.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  refine ⟨b, c, fun i => ⟨hb i, (hSmooth i).continuousAt, hc i⟩, ?_⟩
  filter_upwards [hDistinct, eventually_all.mpr (fun i => (hAxialEq i).filter_mono nhdsWithin_le_nhds),
    eventually_all.mpr (fun i => (hBranch i).filter_mono hpunc)] with ε hd ha hreg
  refine ⟨fun i j heq => Classical.byContradiction fun h => hd i j h heq, fun i => ⟨ha i, hreg i⟩⟩

end ScaledStationarity

end MaxwellRegularCriticalPersistence


namespace MaxwellLiftReduction

open Filter InnerProductSpace MaxwellPositiveBall MaxwellRegularCriticalPersistence
open scoped BigOperators Topology RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Ambient := ℝ × Space
abbrev BallSpace := WithLp 2 Ambient
abbrev CandidateIndex (n : ℕ) := Fin n ⊕ MaxwellLiftQuartic.Profile 3

theorem ballSpace_finrank : Module.finrank ℝ BallSpace = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ Ambient).finrank_eq]
  change Module.finrank ℝ (ℝ × Space) = 4
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- The product Euclidean ball has the standard four-dimensional Euclidean metric. -/
noncomputable def ballSpaceIsometry : BallSpace ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((stdOrthonormalBasis ℝ BallSpace).reindex (finCongr ballSpace_finrank)).repr

theorem card_candidateIndex (n : ℕ) : Fintype.card (CandidateIndex n) = n + 231 := by
  rw [Fintype.card_sum, Fintype.card_fin, MaxwellLiftQuartic.card_profile]
  rfl

/-- Physical Coulomb potential, with ordinary points taken away from every site. -/
noncomputable def coulomb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) : ℝ :=
  ∑ i, q i / ‖x - a i‖

/-- The spatial coordinates along, and transverse to, the paraboloid. -/
noncomputable def paraboloidChart (z : Ambient) : Ambient := (‖z.2‖ ^ 2 + z.1, z.2)

private noncomputable def paraboloidChartInv (z : Ambient) : Ambient := (z.1 - ‖z.2‖ ^ 2, z.2)

theorem paraboloidChart_contDiff : ContDiff ℝ 2 paraboloidChart := by
  have hNorm : ContDiff ℝ 2 (fun (z : Ambient) => ‖z.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  unfold paraboloidChart
  fun_prop

private theorem paraboloidChartInv_contDiff : ContDiff ℝ 2 paraboloidChartInv := by
  have hNorm : ContDiff ℝ 2 (fun (z : Ambient) => ‖z.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  unfold paraboloidChartInv
  fun_prop

theorem paraboloidChart_jacobian_invertible (z : Ambient) :
    (fderiv ℝ paraboloidChart z).IsInvertible := by
  have hForward : Differentiable ℝ paraboloidChart := paraboloidChart_contDiff.differentiable (by simp)
  have hBackward : Differentiable ℝ paraboloidChartInv := paraboloidChartInv_contDiff.differentiable (by simp)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := fderiv ℝ paraboloidChartInv (paraboloidChart z))
  · have hComp : paraboloidChart ∘ paraboloidChartInv = id := by
      funext y
      exact Prod.ext (by simp [paraboloidChart, paraboloidChartInv]) rfl
    have hInv : paraboloidChartInv (paraboloidChart z) = z := by
      exact Prod.ext (by simp [paraboloidChart, paraboloidChartInv]) rfl
    calc
      _ = fderiv ℝ (paraboloidChart ∘ paraboloidChartInv) (paraboloidChart z) := by
        rw [fderiv_comp _ (hForward _) (hBackward _), hInv]
      _ = _ := by rw [hComp, fderiv_id]
  · have hComp : paraboloidChartInv ∘ paraboloidChart = id := by
      funext y
      exact Prod.ext (by simp [paraboloidChart, paraboloidChartInv]) rfl
    rw [← fderiv_comp _ (hBackward _) (hForward _), hComp, fderiv_id]

noncomputable def originalLift {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (z : Ambient) : ℝ :=
  ∑ i, q i * (liftedProfileAffine (a i) z) ^ (-(1 / 2) : ℝ)

theorem profile_paraboloid (a x : Space) (s : ℝ) :
    liftedProfileAffine a (paraboloidChart (s, x)) = ‖x - a‖ ^ 2 + s := by
  rw [liftedProfileAffine_apply, liftedProfile, norm_sub_sq_real, real_inner_comm a x]
  unfold paraboloidChart
  ring

theorem originalLift_slice_eq_coulomb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) :
    (fun x => originalLift q a (paraboloidChart (0, x))) = coulomb q a := by
  funext x
  unfold originalLift coulomb
  apply Finset.sum_congr rfl
  intro i _
  rw [profile_paraboloid, add_zero, div_eq_mul_inv, ← Real.rpow_natCast_mul (norm_nonneg (x - a i))]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

/-- The `n` lifted physical profiles and the fixed collection of penalty profiles. -/
noncomputable def candidateProfile {n : ℕ} (a : Fin n → Space) (ε : ℝ) :
    CandidateIndex n → Ambient →ᵃ[ℝ] ℝ
  | .inl i => liftedProfileAffine (a i)
  | .inr j => MaxwellLiftQuartic.profileAffine (ε ^ 3) j

noncomputable def candidateStrength {n : ℕ} (q : Fin n → ℝ) (ε : ℝ) : CandidateIndex n → ℝ
  | .inl i => q i
  | .inr j => MaxwellLiftQuartic.profileCoefficient (ε ^ 3) ε j / ε ^ 2

noncomputable def candidatePotential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (ε : ℝ)
    (z : Ambient) : ℝ :=
  ∑ i, candidateStrength q ε i * (candidateProfile a ε i z) ^ (-(1 / 2) : ℝ)

theorem candidatePotential_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (ε : ℝ) (z : Ambient) :
    candidatePotential q a ε z = originalLift q a z + MaxwellLiftQuartic.approximant (ε ^ 3) ε z / ε ^ 2 := by
  unfold candidatePotential originalLift
  rw [Fintype.sum_sum_type, MaxwellLiftQuartic.approximant_eq_sum, Finset.sum_div]
  simp only [candidateStrength, candidateProfile]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem affine_contDiff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →ᵃ[ℝ] Y) : ContDiff ℝ 2 A := by
  rw [A.decomp]
  exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const

private theorem affineEquiv_fderiv_invertible {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X ≃ᵃ[ℝ] Y) (x : X) : (fderiv ℝ A x).IsInvertible := by
  let L := A.linear.toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  change (L : X →L[ℝ] Y) = fderiv ℝ A.toAffineMap x
  rw [A.toAffineMap.decomp]
  exact ((L : X →L[ℝ] Y).hasFDerivAt.add_const (A 0)).fderiv.symm

private theorem affine_sum_contDiffAt {X κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] {z : X} (q : κ → ℝ) (L : κ → X →ᵃ[ℝ] ℝ)
    (hPos : ∀ i, 0 < L i z) :
    ContDiffAt ℝ 2 (fun y => ∑ i, q i * (L i y) ^ (-(1 / 2) : ℝ)) z := by
  apply ContDiffAt.sum
  intro i _
  exact ContDiffAt.const_smul (q i) (((affine_contDiff (L i)).contDiffAt).rpow_const_of_ne (hPos i).ne')

private theorem U_contDiffAt_of_ordinary {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    {x : Space} (hAway : ∀ i, x ≠ a i) : ContDiffAt ℝ 2 (originalLift q a ∘ paraboloidChart) (0, x) := by
  have hPos (i : Fin n) : 0 < liftedProfileAffine (a i) (paraboloidChart (0, x)) := by
    rw [profile_paraboloid, add_zero]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hAway i))) _
  exact (affine_sum_contDiffAt q (fun i => liftedProfileAffine (a i)) hPos).comp (0, x)
    paraboloidChart_contDiff.contDiffAt

private theorem candidate_pulled_eq_corrected {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    {R : ℝ × Ambient → ℝ} (hR : ∀ ε ≠ 0, ∀ z,
      (MaxwellLiftQuartic.approximant (ε ^ 3) ε z - (z.1 - ‖z.2‖ ^ 2 - ε) ^ 2) / ε ^ 2 = ε * R (ε, z))
    {ε : ℝ} (hε : ε ≠ 0) :
    candidatePotential q a ε ∘ paraboloidChart =
      correctedPotential (originalLift q a ∘ paraboloidChart) (fun p => R (p.1, paraboloidChart p.2)) ε := by
  funext z
  rw [Function.comp_apply, candidatePotential_eq]
  have h := hR ε hε (paraboloidChart z)
  simp only [paraboloidChart, add_sub_cancel_left, sub_div] at h
  simp only [correctedPotential, Function.comp_apply, paraboloidChart]
  linarith

/-- Every finite sample of distinct ordinary regular spatial Coulomb critical points injects
into regular critical points of one strictly positive-profile affine sum on the unit ball.
The profile index has exactly `n + 231` elements. -/
theorem finite_regular_sample_lifts {n : ℕ} {ι : Type*} [Fintype ι]
    (q : Fin n → ℝ) (a : Fin n → Space) (x : ι → Space) (hx : Function.Injective x)
    (hAway : ∀ i j, x i ≠ a j) (hCritical : ∀ i, fderiv ℝ (coulomb q a) (x i) = 0)
    (hRegular : ∀ i, (fderiv ℝ (fderiv ℝ (coulomb q a)) (x i)).IsInvertible) :
    ∃ (q' : CandidateIndex n → ℝ) (L : CandidateIndex n → BallSpace →ᵃ[ℝ] ℝ) (b' : ι ↪ BallSpace),
      (∀ y ∈ Metric.closedBall 0 1, ∀ j, 0 < L j y) ∧
      ∀ i, b' i ∈ Metric.ball 0 1 ∧
        let V (y : BallSpace) := ∑ j, q' j * (L j y) ^ (-(1 / 2) : ℝ)
        fderiv ℝ V (b' i) = 0 ∧ (fderiv ℝ (fderiv ℝ V) (b' i)).IsInvertible := by
  obtain ⟨R, hR, hREq⟩ := MaxwellLiftQuartic.approximant_cubic_step_remainder 3
  let U := originalLift q a ∘ paraboloidChart
  let D (p : ℝ × Ambient) := R (p.1, paraboloidChart p.2)
  have hD (i : ι) : ContDiffAt ℝ 2 D (0, 0, x i) := by
    have hChart : ContDiff ℝ 2 (fun p : ℝ × Ambient => (p.1, paraboloidChart p.2)) :=
      contDiff_fst.prodMk (paraboloidChart_contDiff.comp contDiff_snd)
    exact (hR (paraboloidChart (0, x i))).contDiffAt.comp (0, 0, x i) hChart.contDiffAt
  have hEq : (fun y => U (0, y)) = coulomb q a := originalLift_slice_eq_coulomb q a
  obtain ⟨b, c, hOrigin, hBranch⟩ := exists_correctedPotential_regular_branches x hx
    (U := U) (R := D) (fun i => U_contDiffAt_of_ordinary q a (hAway i)) hD
    (fun i => by simpa only [hEq] using hCritical i) (fun i => by simpa only [hEq] using hRegular i)
  let bound := 1 + ∑ i, ‖x i‖ ^ 2
  let C := 2 * (bound + 2) ^ 2 + 2
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (bound + 2)]
  have hCsize : 2 * (bound + 2) ^ 2 < C := by dsimp [C]; linarith
  have hMarksBound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ‖(b i ε).2‖ ^ 2 ≤ bound := by
    refine (eventually_all.mpr fun i => ?_).filter_mono nhdsWithin_le_nhds
    have hStart : ‖(b i 0).2‖ ^ 2 < bound := by
      rw [(hOrigin i).1]
      have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖x j‖)
        (Finset.mem_univ i)
      dsimp [bound]
      linarith
    have hCont : ContinuousAt (fun ε : ℝ => ‖(b i ε).2‖ ^ 2) 0 :=
      ((hOrigin i).2.1.snd.norm).pow 2
    exact (hCont.eventually_lt continuousAt_const hStart).mono fun _ h => h.le
  have hAxialNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, - (1 / 2 : ℝ) ≤ ε * c i ε ∧ ε * c i ε ≤ 1 := by
    refine (eventually_all.mpr fun i => ?_).filter_mono nhdsWithin_le_nhds
    have hCont : ContinuousAt (fun ε : ℝ => ε * c i ε) 0 := continuousAt_id.mul (hOrigin i).2.2
    have hLo : ∀ᶠ ε : ℝ in 𝓝 0, - (1 / 2 : ℝ) < ε * c i ε :=
      continuousAt_const.eventually_lt hCont (by norm_num)
    have hHi : ∀ᶠ ε : ℝ in 𝓝 0, ε * c i ε < 1 :=
      hCont.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [hLo, hHi] with ε hl hh
    exact ⟨hl.le, hh.le⟩
  have hPenalty := eventually_cubic_difference_profiles_lower_bound
    (fun p : MaxwellLiftQuartic.Profile 3 => MaxwellLiftQuartic.form p.1) (fun p => p.2.val) hC
  have hSmall : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 := continuousAt_id.eventually_lt continuousAt_const zero_lt_one
  have hPositive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hCommon := hBranch.and (hMarksBound.and (hAxialNear.and
    (hPenalty.and ((hSmall.filter_mono nhdsWithin_le_nhds).and hPositive))))
  obtain ⟨ε, hData, hBound, hAxial, hPenaltyPos, hε1, hε⟩ := hCommon.exists
  let M := C / ε
  have hM : 0 < M := div_pos (zero_lt_one.trans_le hC) hε
  let A : Ambient ≃ᵃ[ℝ] BallSpace := ballChart M ε hM
  let B (i : ι) := A (paraboloidChart (b i ε))
  let L (j : CandidateIndex n) := (candidateProfile a ε j).comp A.symm.toAffineMap
  let V (y : BallSpace) := ∑ j, candidateStrength q ε j * (L j y) ^ (-(1 / 2) : ℝ)
  have hV : V = candidatePotential q a ε ∘ A.symm := by
    funext y
    simp only [V, L, candidatePotential, Function.comp_apply, AffineMap.comp_apply,
      AffineEquiv.coe_toAffineMap]
  have hInside (i : ι) : ellipsoidLevel M ε (paraboloidChart (b i ε)).1 (paraboloidChart (b i ε)).2 < 1 := by
    have hLower : ε / 2 ≤ (b i ε).1 := by
      rw [(hData.2 i).1]
      nlinarith only [mul_le_mul_of_nonneg_left (hAxial i).1 hε.le]
    have hUpper : (b i ε).1 ≤ 2 * ε := by
      rw [(hData.2 i).1]
      nlinarith only [mul_le_mul_of_nonneg_left (hAxial i).2 hε.le]
    exact ellipsoidLevel_lt_one_of_layer hε hε1.le (hBound i) hCsize hLower hUpper
  have hClosed (z : Ambient) (hz : ellipsoidLevel M ε z.1 z.2 ≤ 1) (j : CandidateIndex n) :
      0 < candidateProfile a ε j z := by
    rcases j with i | p
    · rw [candidateProfile, liftedProfileAffine_apply]
      exact (by positivity : 0 < ε / 4).trans_le (profile_lower_bound hM hz (a i))
    · rw [candidateProfile, MaxwellLiftQuartic.profileAffine_apply]
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hPenaltyPos z hz p)
  let emb : ι ↪ BallSpace := ⟨B, fun i j heq => by
    have hEqPoints : paraboloidChart (b i ε) = paraboloidChart (b j ε) := A.injective heq
    have hProjected := congrArg (fun z : Ambient => z.2) hEqPoints
    exact hData.1 hProjected⟩
  refine ⟨candidateStrength q ε, L, emb, ?_, ?_⟩
  · intro y hy j
    have hNorm : ‖A (A.symm y)‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [ballChart_apply hM] at hNorm
    have hLevel : ellipsoidLevel M ε (A.symm y).1 (A.symm y).2 ≤ 1 := by
      rw [← norm_sq_ballCoordinate hM]
      nlinarith [norm_nonneg (ballCoordinate M ε (A.symm y).1 (A.symm y).2)]
    exact hClosed (A.symm y) hLevel j
  · intro i
    have hInterior : B i ∈ Metric.ball 0 1 := by
      change A (paraboloidChart (b i ε)) ∈ Metric.ball 0 1
      rw [ballChart_apply hM, Metric.mem_ball, dist_zero_right]
      have hSq := hInside i
      rw [← norm_sq_ballCoordinate hM] at hSq
      nlinarith [sq_nonneg (‖ballCoordinate M ε (paraboloidChart (b i ε)).1 (paraboloidChart (b i ε)).2‖ - 1)]
    refine ⟨hInterior, ?_⟩
    have hCandidateSmooth : ContDiffAt ℝ 2 (candidatePotential q a ε) (paraboloidChart (b i ε)) :=
      affine_sum_contDiffAt (candidateStrength q ε) (candidateProfile a ε) (hClosed _ (hInside i).le)
    have hPull := (regularCritical_comp_iff hCandidateSmooth paraboloidChart_contDiff.contDiffAt
      (paraboloidChart_jacobian_invertible (b i ε))).mp
      (by rw [candidate_pulled_eq_corrected q a hREq hε.ne']; exact (hData.2 i).2)
    have hAt : A.symm (B i) = paraboloidChart (b i ε) := A.symm_apply_apply _
    have hSmooth : ContDiffAt ℝ 2 (candidatePotential q a ε) (A.symm (B i)) := hAt.symm ▸ hCandidateSmooth
    have hCmap : ContDiffAt ℝ 2 A.symm (B i) := (affine_contDiff A.symm.toAffineMap).contDiffAt
    change fderiv ℝ V (B i) = 0 ∧ (fderiv ℝ (fderiv ℝ V) (B i)).IsInvertible
    rw [hV]
    have hBall := (regularCritical_comp_iff hSmooth hCmap (affineEquiv_fderiv_invertible A.symm (B i))).mpr
      (by simpa only [hAt] using hPull)
    exact hBall

end MaxwellLiftReduction


/- # Derivative and Hessian forms of the Maxwell hypotheses -/

namespace MaxwellLiftCompatibility

open InnerProductSpace
open scoped Gradient

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem fderiv_zero_iff_gradient_zero (V : Space → ℝ) (x : Space) :
    fderiv ℝ V x = 0 ↔ ∇ V x = 0 := by
  constructor
  · intro h
    apply (toDual ℝ Space).injective
    rw [toDual_gradient, h, map_zero]
  · intro h
    rw [← toDual_gradient (f := V) (x := x), h, map_zero]

theorem hasNondegenerateHessianAt_iff_isInvertible (V : Space → ℝ) (x : Space) :
    Arxiv.«2607.27197».HasNondegenerateHessianAt V x ↔
      (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let H := fderiv ℝ (fderiv ℝ V) x
  have hEval (v w : Space) : iteratedFDeriv ℝ 2 V x ![v, w] = H v w := by
    simp [iteratedFDeriv_two_apply, H]
  change (∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0) ↔ H.IsInvertible
  constructor
  · intro h
    have hKer (v : Space) (hv : H v = 0) : v = 0 := by
      by_contra hNe
      obtain ⟨w, hw⟩ := h v hNe
      exact hw (by simp [hEval, hv])
    have hInj : Function.Injective H := by
      intro u v huv
      apply sub_eq_zero.mp
      apply hKer
      rw [map_sub, huv, sub_self]
    let e := toDual ℝ Space
    let B := e.symm.toContinuousLinearMap.comp H
    have hB : Function.Injective B := e.symm.injective.comp hInj
    let L : Space ≃ₗ[ℝ] Space := LinearEquiv.ofBijective B.toLinearMap
      ⟨hB, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hB⟩
    have hBRep : L.toContinuousLinearEquiv.toContinuousLinearMap = B := by
      ext v
      rfl
    have hBInv : B.IsInvertible := by
      rw [← hBRep]
      exact ⟨L.toContinuousLinearEquiv, rfl⟩
    have hHRep : e.toContinuousLinearMap.comp B = H := by
      apply ContinuousLinearMap.ext
      intro v
      exact e.apply_symm_apply (H v)
    rw [← hHRep]
    exact (show e.toContinuousLinearMap.IsInvertible from ⟨e.toContinuousLinearEquiv, rfl⟩).comp hBInv
  · intro h v hv
    by_contra! hAll
    apply hv
    apply h.injective
    apply ContinuousLinearMap.ext
    intro w
    simpa [hEval, map_zero] using hAll w

end

end MaxwellLiftCompatibility


namespace MaxwellUnitSlopeReflection

open Filter InnerProductSpace
open scoped BigOperators Topology RealInnerProductSpace

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A normalized affine-power sum. -/
noncomputable def potential {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (x : E) : ℝ := ∑ i, q i * (1 - L i x) ^ p

private theorem hasFDerivAt_power (L : E →L[ℝ] ℝ) (p : ℝ) (x : E) (hx : 0 < 1 - L x) :
    HasFDerivAt (fun y => (1 - L y) ^ p) ((-p * (1 - L x) ^ (p - 1)) • L) x := by
  refine ((L.hasFDerivAt.const_sub (1 : ℝ)).rpow_const (p := p) (Or.inl hx.ne')).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  simp [smul_eq_mul]

private theorem hasFDerivAt_powerGradient (L : E →L[ℝ] ℝ) (p : ℝ) (x : E)
    (hx : 0 < 1 - L x) :
    HasFDerivAt (fun y => (-p * (1 - L y) ^ (p - 1)) • L)
      ((p * (p - 1) * (1 - L x) ^ (p - 2)) • (L.smulRight L)) x := by
  have hCoeff := (hasFDerivAt_power L (p - 1) x hx).const_smul (-p)
  have hPow : p - 1 - 1 = p - 2 := by ring
  refine (hCoeff.smul_const L).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp [hPow, smul_eq_mul]
  ring

/-- The derivative of the sum at a point where its affine profiles are positive. -/
theorem fderiv_potential {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (x : E) (hx : ∀ i, 0 < 1 - L i x) :
    fderiv ℝ (potential p q L) x = ∑ i, (q i * (-p * (1 - L i x) ^ (p - 1))) • L i := by
  have hTerm (i : ι) : HasFDerivAt (fun y => q i * (1 - L i y) ^ p)
      ((q i * (-p * (1 - L i x) ^ (p - 1))) • L i) x := by
    simpa only [Pi.smul_def, smul_eq_mul, smul_smul] using
      (hasFDerivAt_power (L i) p x (hx i)).const_smul (q i)
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)).fderiv

/-- The Hessian is a weighted sum of the squares of the slope covectors. -/
theorem fderiv_fderiv_potential {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (x : E) (hx : ∀ i, 0 < 1 - L i x) :
    fderiv ℝ (fderiv ℝ (potential p q L)) x =
      ∑ i, (q i * (p * (p - 1) * (1 - L i x) ^ (p - 2))) • ((L i).smulRight (L i)) := by
  have hPositive (i : ι) : ∀ᶠ y in 𝓝 x, 0 < 1 - L i y :=
    (continuousAt_const.sub (L i).continuous.continuousAt).eventually (Ioi_mem_nhds (hx i))
  have hEvent : fderiv ℝ (potential p q L) =ᶠ[𝓝 x]
      fun y => ∑ i, (q i * (-p * (1 - L i y) ^ (p - 1))) • L i :=
    (eventually_all.mpr hPositive).mono fun y hy => fderiv_potential p q L y hy
  have hTerm (i : ι) : HasFDerivAt (fun y => (q i * (-p * (1 - L i y) ^ (p - 1))) • L i)
      ((q i * (p * (p - 1) * (1 - L i x) ^ (p - 2))) • ((L i).smulRight (L i))) x := by
    simpa only [Pi.smul_def, smul_smul] using
      (hasFDerivAt_powerGradient (L i) p x (hx i)).const_smul (q i)
  rw [hEvent.fderiv_eq (𝕜 := ℝ)]
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)).fderiv

end Derivatives

section Reflection

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Either sign of the new normal component. -/
noncomputable def reflectionCovector (L : E →L[ℝ] ℝ) (h : ℝ) (sign : Bool) :
    (E × ℝ) →L[ℝ] ℝ :=
  L ∘L ContinuousLinearMap.fst ℝ E ℝ + (if sign then h else -h) • ContinuousLinearMap.snd ℝ E ℝ

@[simp] theorem reflectionCovector_apply (L : E →L[ℝ] ℝ) (h : ℝ) (sign : Bool) (z : E × ℝ) :
    reflectionCovector L h sign z = L z.1 + (if sign then h else -h) * z.2 := rfl

/-- A reflection pair for each original covector, each with half its coefficient. -/
noncomputable def reflectedPotential (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    E × ℝ → ℝ :=
  potential p (fun i : ι × Bool => q i.1 / 2) (fun i => reflectionCovector (L i.1) (h i.1) i.2)

theorem reflectedPotential_reflection (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (x : E) (z : ℝ) : reflectedPotential p q L h (x, -z) = reflectedPotential p q L h (x, z) := by
  simp only [reflectedPotential, potential, Fintype.sum_prod_type, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_comm]

theorem reflectedPotential_slice (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) :
    reflectedPotential p q L h (x, 0) = potential p q L x := by
  simp only [reflectedPotential, potential, Fintype.sum_prod_type, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

/-- The normal-normal entry of the reflected Hessian on the symmetry plane. -/
noncomputable def normalCurvature (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (x : E) : ℝ := ∑ i, q i * (p * (p - 1) * (1 - L i x) ^ (p - 2)) * h i ^ 2

theorem fderiv_reflectedPotential_apply (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (x : E) (hx : ∀ i, 0 < 1 - L i x) (u : E × ℝ) :
    fderiv ℝ (reflectedPotential p q L h) (x, 0) u = fderiv ℝ (potential p q L) x u.1 := by
  have hPos (i : ι × Bool) : 0 < 1 - reflectionCovector (L i.1) (h i.1) i.2 (x, 0) := by
    simpa only [reflectionCovector_apply, mul_zero, add_zero] using hx i.1
  rw [reflectedPotential, fderiv_potential _ _ _ _ hPos, fderiv_potential _ _ _ _ hx]
  simp only [sum_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul]
  ring

/-- At the symmetry plane the mixed Hessian terms cancel exactly. -/
theorem fderiv_fderiv_reflectedPotential_apply (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (x : E) (hx : ∀ i, 0 < 1 - L i x) (u v : E × ℝ) :
    fderiv ℝ (fderiv ℝ (reflectedPotential p q L h)) (x, 0) u v =
      fderiv ℝ (fderiv ℝ (potential p q L)) x u.1 v.1 + normalCurvature p q L h x * u.2 * v.2 := by
  have hPos (i : ι × Bool) : 0 < 1 - reflectionCovector (L i.1) (h i.1) i.2 (x, 0) := by
    simpa only [reflectionCovector_apply, mul_zero, add_zero] using hx i.1
  rw [reflectedPotential, fderiv_fderiv_potential _ _ _ _ hPos, fderiv_fderiv_potential _ _ _ _ hx]
  simp only [normalCurvature, sum_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul]
  ring

end Reflection

section UnitSlopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal height that completes an interior slope to a unit vector. -/
noncomputable def normalHeight (a : E) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

noncomputable def unitSlope (a : E) (sign : Bool) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (a, if sign then normalHeight a else -normalHeight a)

omit [InnerProductSpace ℝ E] in
theorem normalHeight_sq (a : E) (ha : ‖a‖ ≤ 1) : normalHeight a ^ 2 = 1 - ‖a‖ ^ 2 := by
  apply Real.sq_sqrt
  have hSq : ‖a‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg a) ha 2
  exact sub_nonneg.mpr hSq

omit [InnerProductSpace ℝ E] in
/-- Both reflected slopes have unit Euclidean norm. -/
theorem norm_unitSlope (a : E) (ha : ‖a‖ ≤ 1) (sign : Bool) : ‖unitSlope a sign‖ = 1 := by
  have hSq : ‖unitSlope a sign‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖if sign then normalHeight a else -normalHeight a‖ ^ 2 = 1
    cases sign <;> simp only [Bool.false_eq_true, if_false, if_true, norm_neg, Real.norm_eq_abs,
      sq_abs, normalHeight_sq a ha] <;> ring
  nlinarith [norm_nonneg (unitSlope a sign), sq_nonneg (‖unitSlope a sign‖ - 1)]

theorem reflectionCovector_eq_inner (a : E) (sign : Bool) (z : E × ℝ) :
    reflectionCovector (innerSL ℝ a) (normalHeight a) sign z =
      inner ℝ (unitSlope a sign) (WithLp.toLp 2 z) := by
  simp [unitSlope, WithLp.prod_inner_apply, mul_comm]

end UnitSlopes

section QuadraticAvoidance

private theorem eventually_ne_zero_quadratic (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), a + b * t + c * t ^ 2 ≠ 0 := by
  have hPunctured : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := by
    change ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ
    exact self_mem_nhdsWithin
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using h
      filter_upwards [hPunctured] with t ht
      simpa only [zero_mul, zero_add] using mul_ne_zero hc (pow_ne_zero 2 ht)
    · have hCont : ContinuousAt (fun t : ℝ => b + c * t) 0 := by fun_prop
      have hEvent := (hCont.eventually_ne (by simpa using hb)).filter_mono
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      filter_upwards [hPunctured, hEvent] with t ht ht'
      have hEq : 0 + b * t + c * t ^ 2 = t * (b + c * t) := by ring
      exact hEq ▸ mul_ne_zero ht ht'
  · have hCont : ContinuousAt (fun t : ℝ => a + b * t + c * t ^ 2) 0 := by fun_prop
    exact (hCont.eventually_ne (by simpa using ha)).filter_mono nhdsWithin_le_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_nonzero_diagonal_of_symmetric (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ u v, H u v = H v u) (hNonzero : H ≠ 0) : ∃ v, H v v ≠ 0 := by
  by_contra! hDiag
  apply hNonzero
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := hDiag (u + v)
  simp only [map_add, add_apply, hDiag, zero_add, add_zero, hSym v u] at h
  simp only [zero_apply]
  linarith

/-- A single rank-one direction detects each of a finite family of nonzero symmetric forms. -/
theorem exists_common_nonzero_diagonal {κ : Type*} [Fintype κ] (H : κ → E →L[ℝ] E →L[ℝ] ℝ)
    (hSym : ∀ i u v, H i u v = H i v u) (hNonzero : ∀ i, H i ≠ 0) : ∃ v, ∀ i, H i v v ≠ 0 := by
  classical
  have hChoose (s : Finset κ) : ∃ v, ∀ i ∈ s, H i v v ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := exists_nonzero_diagonal_of_symmetric (H j) (hSym j) (hNonzero j)
      have hLine : Continuous (fun t : ℝ => v + t • w) := by fun_prop
      have hPrevious : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ s, H i (v + t • w) (v + t • w) ≠ 0 := by
        rw [eventually_all_finset]
        intro i hi
        have hCont : ContinuousAt (fun t : ℝ => H i (v + t • w) (v + t • w)) 0 :=
          ((H i).continuous.continuousAt.comp hLine.continuousAt).clm_apply hLine.continuousAt
        exact hCont.eventually_ne (by simpa using hv i hi)
      have hPolynomial (t : ℝ) : H j (v + t • w) (v + t • w) =
          H j v v + (H j v w + H j w v) * t + H j w w * t ^ 2 := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
      have hNew : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), H j (v + t • w) (v + t • w) ≠ 0 := by
        simpa only [hPolynomial] using eventually_ne_zero_quadratic (H j v v)
          (H j v w + H j w v) (H j w w) (Or.inr (Or.inr hw))
      obtain ⟨t, hPrev, hJ⟩ := ((hPrevious.filter_mono nhdsWithin_le_nhds).and hNew).exists
      refine ⟨v + t • w, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hJ
      · exact hPrev i hi
  obtain ⟨v, hv⟩ := hChoose Finset.univ
  exact ⟨v, fun i => hv i (Finset.mem_univ _)⟩

end QuadraticAvoidance

section NearbyChange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A self-adjoint rank-one perturbation of the identity. -/
noncomputable def rankOneChange (v : E) (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + t • ((innerSL ℝ v).smulRight v)

@[simp] theorem rankOneChange_apply (v : E) (t : ℝ) (x : E) :
    rankOneChange v t x = x + (t * inner ℝ v x) • v := by
  simp [rankOneChange, mul_smul]

private theorem rankOneChange_apply_apply (v : E) (s t : ℝ) (x : E) :
    rankOneChange v s (rankOneChange v t x) = rankOneChange v (s + t + s * t * ‖v‖ ^ 2) x := by
  simp only [rankOneChange_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    add_assoc, ← add_smul]
  congr 2
  ring

private noncomputable def inverseParameter (v : E) (t : ℝ) : ℝ := -t / (1 + t * ‖v‖ ^ 2)

noncomputable def rankOneEquiv (v : E) (t : ℝ) (ht : 1 + t * ‖v‖ ^ 2 ≠ 0) : E ≃L[ℝ] E := by
  refine ContinuousLinearEquiv.equivOfInverse' (rankOneChange v t)
    (rankOneChange v (inverseParameter v t)) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change rankOneChange v t (rankOneChange v (inverseParameter v t) x) = x
    rw [rankOneChange_apply_apply, show t + inverseParameter v t + t * inverseParameter v t * ‖v‖ ^ 2 = 0 by
      unfold inverseParameter
      field_simp [ht]
      ring]
    simp
  · apply ContinuousLinearMap.ext
    intro x
    change rankOneChange v (inverseParameter v t) (rankOneChange v t x) = x
    rw [rankOneChange_apply_apply, show inverseParameter v t + t + inverseParameter v t * t * ‖v‖ ^ 2 = 0 by
      unfold inverseParameter
      field_simp [ht]
      ring]
    simp

private theorem inner_rankOneChange (v a x : E) (t : ℝ) :
    inner ℝ (rankOneChange v t a) x = inner ℝ a (rankOneChange v t x) := by
  simp only [rankOneChange_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a v]
  ring

private theorem rankOneChange_norm_sq (v a : E) (t : ℝ) :
    ‖rankOneChange v t a‖ ^ 2 = ‖a‖ ^ 2 + (2 * t + t ^ 2 * ‖v‖ ^ 2) * (inner ℝ a v) ^ 2 := by
  rw [rankOneChange_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm v a]
  ring

private theorem profile_positive_of_norm_lt_one (a x : E) (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    0 < 1 - (innerSL ℝ a) x := by
  apply sub_pos.mpr
  change inner ℝ a x < 1
  exact (real_inner_le_norm a x).trans_lt ((mul_le_of_le_one_right (norm_nonneg a) hx.le).trans_lt ha)

variable {ι : Type*} [Fintype ι]

private noncomputable def normalSquared (p : ℝ) (q : ι → ℝ) (a c : ι → E) (x : E) : ℝ :=
  ∑ i, q i * (p * (p - 1) * (1 - (innerSL ℝ (a i)) x) ^ (p - 2)) * (1 - ‖c i‖ ^ 2)

private theorem normalSquared_rankOneChange (p : ℝ) (q : ι → ℝ) (a : ι → E) (x v : E)
    (hx : ∀ i, 0 < 1 - (innerSL ℝ (a i)) x) (t : ℝ) :
    normalSquared p q a (fun i => rankOneChange v t (a i)) x = normalSquared p q a a x -
      (2 * t + t ^ 2 * ‖v‖ ^ 2) *
        (fderiv ℝ (fderiv ℝ (potential p q (fun i => innerSL ℝ (a i))))) x v v := by
  rw [fderiv_fderiv_potential _ _ _ _ hx]
  simp only [normalSquared, sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rankOneChange_norm_sq, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    innerSL_apply_apply]
  ring

/-- One arbitrarily small invertible linear change makes the missing normal Hessian entries
avoid prescribed values, while keeping transformed slopes and points inside their balls. -/
theorem exists_nearby_change_avoiding {κ : Type*} [Fintype κ] [Nontrivial E]
    (p : ℝ) (q : ι → ℝ) (a : ι → E) (x : κ → E) (ha : ∀ i, ‖a i‖ < 1)
    (hx : ∀ j, ‖x j‖ < 1)
    (hHess : ∀ j, (fderiv ℝ (fderiv ℝ (potential p q (fun i => innerSL ℝ (a i)))) (x j)).IsInvertible)
    (target : κ → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (S : E ≃L[ℝ] E) (c : ι → E),
      ‖(S : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ < δ ∧
      (∀ i, ‖c i‖ < 1) ∧ (∀ i y, inner ℝ (c i) y = inner ℝ (a i) (S y)) ∧
      ∀ j, ‖S.symm (x j)‖ < 1 ∧
        normalCurvature p q (fun i => innerSL ℝ (c i)) (fun i => normalHeight (c i)) (S.symm (x j)) ≠ target j := by
  let H (j : κ) := fderiv ℝ (fderiv ℝ (potential p q (fun i => innerSL ℝ (a i)))) (x j)
  have hPos (j : κ) (i : ι) : 0 < 1 - (innerSL ℝ (a i)) (x j) :=
    profile_positive_of_norm_lt_one (a i) (x j) (ha i) (hx j)
  have hSym (j : κ) (u v : E) : H j u v = H j v u := by
    unfold H
    rw [fderiv_fderiv_potential _ _ _ _ (hPos j)]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hNonzero (j : κ) : H j ≠ 0 := by
    intro h
    have hInv : (H j).IsInvertible := hHess j
    rw [h] at hInv
    exact (not_subsingleton E) (ContinuousLinearMap.isInvertible_zero_iff.mp hInv).1
  obtain ⟨v, hv⟩ := exists_common_nonzero_diagonal H hSym hNonzero
  have hCont : Continuous (rankOneChange v) := by unfold rankOneChange; fun_prop
  have hDenCont : ContinuousAt (fun t : ℝ => 1 + t * ‖v‖ ^ 2) 0 := by fun_prop
  have hDen : ∀ᶠ t : ℝ in 𝓝 0, 1 + t * ‖v‖ ^ 2 ≠ 0 := hDenCont.eventually_ne (by simp)
  have hInverse : ContinuousAt (inverseParameter v) 0 := by
    unfold inverseParameter
    exact (continuousAt_id.neg).div hDenCont (by simp)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ‖rankOneChange v t - ContinuousLinearMap.id ℝ E‖ < δ := by
    have h : ContinuousAt (fun t : ℝ => ‖rankOneChange v t - ContinuousLinearMap.id ℝ E‖) 0 :=
      (hCont.continuousAt.sub continuousAt_const).norm
    exact h.eventually_lt continuousAt_const (by simpa [rankOneChange] using hδ)
  have hSlopes : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ‖rankOneChange v t (a i)‖ < 1 := by
    apply eventually_all.mpr
    intro i
    have h : ContinuousAt (fun t : ℝ => rankOneChange v t (a i)) 0 :=
      hCont.continuousAt.clm_apply continuousAt_const
    exact h.norm.eventually_lt continuousAt_const (by simpa using ha i)
  have hMarks : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, ‖rankOneChange v (inverseParameter v t) (x j)‖ < 1 := by
    apply eventually_all.mpr
    intro j
    have h : ContinuousAt (fun t : ℝ => rankOneChange v (inverseParameter v t) (x j)) 0 :=
      (hCont.continuousAt.comp hInverse).clm_apply continuousAt_const
    exact h.norm.eventually_lt continuousAt_const (by simpa [inverseParameter] using hx j)
  have hAvoid : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      ∀ j, normalSquared p q a (fun i => rankOneChange v t (a i)) (x j) - target j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    have hb : -2 * H j v v ≠ 0 := mul_ne_zero (by norm_num) (hv j)
    have hEvent := eventually_ne_zero_quadratic (normalSquared p q a a (x j) - target j)
      (-2 * H j v v) (-(‖v‖ ^ 2) * H j v v) (Or.inr (Or.inl hb))
    filter_upwards [hEvent] with t ht
    have hEq : normalSquared p q a (fun i => rankOneChange v t (a i)) (x j) - target j =
        (normalSquared p q a a (x j) - target j) + (-2 * H j v v) * t + (-(‖v‖ ^ 2) * H j v v) * t ^ 2 := by
      rw [normalSquared_rankOneChange p q a (x j) v (hPos j)]
      unfold H
      ring
    rwa [hEq]
  have hCommon := hAvoid.and (((hDen.and hNear).and (hSlopes.and hMarks)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, hAvoidt, ⟨hDent, hNeart⟩, hSlopest, hMarkst⟩ := hCommon.exists
  let S := rankOneEquiv v t hDent
  let c (i : ι) := rankOneChange v t (a i)
  refine ⟨S, c, hNeart, hSlopest, fun i y => inner_rankOneChange v (a i) y t, ?_⟩
  intro j
  refine ⟨hMarkst j, ?_⟩
  have hEval (i : ι) : (innerSL ℝ (c i)) (S.symm (x j)) = (innerSL ℝ (a i)) (x j) := by
    change inner ℝ (rankOneChange v t (a i)) (S.symm (x j)) = inner ℝ (a i) (x j)
    rw [inner_rankOneChange]
    change inner ℝ (a i) (S (S.symm (x j))) = _
    rw [S.apply_symm_apply]
  have hHeight (i : ι) : normalHeight (c i) ^ 2 = 1 - ‖c i‖ ^ 2 := normalHeight_sq _ (hSlopest i).le
  simpa only [sub_ne_zero, normalCurvature, hEval, hHeight, c, normalSquared] using hAvoidt j

/-- Specialization of simultaneous nearby avoidance to zero normal curvature. -/
theorem exists_nearby_change {κ : Type*} [Fintype κ] [Nontrivial E]
    (p : ℝ) (q : ι → ℝ) (a : ι → E) (x : κ → E) (ha : ∀ i, ‖a i‖ < 1)
    (hx : ∀ j, ‖x j‖ < 1)
    (hHess : ∀ j, (fderiv ℝ (fderiv ℝ (potential p q (fun i => innerSL ℝ (a i)))) (x j)).IsInvertible)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (S : E ≃L[ℝ] E) (c : ι → E),
      ‖(S : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ < δ ∧
      (∀ i, ‖c i‖ < 1) ∧ (∀ i y, inner ℝ (c i) y = inner ℝ (a i) (S y)) ∧
      ∀ j, ‖S.symm (x j)‖ < 1 ∧
        normalCurvature p q (fun i => innerSL ℝ (c i)) (fun i => normalHeight (c i)) (S.symm (x j)) ≠ 0 :=
  exists_nearby_change_avoiding p q a x ha hx hHess (fun _ => 0) δ hδ

end NearbyChange

section Regularity

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Invertible continuous linear coordinate changes preserve regular criticality. -/
theorem regular_comp_linear {U : F → ℝ} (S : E ≃L[ℝ] F) {x : E}
    (hCrit : fderiv ℝ U (S x) = 0) (hHess : (fderiv ℝ (fderiv ℝ U) (S x)).IsInvertible) :
    fderiv ℝ (U ∘ S) x = 0 ∧ (fderiv ℝ (fderiv ℝ (U ∘ S)) x).IsInvertible := by
  let dual := S.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hDeriv : fderiv ℝ (U ∘ S) = dual ∘ (fderiv ℝ U ∘ S) := by
    funext y
    rw [S.comp_right_fderiv]
    rfl
  refine ⟨by rw [S.comp_right_fderiv, hCrit, ContinuousLinearMap.zero_comp], ?_⟩
  rw [hDeriv, dual.comp_fderiv, S.comp_right_fderiv, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]
  exact hHess

variable [CompleteSpace E]

/-- A bilinear block diagonal form is invertible when both diagonal blocks are invertible. -/
theorem isInvertible_of_blockDiagonal {H : E →L[ℝ] E →L[ℝ] ℝ}
    {M : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ} {c : ℝ}
    (hH : H.IsInvertible) (hc : c ≠ 0)
    (hBlock : ∀ u v : E × ℝ, M u v = H u.1 v.1 + c * u.2 * v.2) : M.IsInvertible := by
  obtain ⟨B, rfl⟩ := hH
  change ∀ u v : E × ℝ, M u v = B u.1 v.1 + c * u.2 * v.2 at hBlock
  have hInj : Function.Injective M := by
    intro u v huv
    apply Prod.ext
    · apply B.injective
      apply ContinuousLinearMap.ext
      intro w
      have hW := congrArg (fun J : (E × ℝ) →L[ℝ] ℝ => J (w, 0)) huv
      simpa only [hBlock, mul_zero, add_zero] using hW
    · have hW := congrArg (fun J : (E × ℝ) →L[ℝ] ℝ => J (0, 1)) huv
      exact mul_left_cancel₀ hc (by simpa only [hBlock, mul_one, map_zero, zero_add] using hW)
  have hSurj : Function.Surjective M := by
    intro J
    let u := (B.symm (J ∘L ContinuousLinearMap.inl ℝ E ℝ), J (0, 1) / c)
    refine ⟨u, ?_⟩
    apply ContinuousLinearMap.ext
    intro w
    rw [hBlock]
    change B (B.symm (J ∘L ContinuousLinearMap.inl ℝ E ℝ)) w.1 + c * (J (0, 1) / c) * w.2 = J w
    have hScalar : c * (J (0, 1) / c) = J (0, 1) := by field_simp [hc]
    rw [B.apply_symm_apply, ContinuousLinearMap.comp_apply, hScalar]
    change J (w.1, 0) + J (0, 1) * w.2 = J w
    rw [mul_comm (J (0, 1)), ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  let e := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- Nonzero normal curvature and a regular tangential critical point give a regular reflected
critical point. -/
theorem reflectedPotential_regular (p : ℝ) (q : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E)
    (hx : ∀ i, 0 < 1 - L i x) (hCrit : fderiv ℝ (potential p q L) x = 0)
    (hHess : (fderiv ℝ (fderiv ℝ (potential p q L)) x).IsInvertible)
    (hNorm : normalCurvature p q L h x ≠ 0) :
    fderiv ℝ (reflectedPotential p q L h) (x, 0) = 0 ∧
      (fderiv ℝ (fderiv ℝ (reflectedPotential p q L h)) (x, 0)).IsInvertible := by
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    rw [fderiv_reflectedPotential_apply p q L h x hx, hCrit, zero_apply, zero_apply]
  · exact isInvertible_of_blockDiagonal hHess hNorm
      (fderiv_fderiv_reflectedPotential_apply p q L h x hx)

end Regularity

section FiniteSample

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E] [Fintype ι] [Fintype κ]

/-- Any finite marked sample of regular critical points with strict slopes lifts injectively to
regular critical points of an affine-power sum in one extra dimension with two unit slopes per
term. All new profiles are positive on the open unit ball. -/
theorem finite_regular_sample_lifts_to_unit_slopes (p : ℝ) (q : ι → ℝ) (a : ι → E)
    (x : κ → E) (hx : Function.Injective x) (ha : ∀ i, ‖a i‖ < 1) (hxBall : ∀ j, ‖x j‖ < 1)
    (hCrit : ∀ j, fderiv ℝ (potential p q (fun i => innerSL ℝ (a i))) (x j) = 0)
    (hHess : ∀ j, (fderiv ℝ (fderiv ℝ (potential p q (fun i => innerSL ℝ (a i)))) (x j)).IsInvertible) :
    ∃ (c : ι → E) (b : κ ↪ WithLp 2 (E × ℝ)),
      (∀ i, ‖c i‖ < 1) ∧
      (∀ y : WithLp 2 (E × ℝ), ‖y‖ < 1 → ∀ i : ι × Bool,
        0 < 1 - (innerSL ℝ (unitSlope (c i.1) i.2)) y) ∧
      ∀ j, ‖b j‖ < 1 ∧ (b j).snd = 0 ∧
        let U := potential p (fun i : ι × Bool => q i.1 / 2)
          (fun i => innerSL ℝ (unitSlope (c i.1) i.2))
        fderiv ℝ U (b j) = 0 ∧ (fderiv ℝ (fderiv ℝ U) (b j)).IsInvertible := by
  obtain ⟨S, c, _, hc, hDot, hMarks⟩ := exists_nearby_change p q a x ha hxBall hHess 1 zero_lt_one
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let slope (i : ι × Bool) := unitSlope (c i.1) i.2
  let y (j : κ) := S.symm (x j)
  let bValue (j : κ) := P.symm (y j, 0)
  let b : κ ↪ WithLp 2 (E × ℝ) := ⟨bValue, fun i j h => by
    have hProd := P.symm.injective h
    have hY := congrArg (fun z : E × ℝ => z.1) hProd
    exact hx (S.symm.injective hY)⟩
  let V := potential p q (fun i => innerSL ℝ (c i))
  have hV : V = potential p q (fun i => innerSL ℝ (a i)) ∘ S := by
    funext z
    simp only [V, potential, Function.comp_apply, innerSL_apply_apply, hDot]
  let W := reflectedPotential p q (fun i => innerSL ℝ (c i)) (fun i => normalHeight (c i))
  have hW : potential p (fun i : ι × Bool => q i.1 / 2) (fun i => innerSL ℝ (slope i)) = W ∘ P := by
    funext z
    simp only [W, reflectedPotential, potential, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [reflectionCovector_eq_inner, innerSL_apply_apply]
    rfl
  refine ⟨c, b, hc, ?_, ?_⟩
  · intro z hz i
    have hI : inner ℝ (slope i) z < 1 :=
      (real_inner_le_norm (slope i) z).trans_lt (by rwa [norm_unitSlope _ (hc i.1).le _, one_mul])
    exact sub_pos.mpr hI
  · intro j
    have hbNorm : ‖bValue j‖ ^ 2 = ‖y j‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖y j‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      simp
    have hbBall : ‖bValue j‖ < 1 := by
      have hY : ‖y j‖ < 1 := (hMarks j).1
      have hSq : ‖y j‖ ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hY (norm_nonneg _) two_ne_zero
      nlinarith [sq_nonneg (‖bValue j‖ - 1)]
    refine ⟨hbBall, rfl, ?_⟩
    have hAt : S (y j) = x j := S.apply_symm_apply _
    have hTangent := regular_comp_linear S (x := y j)
      (by rw [hAt]; exact hCrit j) (by rw [hAt]; exact hHess j)
    rw [← hV] at hTangent
    have hYPos (i : ι) : 0 < 1 - (innerSL ℝ (c i)) (y j) :=
      profile_positive_of_norm_lt_one _ _ (hc i) (hMarks j).1
    have hRegular := reflectedPotential_regular p q (fun i => innerSL ℝ (c i))
      (fun i => normalHeight (c i)) (y j) hYPos hTangent.1 hTangent.2 (hMarks j).2
    have hP : P (bValue j) = (y j, 0) := P.apply_symm_apply _
    have hLift := regular_comp_linear P (x := bValue j)
      (by rw [hP]; exact hRegular.1) (by rw [hP]; exact hRegular.2)
    change fderiv ℝ (potential p (fun i : ι × Bool => q i.1 / 2) (fun i => innerSL ℝ (slope i))) (bValue j) = 0 ∧ _
    rw [hW]
    exact hLift

end FiniteSample

end MaxwellUnitSlopeReflection


namespace MaxwellAffineBallNormalization

open Filter InnerProductSpace MaxwellUnitSlopeReflection
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Positivity on the closed unit ball is exactly the strict inequality on the normalized
slope obtained by dividing the profile by its value at the origin. -/
theorem exists_normalized_slope (L : E →ᵃ[ℝ] ℝ) (hL : ∀ y, ‖y‖ ≤ 1 → 0 < L y) :
    ∃ a : E, ‖a‖ < 1 ∧ ∀ y, L y = L 0 * (1 - inner ℝ a y) := by
  have hZero : 0 < L 0 := hL 0 (by simp)
  let covector : E →L[ℝ] ℝ := -(L 0)⁻¹ • L.linear.toContinuousLinearMap
  let a := (toDual ℝ E).symm covector
  have hRep (y : E) : L y = L 0 * (1 - inner ℝ a y) := by
    have hLinear : L y = L.linear y + L 0 := by
      have h := congrFun L.decomp y
      exact h
    have hRiesz : inner ℝ a y = covector y := toDual_symm_apply
    rw [hRiesz, hLinear]
    change L.linear y + L 0 = L 0 * (1 - (-(L 0)⁻¹ * L.linear y))
    field_simp [hZero.ne']
    ring
  refine ⟨a, ?_, hRep⟩
  by_cases ha : a = 0
  · simp [ha]
  · have hNorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let e := (‖a‖)⁻¹ • a
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, hNorm.ne']
    have hInner : inner ℝ a e = ‖a‖ := by
      rw [show e = (‖a‖)⁻¹ • a from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hNorm.ne']
    have hAt := hL e he.le
    rw [hRep, hInner] at hAt
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hZero).mp hAt)

/-- The unnormalized affine-power sum. -/
noncomputable def affineSum {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →ᵃ[ℝ] ℝ) (x : E) : ℝ := ∑ i, q i * (L i x) ^ p

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem affineSum_eq_normalized {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →ᵃ[ℝ] ℝ) (a : ι → E) (hZero : ∀ i, 0 < L i 0) (ha : ∀ i, ‖a i‖ < 1)
    (hRep : ∀ i y, L i y = L i 0 * (1 - inner ℝ (a i) y)) (y : E) (hy : ‖y‖ < 1) :
    affineSum p q L y = potential p (fun i => q i * (L i 0) ^ p) (fun i => innerSL ℝ (a i)) y := by
  unfold affineSum potential
  apply Finset.sum_congr rfl
  intro i _
  have hInner : inner ℝ (a i) y < 1 :=
    (real_inner_le_norm (a i) y).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt (ha i))
  rw [hRep i y, Real.mul_rpow (hZero i).le (sub_pos.mpr hInner).le, innerSL_apply_apply]
  ring

/-- Closed-positive affine sums lift to genuine unit slopes in one extra dimension, preserving
every member of a finite regular critical sample, with two profiles per original term. -/
theorem finite_regular_sample_lifts_from_positive_affine {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nontrivial E] (p : ℝ) (q : ι → ℝ) (L : ι → E →ᵃ[ℝ] ℝ) (x : κ → E)
    (hL : ∀ i y, ‖y‖ ≤ 1 → 0 < L i y) (hx : Function.Injective x) (hxBall : ∀ j, ‖x j‖ < 1)
    (hCrit : ∀ j, fderiv ℝ (affineSum p q L) (x j) = 0)
    (hHess : ∀ j, (fderiv ℝ (fderiv ℝ (affineSum p q L)) (x j)).IsInvertible) :
    ∃ (c : ι → E) (b : κ ↪ WithLp 2 (E × ℝ)),
      (∀ i, ‖c i‖ < 1) ∧
      (∀ y : WithLp 2 (E × ℝ), ‖y‖ < 1 → ∀ i : ι × Bool,
        0 < 1 - (innerSL ℝ (unitSlope (c i.1) i.2)) y) ∧
      ∀ j, ‖b j‖ < 1 ∧ (b j).snd = 0 ∧
        let U := potential p (fun i : ι × Bool => (q i.1 * (L i.1 0) ^ p) / 2)
          (fun i => innerSL ℝ (unitSlope (c i.1) i.2))
        fderiv ℝ U (b j) = 0 ∧ (fderiv ℝ (fderiv ℝ U) (b j)).IsInvertible := by
  have hZero (i : ι) : 0 < L i 0 := hL i 0 (by simp)
  choose a ha hRep using fun i => exists_normalized_slope (L i) (hL i)
  let normalized := potential p (fun i => q i * (L i 0) ^ p) (fun i => innerSL ℝ (a i))
  have hEq (j : κ) : affineSum p q L =ᶠ[𝓝 (x j)] normalized := by
    have hNear : ∀ᶠ y in 𝓝 (x j), ‖y‖ < 1 :=
      continuousAt_id.norm.eventually_lt continuousAt_const (hxBall j)
    exact hNear.mono fun y hy => affineSum_eq_normalized p q L a hZero ha hRep y hy
  have hNormCrit (j : κ) : fderiv ℝ normalized (x j) = 0 := by
    rw [← (hEq j).fderiv_eq (𝕜 := ℝ)]
    exact hCrit j
  have hNormHess (j : κ) : (fderiv ℝ (fderiv ℝ normalized) (x j)).IsInvertible := by
    rw [← ((hEq j).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hHess j
  exact finite_regular_sample_lifts_to_unit_slopes p (fun i => q i * (L i 0) ^ p) a x hx ha hxBall
    hNormCrit hNormHess

end MaxwellAffineBallNormalization


namespace MaxwellSpatialUnitSlopeLift

open InnerProductSpace MaxwellAffineBallNormalization MaxwellLiftReduction MaxwellUnitSlopeReflection
open scoped BigOperators

abbrev UnitBallSpace := WithLp 2 (BallSpace × ℝ)
abbrev UnitSlopeIndex (n : ℕ) := CandidateIndex n × Bool

theorem unitBallSpace_finrank : Module.finrank ℝ UnitBallSpace = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (BallSpace × ℝ)).finrank_eq]
  change Module.finrank ℝ (BallSpace × ℝ) = 5
  rw [Module.finrank_prod, Module.finrank_self, ballSpace_finrank]

theorem card_unitSlopeIndex (n : ℕ) : Fintype.card (UnitSlopeIndex n) = 2 * n + 462 := by
  rw [Fintype.card_prod, card_candidateIndex, Fintype.card_bool]
  ring

/-- A finite sample of ordinary regular spatial Coulomb critical points injects into a
unit-slope inverse-affine sum on a five-dimensional Euclidean ball with `2*n+462` terms. -/
theorem finite_spatial_sample_lifts_to_unit_slopes {n : ℕ} {κ : Type*} [Fintype κ]
    (q : Fin n → ℝ) (a : Fin n → Space) (x : κ → Space) (hx : Function.Injective x)
    (hAway : ∀ i j, x i ≠ a j) (hCrit : ∀ i, fderiv ℝ (coulomb q a) (x i) = 0)
    (hHess : ∀ i, (fderiv ℝ (fderiv ℝ (coulomb q a)) (x i)).IsInvertible) :
    ∃ (w : CandidateIndex n → ℝ) (c : CandidateIndex n → BallSpace) (b : κ ↪ UnitBallSpace),
      (∀ i, ‖c i‖ < 1) ∧
      (∀ y : UnitBallSpace, ‖y‖ < 1 → ∀ i : UnitSlopeIndex n,
        0 < 1 - (innerSL ℝ (unitSlope (c i.1) i.2)) y) ∧
      ∀ j, ‖b j‖ < 1 ∧ (b j).snd = 0 ∧
        let U := potential (-(1 / 2) : ℝ) (fun i : UnitSlopeIndex n => w i.1 / 2)
          (fun i => innerSL ℝ (unitSlope (c i.1) i.2))
        fderiv ℝ U (b j) = 0 ∧ (fderiv ℝ (fderiv ℝ U) (b j)).IsInvertible := by
  obtain ⟨w, L, b, hPos, hMarks⟩ := finite_regular_sample_lifts q a x hx hAway hCrit hHess
  have hClosed (i : CandidateIndex n) (y : BallSpace) (hy : ‖y‖ ≤ 1) : 0 < L i y :=
    hPos y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) i
  have hOpen (j : κ) : ‖b j‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using (hMarks j).1
  obtain ⟨c, b', hc, hProfiles, hRegular⟩ := finite_regular_sample_lifts_from_positive_affine
    (-(1 / 2) : ℝ) w L b hClosed b.injective hOpen (fun j => (hMarks j).2.1) (fun j => (hMarks j).2.2)
  exact ⟨fun i => w i * (L i 0) ^ (-(1 / 2) : ℝ), c, b', hc, hProfiles, hRegular⟩

end MaxwellSpatialUnitSlopeLift

open MaxwellSpatialUnitSlopeLift MaxwellUnitSlopeReflection
open MaxwellLiftReduction InnerProductSpace
open scoped BigOperators

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3.H2 := by
  classical
  intro n κ _ q a x hEq hHess
  have hPotential : coulomb q a = Arxiv.«2607.27197».potential q a := by
    funext y
    simp [coulomb, Arxiv.«2607.27197».potential, dist_eq_norm]
  have hAway (i : κ) (j : Fin n) : x i ≠ a j :=
    fun h => (hEq i).1 ⟨j, h.symm⟩
  have hCritical (i : κ) : fderiv ℝ (coulomb q a) (x i) = 0 := by
    rw [hPotential, MaxwellLiftCompatibility.fderiv_zero_iff_gradient_zero]
    exact (hEq i).2
  have hRegular (i : κ) : (fderiv ℝ (fderiv ℝ (coulomb q a)) (x i)).IsInvertible := by
    rw [hPotential, ← MaxwellLiftCompatibility.hasNondegenerateHessianAt_iff_isInvertible]
    exact hHess i
  obtain ⟨w, c, b, hc, _, hMarks⟩ :=
    finite_spatial_sample_lifts_to_unit_slopes q a x x.injective hAway hCritical hRegular
  let e : Fin (n + 231) ≃ CandidateIndex n :=
    (Fintype.equivFinOfCardEq (card_candidateIndex n)).symm
  refine ⟨w ∘ e, c ∘ e, b, fun i => hc (e i), ?_⟩
  let U := potential (-(1 / 2) : ℝ) (fun i : UnitSlopeIndex n => w i.1 / 2)
    (fun i => innerSL ℝ (unitSlope (c i.1) i.2))
  let V (y : UnitBallSpace) : ℝ := ∑ i : Fin (n + 231) × Bool,
    (w (e i.1) / 2) *
      (1 - inner ℝ (unitSlope (c (e i.1)) i.2) y) ^ (-(1 / 2) : ℝ)
  have hReindex : V = U := by
    funext y
    exact (e.prodCongr (Equiv.refl Bool)).sum_comp
      (fun i : UnitSlopeIndex n =>
        (w i.1 / 2) * (1 - inner ℝ (unitSlope (c i.1) i.2) y) ^ (-(1 / 2) : ℝ))
  change ∀ j : κ, ‖b j‖ < 1 ∧ (b j).snd = 0 ∧ fderiv ℝ V (b j) = 0 ∧
    (fderiv ℝ (fderiv ℝ V) (b j)).IsInvertible
  rw [hReindex]
  exact hMarks
