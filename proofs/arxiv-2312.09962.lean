import OMAStatements.S_arxiv_2312_09962
import Mathlib

/-!
Adapted from the Apache-2.0 Lean proof by Shubham Milind Phal and Gemini
(Google DeepMind) of the variance
lower bound (arXiv:2312.09962), commit 3667c39fe55ed6886d42f9b005a5b3b787d21baa:
https://github.com/shubhamphal/arxiv-2312-09962
This file backports the analytic and geometric lemmas to Lean 4.33.1
and gives a direct existential estimate without the closed-form variance constant.
-/

namespace NodalVolumeEstimate

/-- Compare the scaled covariance and variance integrals to fixed positive bounds. -/
theorem scaledRatio_le {m : ℕ} {ell s k a b cov var : ℝ}
    (hs : 0 < s) (hscale : s ≤ 2 * ell) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hvar : 0 < var) (hcov : a ≤ cov) (hb : var ≤ b) :
    ((k * (a ^ 2 / b)) / (2 : ℝ) ^ m) / ell ^ m ≤
      (k * (cov ^ 2 / var)) / s ^ m := by
  have hb' : 0 < b := hvar.trans_le hb
  rw [div_div, ← mul_pow]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left
      (div_le_div₀ (sq_nonneg cov) (pow_le_pow_left₀ ha hcov 2) hvar hb) hk)
    (pow_pos hs m) (pow_le_pow_left₀ hs.le hscale m)

/-- Cancel the scale factors in the covariance-squared over variance estimate. -/
theorem scaledRatio_eq {d : ℕ} (hd : 2 ≤ d) {s q u v cov var slope : ℝ}
    (hs : 0 < s) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hvar : 0 < var)
    (hslope : slope ^ 2 = s ^ 2 / q) :
    (u ^ 3 / (24 * q * v) * ((s ^ d * cov) ^ 2 / (s ^ d * var))) / s ^ (d - 2) =
      (u ^ 2 * slope * cov) ^ 2 / (24 * v * u * var) := by
  simp only [mul_pow, hslope]
  rw [show s ^ d = s ^ 2 * s ^ (d - 2) by
    rw [← pow_add, show 2 + (d - 2) = d by omega]]
  field_simp [hs.ne', hq.ne', hu.ne', hv.ne', hvar.ne',
    pow_ne_zero (d - 2) hs.ne']

end NodalVolumeEstimate

namespace Arxiv231209962

open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal

/-- Ambient Euclidean space `R^{d + 1}` containing the unit `d`-sphere. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- Real polynomials in `d + 1` variables. -/
abbrev Poly (d : ℕ) := MvPolynomial (Fin (d + 1)) ℝ

/-- The unit `d`-sphere `S^d` in `R^{d + 1}`. -/
def sphere (d : ℕ) : Set (Ambient d) :=
  Metric.sphere 0 1

/-- Degree-`ℓ` homogeneous harmonic polynomials in `d + 1` variables. -/
def isHarmonicOfDegree {d : ℕ} (ℓ : ℕ) (p : Poly d) : Prop :=
  p.IsHomogeneous ℓ ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0

/-- Evaluation of a polynomial in `d + 1` variables on `Ambient d`. -/
noncomputable def evalPoly {d : ℕ} (p : Poly d) (x : Ambient d) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

/-- An orthonormal basis of the space of degree-`ℓ` homogeneous harmonic polynomials,
with respect to the `d`-dimensional Hausdorff measure on `S^d`. -/
def isHarmonicBasis {d n : ℕ} (ℓ : ℕ) (Y : Fin n → Poly d) : Prop :=
  (∀ i, isHarmonicOfDegree ℓ (Y i)) ∧
  (∀ i j, (∫ x in sphere d, evalPoly (Y i) x * evalPoly (Y j) x
      ∂(Measure.hausdorffMeasure (d : ℝ))) = if i = j then 1 else 0) ∧
  (∀ p : Poly d, isHarmonicOfDegree ℓ p →
    ∃ c : Fin n → ℝ, ∑ i, MvPolynomial.C (c i) * Y i = p)

/-- Nodal volume measured with `Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)`. -/
noncomputable def nodalVolume {d n : ℕ} (Y : Fin n → Poly d)
    (a : Fin n → ℝ) : ℝ :=
  (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
    {x ∈ sphere d | (∑ i, a i * evalPoly (Y i) x) = 0}).toReal

/-- Euclidean-normalized `k`-dimensional Hausdorff measure, scaled by the canonical
Haar factor so that it coincides with Lebesgue measure on `k`-dimensional Euclidean
subspaces and with Riemannian `k`-volume on smooth `k`-dimensional submanifolds. -/
noncomputable def riemannianHausdorff (k : ℕ) {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k)))
    (Measure.hausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ)) •
      Measure.hausdorffMeasure (k : ℝ)

/-- Riemannian `(d - 1)`-dimensional nodal volume of `sum_i a_i Y_i` on `S^d`. -/
noncomputable def riemannianNodalVolume {d n : ℕ} (Y : Fin n → Poly d)
    (a : Fin n → ℝ) : ℝ :=
  (riemannianHausdorff (d - 1)
    {x ∈ sphere d | (∑ i, a i * evalPoly (Y i) x) = 0}).toReal

/-- Product measure of `n` independent standard real Gaussian variables. -/
noncomputable def gaussianCoefficients (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-! ### Section 1. Euclidean linear isometries, Riemannian Hausdorff measure, and spheres -/
section
open Real
open scoped Real
open ENNReal (ofReal)
open Metric (cthickening infDist)
open Function (Injective)
open FourierTransform (fourier)
open MvPolynomial (pderiv IsHomogeneous finSuccEquiv totalDegree aeval rename)
open Submodule (span)
open EuclideanSpace (proj single basisFun)
open Module (finrank)
open Polynomial (natDegree derivative roots leadingCoeff)
open Matrix (transpose diagonal updateRow submatrix mulVec)
open ContinuousLinearMap (smulRight)
open Complex (ofRealCLM)
open LinearMap (toMatrix)
open InnerProductSpace (gramSchmidt gramSchmidtNormed)
open WithLp (toLp)
open Fin (cases last castSucc)
open Or (inl inr)
open Real (Gamma)
private abbrev En : Type := ℝ≥0∞
private abbrev mS {X} [PseudoMetricSpace X] := Metric.sphere (α := X)
private abbrev mB {X} [PseudoMetricSpace X] := Metric.ball (α := X)
private abbrev cB {X} [PseudoMetricSpace X] := Metric.closedBall (α := X)
private abbrev Am (d : ℕ) := Ambient d
private abbrev sD (d : ℕ) := Arxiv231209962.sphere d
private noncomputable abbrev rH := riemannianHausdorff
private noncomputable abbrev gC := gaussianCoefficients
private noncomputable abbrev gR := gaussianReal
private noncomputable abbrev eP {d : ℕ} := evalPoly (d := d)
private noncomputable abbrev rV {d n : ℕ} := riemannianNodalVolume (d := d) (n := n)
private noncomputable abbrev nV {d n : ℕ} := nodalVolume (d := d) (n := n)
private abbrev hD {d : ℕ} := isHarmonicOfDegree (d := d)
private abbrev hB {d n : ℕ} := isHarmonicBasis (d := d) (n := n)
private abbrev cA {k : ℕ} := PiLp.continuous_apply 2 (fun _ : Fin k => ℝ)
private abbrev Ms {α β} [MeasurableSpace α] [MeasurableSpace β] := @Measurable α β _ _
private abbrev Ct {α β} [TopologicalSpace α] [TopologicalSpace β] := @Continuous α β _ _
private abbrev cN {α β} [TopologicalSpace α] [TopologicalSpace β] := @ContinuousOn α β _ _
private abbrev Hd {F} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) := HasDerivAt f
private abbrev Hf {E F} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
 [NormedSpace ℝ F] (f : E → F) (f' : E →L[ℝ] F) (x : E) := HasFDerivAt f f' x
private abbrev Mz {α} [MeasurableSpace α] := @MeasurableSet α _
private noncomputable abbrev hM {X} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :=
 Measure.hausdorffMeasure (X := X)
private alias ai := Real.norm_eq_abs
private alias aj := sq_nonneg
private alias al := continuous_const
private alias am := real_inner_self_eq_norm_sq
private alias ar := inner_smul_right
private alias au := Eventually.of_forall
private alias aw := smul_eq_mul
private alias ax := abs_of_pos
private alias ay := abs_nonneg
private alias aB := continuous_fst
private alias aE := ae_restrict_mem
private alias aF := abs_mul
private alias aG := integral_const_mul
private alias aH := norm_nonneg
private alias aJ := abs_of_nonneg
private alias aK := measurable_const
private alias aN := inner_smul_left
private alias aO := mul_comm
private alias aQ := Finset.sum_congr
private alias aR := mul_assoc
private alias aT := sq_abs
private alias aU := continuous_snd
private alias aV := norm_smul
private alias aW := mul_nonneg
private alias aX := mul_one
private alias aY := integrable_const
private alias a0 := setIntegral_congr_fun
private alias a1 := one_ne_zero
private alias a4 := congr_arg
private alias a5 := real_inner_comm
private alias a6 := measurableSet_Ioi
private alias a7 := inner_add_right
private alias a8 := ENNReal.ofReal_mul
private alias bb := ENNReal.measurable_ofReal
private alias bc := pow_nonneg
private alias be := hasDerivAt_id
private alias bf := continuous_norm
private alias bh := map_smul
private alias bi := measurableSet_Ioo
private alias bj := lt_of_lt_of_le
private alias bk := conj_trivial
private alias bl := continuous_abs
private alias bm := continuous_id
private alias bn := setLIntegral_congr_fun
private alias bo := Metric.isOpen_ball
private alias bq := mul_pow
private alias bw := Real.rpow_natCast
private alias bB := le_max_left
private alias bC := div_nonneg
private alias bD := mul_zero
private alias bE := mul_pos
private alias bF := continuous_sin
private alias bH := mul_le_one₀
private alias bJ := continuous_cos
private alias bK := le_max_right
private alias bM := one_pow
private alias bN := Nat.add_sub_cancel
private alias bO := sqrt_pos
private alias bP := mul_le_mul_of_nonneg_left
private alias bQ := Set.indicator_of_mem
private alias bR := inner_add_left
private alias bT := measurable_pi_apply
private alias bU := inner_sub_right
private alias bV := inv_mul_cancel₀
private alias bW := integral_sub
private alias bZ := lintegral_indicator
private alias b1 := Finset.mul_sum
private alias b2 := lt_of_le_of_lt
private alias b3 := measurable_id
private alias b4 := one_mul
private alias b5 := abs_lt
private alias b6 := Set.indicator_of_notMem
private alias b7 := ENNReal.ofReal_lt_top
private alias b9 := integral_add
private alias ca := isOpen_lt
private alias cb := two_pos
private alias cc := contDiff_succ_iff_deriv
private alias ce := sin_pos_of_mem_Ioo
private alias cf := pow_le_pow_left₀
private alias cg := hasDerivAt_sin
private alias ci := zero_le_one
private alias cj := div_pos
private alias ck := EuclideanSpace.inner_eq_star_dotProduct
private alias cl := measurableSet_ball
private alias cm := integral_congr_ae
private alias cn := measurableSet_Ioc
private alias cp := Nat.cast_nonneg
private alias cq := measurable_fst
private alias cr := abs_cos_le_one
private alias cv := sub_zero
private alias cw := pow_mul
private alias cx := abs_le
private alias cz := abs_real_inner_le_norm
private alias cC := contDiffOn_const
private alias cD := _root_.map_sum
private alias cF := sqrt_sq
private alias cG := abs_pow
private alias cH := integral_eq_lintegral_of_nonneg_ae
private alias cI := setIntegral_const
private alias cJ := Gamma_pos_of_pos
private alias cL := measurable_snd
private alias cM := Real.rpow_add
private alias cO := norm_pos_iff
private alias cQ := half_pos
private alias cU := intervalIntegral.integral_of_le
private alias cV := Finset.measurable_sum
private alias cW := Measure.map_apply
private alias cX := cos_sq_add_sin_sq
private alias cY := Measure.map_map
private alias cZ := Measurable.ite
private alias c4 := Real.dist_eq
private alias c5 := pow_le_one₀
private alias c6 := mul_le_mul
private alias c7 := smul_smul
private alias db := Fin.succ_ne_zero
private alias dc := Real.rpow_nonneg
private alias dd := PiLp.smul_apply
private alias de := HasDerivAt.comp
private alias df := lintegral_congr
private alias dg := hasDerivAt_cos
private alias di := add_zero
private alias dj := pow_pos
private alias dk := ENNReal.ofReal_le_ofReal
private alias dn := Real.rpow_mul
private alias dp := Gamma_add_one
private alias dq := congr_fun
private alias dr := one_smul
private alias ds := withDensity_apply
private alias dv := Fin.ne_of_val_ne
private alias dw := isCompact_sphere
private alias dx := integral_nonneg
private alias dy := lintegral_map
private alias dA := norm_zero
private alias dB := ofReal_integral_eq_lintegral_ofReal
private alias dD := mul_le_mul_of_nonneg_right
private alias dE := Real.rpow_pos_of_pos
private alias dG := lintegral_const_mul
private alias dK := Nat.cast_sub
private alias dL := integral_map
private alias dM := zero_add
private alias dO := map_add
private alias dR := tendsto_const_nhds
private alias dS := integrableOn_const
private alias dU := mul_inv_cancel₀
private alias dV := lintegral_const
private alias dW := Set.uIcc_of_le
private alias dX := Finset.sum_mul
private alias dY := Real.rpow_neg
private alias d0 := Fin.succ_inj
private alias d3 := zero_smul
private alias d4 := two_le_pi
private alias d5 := lt_trans
private alias d6 := map_sub
private alias d7 := not_lt
private alias d9 := intervalIntegral.integral_congr
private alias ea := hasFiniteIntegral_iff_norm
private alias ed := Metric.ball_subset_ball
private alias ee := mul_le_of_le_one_right
private alias eg := ENNReal.toReal_ofReal
private alias eh := ENNReal.mul_lt_top
private alias ei := Finset.sum_div
private alias ej := inner_sub_left
private alias ek := div_eq_mul_inv
private alias em := max_eq_right
private alias en := div_le_iff₀
private alias eo := max_eq_left
private alias ep := zero_le_two
private alias er := ae_iff
private alias et := Measure.restrict_apply_univ
private alias ew := ContinuousLinearMap.ext
private alias ex := continuousOn_finsetSum
private alias ez := sin_nonneg_of_mem_Icc
private alias eA := continuous_finsetSum
private alias eB := Function.comp_apply
private alias eC := ENNReal.ofReal_pos
private alias eD := continuousOn_const
private alias eG := integral_finsetSum
private alias eH := Matrix.det_apply'
private alias eI := Real.rpow_le_rpow
private alias eK := sin_sq_add_cos_sq
private alias eL := Fintype.card_fin
private alias eM := indicator_of_mem
private alias eN := contDiffOn_id
private alias eO := star_trivial
private alias eQ := sub_eq_zero
private alias eR := mul_eq_zero
private alias eT := sq_eq_sq₀
private alias eU := inv_pos
private alias eY := orthonormal_iff_ite
private alias eZ := lintegral_congr_ae
private alias e3 := integral_mul_const
private alias e4 := _root_.smul_apply
private alias e5 := Finset.sum_insert
private alias e6 := Real.rpow_sub_one
private alias e8 := Integrable.mono'
private alias e9 := Finset.sum_comm
private alias fa := div_eq_inv_mul
private alias fb := sin_le_one
private alias fd := add_le_add
private alias ff := zero_mul
private alias fh := continuous_iff_continuousAt
private alias fo := continuousOn_finsetProd
private alias fq := Finset.sum_add_distrib
private alias fr := integral_integral_swap
private alias fs := Metric.ball_mem_nhds
private alias ft := mul_div_cancel_left₀
private alias fu := measure_ball_lt_top
private alias fv := indicator_of_notMem
private alias fw := setLIntegral_mono'
private alias fx := integral_indicator
private alias fy := continuous_arccos
private alias fz := mul_le_mul_right
private alias fA := continuous_apply
private alias fB := Finset.mem_univ
private alias fD := Set.mem_iUnion
private alias fE := ContDiffOn.sum
private alias fG := lintegral_prod
private alias fH := continuous_exp
private alias fI := lintegral_mono
private alias fJ := lintegral_zero
private alias fK := contDiff_const
private alias fM := Set.mem_image
private alias fQ := Nat.cast_one
private alias fS := half_lt_self
private alias fV := sqrt_eq_rpow
private alias fX := sqrt_nonneg
private alias fY := two_ne_zero
private alias fZ := pow_succ'
private alias f0 := mul_add
private alias f1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
private alias f7 := intervalIntegral.integral_const_mul
private alias f8 := mul_nonpos_of_nonpos_of_nonneg
private alias f9 := Metric.ball_subset_closedBall
private alias gb := Submodule.mem_span_singleton
private alias gf := LinearMap.det_toMatrix
private alias gh := mul_le_of_le_one_left
private theorem measurable_of_coordinates {α ι : Type*} {β : ι → Type*} [MeasurableSpace α]
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable (fun a => f a i)) : Measurable f :=
  measurable_pi_iff.mpr hf
private alias go := Complex.ofReal_sub
private alias gq := setLIntegral_const
private alias gr := nhdsWithin_le_nhds
private alias gu := measure_mono_null
private alias gv := PiLp.inner_apply
private alias gw := Matrix.one_apply
private alias gx := Finset.card_univ
private alias gy := Filter.inter_mem
private alias gz := Finset.sum_apply
private alias gD := hasFDerivAt_id
private alias gE := abs_sin_le_one
private alias gG := mul_left_comm
private alias gH := tendsto_atTop
private alias gJ := norm_eq_zero
private alias gK := integral_neg
private alias gM := zero_sub
private alias gO := intervalIntegral.integral_sub
private alias gP := Fintype.linearIndependent_iff
private alias gS := antitoneOn_of_deriv_nonpos
private alias gT := monotoneOn_of_deriv_nonneg
private alias gU := div_le_div_of_nonneg_right
private alias gX := Measure.restrict_apply
private alias gY := EuclideanSpace.norm_eq
private alias gZ := finrank_euclideanSpace
private alias g3 := lt_of_pow_lt_pow_left₀
private alias g4 := measurable_prodMk_left
private alias g5 := integrable_map_measure
private alias g7 := MvPolynomial.eval_eq'
private alias g9 := LinearMap.comp_apply
private alias hG := Metric.mem_ball_self
private alias hH := Finset.sum_eq_single
private alias hT := tendsto_nhds_unique
private alias h7 := Finset.prod_insert
private alias h9 := Complex.ofReal_mul
private alias ia := continuousAt_const
private alias ic := Finset.prod_congr
private alias ie := hasFDerivAt_const
private alias ig := measure_singleton
private alias ii := hasDerivAt_arctan
private alias ik := Matrix.mul_apply
private alias il := Set.mem_preimage
private alias io := div_mul_div_comm
private alias ip := Matrix.of_apply
private alias iq := Real.volume_Ioc
private alias ir := mul_div_cancel₀
private alias iu := hasDerivAt_pow
private alias iw := min_le_right
private alias ix := dist_eq_norm
private alias iy := measure_univ
private alias iB := eq_div_iff
private alias iC := isOpen_Ioo
private alias iD := div_le_one
private alias iE := arccos_cos
private alias iG := one_le_two
private alias iH := add_nonneg
private alias iI := intervalIntegral.integral_add_adjacent_intervals
private alias iJ := tendsto_integral_of_dominated_convergence
private alias iL := LinearMap.injective_iff_surjective
private alias iM := hasDerivAt_iff_tendsto_slope_zero
private alias iN := ContinuousLinearMap.comp_apply
private alias iQ := Polynomial.natDegree_C_mul_le
private alias iR := MvPolynomial.mem_support_iff
private alias iS := gaussianReal_of_var_ne_zero
private alias iU := finrank_euclideanSpace_fin
private alias iV := Measure.ae_prod_iff_ae_ae
private alias iY := ContinuousOn.rpow_const
private alias iZ := lintegral_indicator_one
private alias i2 := measurable_gaussianPDF
private alias i3 := ENNReal.ofReal_ne_top
private alias i4 := cos_nonneg_of_mem_Icc
private alias i5 := setIntegral_indicator
private alias i6 := isCompact_closedBall
private alias i8 := Complex.ofReal_cpow
private alias i9 := lintegral_prod_symm
private alias jc := ContinuousOn.inner
private alias jd := MeasurableSet.univ
private alias je := Complex.ofReal_one
private alias jg := Finset.sum_nonneg
private alias jh := Set.mem_inter_iff
private alias ji := Real.rpow_add_one
private alias jj := div_le_one_of_le₀
private alias jk := _root_.sum_apply
private alias jl := continuous_inner
private alias jm := norm_ne_zero_iff
private alias jn := mul_left_cancel₀
private alias jo := hasDerivAt_const
private alias jp := measurableSet_lt
private alias jq := Real.volume_Ioo
private alias jr := continuous_sqrt
private alias js := inner_zero_left
private alias jt := hasDerivAt_sqrt
private alias ju := dist_zero_right
private alias jv := div_le_div_iff₀
private alias jw := PiLp.add_apply
private alias jx := integral_const
private alias jy := Pi.zero_apply
private alias jz := Real.rpow_one
private alias jA := Real.div_rpow
private alias jB := probReal_univ
private alias jC := integral_prod
private alias jE := Pi.pow_apply
private alias jF := Pi.add_apply
private alias jG := integral_div
private alias jI := le_div_iff₀
private alias jL := intervalIntegral.norm_integral_le_of_norm_le_const
private alias jM := hasDerivAt_integral_of_dominated_loc_of_deriv_le
private alias jN := lintegral_withDensity_eq_lintegral_mul
private alias jR := Submodule.starProjection_singleton
private alias jS := InnerProductSpace.gramSchmidt_def
private alias jU := Measure.isProbabilityMeasure_map_iff
private alias jV := intervalIntegral.integral_const
private alias jX := norm_integral_le_integral_norm
private alias jY := div_nonpos_of_nonpos_of_nonneg
private alias j2 := intervalIntegral.integral_neg
private alias j4 := integral_Ioc_eq_integral_Ioo
private alias j6 := HasFDerivAt.comp_hasDerivAt
private alias j8 := LinearMap.smulRight_apply
private alias j9 := ENNReal.continuous_ofReal
private alias ka := Measure.addHaar_submodule
private alias kb := MvPolynomial.induction_on
private alias kd := Matrix.det_succ_row_zero
private alias ke := intervalIntegrable_const
private alias kf := Metric.continuousAt_iff
private alias kg := Finset.prod_mul_distrib
private alias ki := Matrix.updateRow_apply
private alias km := ENNReal.mul_right_inj
private alias kn := MeasurableSet.univ_pi
private alias ko := MvPolynomial.pderiv_X
private alias kp := Measurable.indicator
private alias kq := Matrix.mulVec_mulVec
private alias kr := Continuous.clm_apply
private alias ks := Metric.tendsto_atTop
private alias kt := integral_neg_eq_self
private alias ky := Metric.mem_nhds_iff
private alias kz := LinearMap.sum_apply
private alias kA := Matrix.adjugate_mul
private alias kB := setIntegral_mono_on
private alias kC := ENNReal.toReal_mul
private alias kD := Finset.sum_eq_zero
private alias kE := Matrix.smul_mulVec
private alias kF := Finset.subset_univ
private alias kG := setLIntegral_congr
private alias kH := lintegral_prod_mul
private alias kJ := Metric.isOpen_iff
private alias kK := Set.disjoint_left
private alias kL := Fin.sum_univ_succ
private alias kM := Submodule.mem_sup
private alias kN := Matrix.one_mulVec
private alias kO := Set.mem_ofPred_eq
private alias kP := Finset.mem_filter
private alias kQ := Complex.norm_real
private alias kR := Complex.ofReal_re
private alias kS := mem_singleton_iff
private alias kT := starRingEnd_apply
private alias kU := lintegral_mono_ae
private alias kX := Set.mem_iUnion₂
private alias k0 := MeasureTheory.volume_preserving_piFinSuccAbove
private alias k1 := Submodule.finrank_sup_add_finrank_inf_eq
private alias k2 := MeasureTheory.continuousAt_of_dominated
private alias k3 := Submodule.mem_span_range_iff_exists_fun
private alias k5 := Measure.nullSingletonClass_hausdorff
private alias k6 := ContinuousLinearMap.smulRight_apply
private alias k8 := intervalIntegral.integral_mono_on
private alias la := Matrix.exists_mulVec_eq_zero_iff
private alias lb := Measurable.lintegral_prod_right'
private abbrev aa (k : ℕ) := EuclideanSpace ℝ (Fin k)
private lemma aq {k : ℕ} : Mz (mS (0 : aa k) 1) := Metric.isClosed_sphere.measurableSet
private lemma g8 {k : ℕ} {X : Type*} [MeasurableSpace X]
  {f g : X → aa k} (hf : Ms f) (hg : Ms g) :
  Ms (fun x => inner ℝ (f x) (g x)) :=
 jl.measurable.comp (hf.prodMk hg)
private noncomputable def ab {k : ℕ} (i : Fin k) : aa k := single i 1
@[simp]
private lemma aD {k : ℕ} (i j : Fin k) :
  ab i j = if j = i then (1 : ℝ) else 0 := by
 simp [ab, eq_comm]
@[simp]
private lemma aS {k : ℕ} (i : Fin k) : ‖ab i‖ = 1 := by
 simp [ab]
@[simp]
private lemma dm {k : ℕ} (i j : Fin k) :
  inner ℝ (ab i) (ab j) = if i = j then (1 : ℝ) else 0 := by
 rw [gv]; simp [aD, eq_comm]
@[simp]
private lemma bI {k : ℕ} (i : Fin k) (x : aa k) :
  inner ℝ (ab i) x = x i := by
 rw [gv]; simp [aD]
@[simp]
private lemma eX {k : ℕ} (x : aa k) (i : Fin k) :
  inner ℝ x (ab i) = x i := by
 rw [a5, bI]
private noncomputable def iz {k : ℕ} (w : aa k) (hw : ‖w‖ = 1) :
  aa k ≃ₗᵢ[ℝ] aa k := by
 let f : aa k →ₗ[ℝ] aa k := LinearMap.id - (2 : ℝ) • ((innerSL ℝ w).toLinearMap.smulRight w)
 have z : ∀ x, f x = x - (2 * inner ℝ w x) • w := fun x => by
  simp [f, smul_smul]
 have ae : ∀ x, f (f x) = x := by
  intro x; have r : inner ℝ w w = 1 := by rw [am, hw, bM]
  simp only [z, bU, ar, r]
  module
 have o : ∀ x, ‖f x‖ = ‖x‖ := by
  intro x; have r : inner ℝ w w = 1 := by rw [am, hw, bM]
  have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
   simp only [← am, z, ej, bU, aN, ar, bk, r, a5 x w]
   ring
  nlinarith [aH (f x), aH x]
 exact ⟨LinearEquiv.ofInvolutive f ae, o⟩
private lemma jf {k : ℕ} (w : aa k) (hw : ‖w‖ = 1) (x : aa k) :
  iz w hw x = x - (2 * inner ℝ w x) • w := by
 simp [iz, mul_smul]
private lemma cy {k : ℕ} {u v : aa k} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
  ∃ Q : aa k ≃ₗᵢ[ℝ] aa k, Q u = v := by
 by_cases r : u = v
 · exact ⟨LinearIsometryEquiv.refl ℝ (aa k), r⟩
 · have o : ‖u - v‖ ≠ 0 := sub_ne_zero.mpr r |> jm.mpr; let w : aa k := ‖u - v‖⁻¹ • (u - v)
   have z : ‖w‖ = 1 := by rw [aV, norm_inv, norm_norm, bV o]
   refine ⟨iz w z, ?_⟩
   rw [jf]; have h1 : ‖u - v‖ ^ 2 = 2 * (1 - inner ℝ u v) := by
    rw [norm_sub_sq_real, hu, hv]; ring
   have h2 : inner ℝ w u = ‖u - v‖⁻¹ * (1 - inner ℝ u v) := by
    simp only [w, aN, ej, bk, am u, hu, bM, a5 v u]
   have h3 : 2 * inner ℝ w u * ‖u - v‖⁻¹ = 1 := by
    rw [h2]; have hsq : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 o; field_simp [o]; linarith
   simp only [w, c7, h3, dr]
   abel
private lemma gc {k : ℕ} {b0 bt z r : aa k}
  (cd : ‖b0‖ = 1) (c2 : ‖bt‖ = 1) (dl : inner ℝ b0 bt = 0)
  (cs : ‖z‖ = 1) (c1 : ‖r‖ = 1) (h₂ : inner ℝ z r = 0) :
  ∃ Q : aa k ≃ₗᵢ[ℝ] aa k, Q b0 = z ∧ Q bt = r := by
 obtain ⟨bv, ae⟩ := cy cd cs; let o := bv bt
 have bd : ‖o‖ = 1 := by rw [LinearIsometryEquiv.norm_map, c2]
 by_cases hv : o = r
 · exact ⟨bv, ae, hv⟩
 · have c3 : ‖o - r‖ ≠ 0 := jm.mpr (sub_ne_zero.mpr hv); let w : aa k := ‖o - r‖⁻¹ • (o - r)
   have hw : ‖w‖ = 1 := by rw [aV, norm_inv, norm_norm, bV c3]
   have d1 : inner ℝ w z = 0 := by
    have cR : inner ℝ z o = 0 := by
     rw [← ae, LinearIsometryEquiv.inner_map_map, dl]
    rw [a5]; simp [w, inner_smul_right, inner_sub_right, cR, h₂]
   refine ⟨bv.trans (iz w hw), ?_, ?_⟩
   · simp [LinearIsometryEquiv.trans_apply, ae, jf, d1]
   · simp only [LinearIsometryEquiv.trans_apply, jf]
     have hsq : ‖o - r‖ ^ 2 = 2 * (1 - inner ℝ o r) := by
      rw [norm_sub_sq_real, bd, c1]; ring
     have c0 : 2 * inner ℝ w o * ‖o - r‖⁻¹ = 1 := by
      have dt : inner ℝ w o = ‖o - r‖⁻¹ * (1 - inner ℝ o r) := by
       simp [w, inner_smul_left, inner_sub_left, bd, real_inner_comm r o]
      rw [dt]; field_simp [c3]; linarith
     change o - (2 * inner ℝ w o) • (‖o - r‖⁻¹ • (o - r)) = r; rw [c7, c0, dr]; abel
private lemma lc {k : ℕ} (hk : 2 ≤ k) {w ae z bd : aa k}
  (b0 : ‖w‖ = 1) (eF : ‖ae‖ = 1) (cd : ‖z‖ = 1) (e1 : ‖bd‖ = 1)
  (eE : inner ℝ w ae = inner ℝ z bd) :
  ∃ Q : aa k ≃ₗᵢ[ℝ] aa k, Q w = z ∧ Q ae = bd := by
 let t := inner ℝ w ae; let o := ae - t • w; let r := bd - t • z; have cs : inner ℝ w o = 0 := by
  simp [o, t, inner_sub_right, inner_smul_right, b0]
 have c0 : inner ℝ z r = 0 := by
  simp [r, t, eE, inner_sub_right, inner_smul_right, cd]
 have dt : ‖o‖ ^ 2 = 1 - t ^ 2 := by
  rw [← am]; simp only [o, ej, bU, aN, ar, bk, am, b0, eF, a5 ae w, t]
  ring
 have dl : ‖r‖ ^ 2 = 1 - t ^ 2 := by
  rw [← am]; simp only [r, ej, bU, aN, ar, bk, am, cd, e1, a5 bd z, t, eE]
  ring
 have c2 : ‖o‖ = ‖r‖ := by
  nlinarith [aH o, aH r, dt, dl]
 by_cases d1 : ‖o‖ = 0
 · have d2 : o = 0 := gJ.mp d1; have eu : r = 0 := gJ.mp (c2 ▸ d1); obtain ⟨Q, hQ⟩ := cy b0 cd
   refine ⟨Q, hQ, ?_⟩
   have bv : ae = t • w := eQ.mp d2; have bt : bd = t • z := eQ.mp eu; rw [bv, bh, hQ, ← bt]
 · have _ : 2 ≤ k := hk; have c3 : ‖r‖ ≠ 0 := c2 ▸ d1; let c1 := ‖o‖⁻¹ • o; let cR := ‖r‖⁻¹ • r
   have fk : ‖c1‖ = 1 := by rw [aV, norm_inv, norm_norm, bV d1]
   have fc : ‖cR‖ = 1 := by rw [aV, norm_inv, norm_norm, bV c3]
   have e2 : inner ℝ w c1 = 0 := by simp [c1, inner_smul_right, cs]
   have e0 : inner ℝ z cR = 0 := by simp [cR, inner_smul_right, c0]
   obtain ⟨Q, fn, fp⟩ := gc b0 fk e2 cd fc e0
   refine ⟨Q, fn, ?_⟩
   have bv : ae = t • w + ‖o‖ • c1 := by
    simp [c1, smul_smul, mul_inv_cancel₀ d1, o]
   have bt : bd = t • z + ‖o‖ • cR := by
    rw [c2]; simp [cR, smul_smul, mul_inv_cancel₀ c3, r]
   rw [bv, dO, bh, bh, fn, fp, ← bt]
private lemma gN {k m : ℕ} (L : aa k →ₗ[ℝ] aa m)
  (o : Injective L) :
  ∃ (Q : aa k →ₗᵢ[ℝ] aa m) (A : aa k →ₗ[ℝ] aa k), L = Q.toLinearMap.comp A := by
 have r : finrank ℝ (LinearMap.range L) = finrank ℝ (aa k) :=
  (LinearMap.finrank_range_of_inj o).trans rfl
 let w : OrthonormalBasis (Fin k) ℝ (LinearMap.range L) :=
  (stdOrthonormalBasis ℝ (LinearMap.range L)).reindex
   (Fintype.equivOfCardEq (by simp [r, finrank_euclideanSpace]))
 let g : aa k ≃ₗᵢ[ℝ] LinearMap.range L := (basisFun (Fin k) ℝ).equiv w (Equiv.refl _)
 refine ⟨(LinearMap.range L).subtypeₗᵢ.comp g.toLinearIsometry,
  g.symm.toLinearIsometry.toLinearMap.comp L.rangeRestrict, ?_⟩
 ext x; simp
private noncomputable def aA {k m : ℕ} (L : aa k →ₗ[ℝ] aa m) : ℝ :=
 sqrt (Matrix.of fun i j : Fin k => inner ℝ (L (ab i)) (L (ab j))).det
private lemma gg {k m : ℕ} (Q : aa k →ₗᵢ[ℝ] aa m)
  (A : aa k →ₗ[ℝ] aa k) :
  aA (Q.toLinearMap.comp A) = |LinearMap.det A| := by
 let b := (basisFun (Fin k) ℝ).toBasis; have w : ∀ i : Fin k, b i = ab i := fun i => by
  ext j; simp [b, EuclideanSpace.basisFun_apply, aD]
 let M := toMatrix b b A; have hM : ∀ i r : Fin k, M r i = (A (ab i)) r := by
  intro i r; simp [M, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr, w]
 have o : (Matrix.of fun i j : Fin k =>
   inner ℝ (Q (A (ab i))) (Q (A (ab j)))) = M.transpose * M := by
  ext i j
  simp only [ip, LinearIsometry.inner_map_map, gv,
   RCLike.inner_apply, bk, ik, Matrix.transpose_apply, hM, aO]
 unfold aA
 simp only [g9, LinearIsometry.coe_toLinearMap, o, Matrix.det_mul,
  Matrix.det_transpose, ← sq, sqrt_sq_eq_abs]
 rw [← gf b A]
private lemma kc {k m : ℕ} {L : aa k →ₗ[ℝ] aa m}
  (hL : Injective L) : 0 < aA L := by
 obtain ⟨Q, A, rfl⟩ := gN L hL; rw [gg]
 have o : Injective A := fun x y r => hL (by simp [LinearMap.comp_apply, r])
 exact abs_pos.mpr ((LinearEquiv.ofBijective A ⟨o, iL.mp o⟩).isUnit_det'.ne_zero)
private noncomputable abbrev cK (k : ℕ) : ℝ≥0 := addHaarScalarFactor (volume : Measure (aa k))
  (μH[(finrank ℝ (aa k) : ℝ)] : Measure (aa k))
private lemma ly (k : ℕ) :
  (μH[(k : ℝ)] : Measure (aa k)).IsAddHaarMeasure := by
 have o : (finrank ℝ (aa k) : ℝ) = (k : ℝ) := by simp
 rw [← o]
 infer_instance
private lemma gk (k : ℕ) : 0 < cK k := by
 refine pos_iff_ne_zero.mpr fun h0 => ?_
 have o := isAddLeftInvariant_eq_smul (volume : Measure (aa k))
  (μH[(finrank ℝ (aa k) : ℝ)] : Measure (aa k))
 have h1 := a4 (fun μ : Measure (aa k) => μ (mB 0 1)) o
 change (volume : Measure (aa k)) (mB 0 1) = (cK k • μH[(finrank ℝ (aa k) : ℝ)]) (mB 0 1) at h1
 rw [h0, d3, Measure.coe_zero, jy] at h1
 exact (Metric.measure_ball_pos volume (0 : aa k) one_pos).ne' h1
private lemma jZ (k : ℕ) :
  (rH k : Measure (aa k)) = volume := by
 have r := (isAddLeftInvariant_eq_smul (volume : Measure (aa k))
  (μH[(finrank ℝ (aa k) : ℝ)] : Measure (aa k))).symm
 have o : (finrank ℝ (aa k) : ℝ) = (k : ℝ) := by simp
 unfold rH riemannianHausdorff; rw [← o]; exact r
private lemma eV (k : ℕ) {X : Type*} [EMetricSpace X]
  [MeasurableSpace X] [BorelSpace X] (s : Set X) :
  rH k s = (cK k : En) * μH[(k : ℝ)] s := by
 unfold rH riemannianHausdorff; rw [Measure.smul_apply, ENNReal.smul_def, aw]
private lemma iK (k : ℕ) {X : Type*} [EMetricSpace X]
  [MeasurableSpace X] [BorelSpace X] (s : Set X) :
  μH[(k : ℝ)] s = ((cK k : En))⁻¹ * rH k s := by
 rw [eV, ← aR, ENNReal.inv_mul_cancel (by exact_mod_cast (gk k).ne') ENNReal.coe_ne_top, b4]
private lemma jO (k : ℕ) {X Y : Type*}
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} (hf : Isometry f) (s : Set X) :
  rH k (f '' s) = rH k s := by
 simp only [eV, hf.hausdorffMeasure_image (inl (cp k))]
private lemma j1 (k : ℕ) {X Y : Type*}
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (e : X ≃ᵢ Y) :
  Measure.map e (rH k) = rH k := by
 unfold rH riemannianHausdorff; rw [Measure.map_smul, e.map_hausdorffMeasure]
private lemma jT (k : ℕ) {X Y : Type*}
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (s : Set X) :
  rH k (f '' s) ≤ (K : En) ^ k * rH k s := by
 simp only [eV]
 calc _ ≤ (cK k : En) * ((K : En) ^ (k : ℝ) * μH[(k : ℝ)] s) :=
       fz (hf.hausdorffMeasure_image_le (cp k) s) _
  _ = (K : En) ^ k * ((cK k : En) * μH[(k : ℝ)] s) := by
   rw [ENNReal.rpow_natCast]; ring
private lemma k4 (k : ℕ) {X Y : Type*}
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} {K : ℝ≥0} (hf : AntilipschitzWith K f) (s : Set X) :
  rH k s ≤ (K : En) ^ k * rH k (f '' s) := by
 simp only [eV]
 calc _ ≤ (cK k : En) * ((K : En) ^ (k : ℝ) * μH[(k : ℝ)] (f '' s)) :=
       fz (hf.le_hausdorffMeasure_image (cp k) s) _
  _ = (K : En) ^ k * ((cK k : En) * μH[(k : ℝ)] (f '' s)) := by
   rw [ENNReal.rpow_natCast]; ring
private lemma lj {k m : ℕ} (d1 : k < m) {U : Set (aa k)}
  (hU : IsOpen U) {f : aa k → aa m} (hf : ContDiffOn ℝ 1 f U) :
  volume (f '' U) = 0 := by
 have w : ∀ x : U, ∃ r > 0, mB x.1 r ⊆ U ∧ volume (f '' mB x.1 r) = 0 := by
  intro ⟨x, hx⟩; obtain ⟨ρ, cs, cd⟩ := kJ.mp hU x hx; let r : ℝ := ρ / 2; have hr : 0 < r := cQ cs
  have ae : cB x r ⊆ U := (Metric.closedBall_subset_ball (fS cs)).trans cd
  obtain ⟨M, hM⟩ := (i6 x r).exists_bound_of_continuousOn
   ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono ae)
  let K : ℝ≥0 := ⟨max M 0, bK _ _⟩
  have cR : LipschitzOnWith K f (mB x r) := (convex_ball x r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun y hy => (hf.differentiableOn a1).differentiableAt (hU.mem_nhds (ae (f9 hy))))
    (fun y hy => (hM y (f9 hy)).trans (bB _ _))
  refine ⟨r, hr, fun y hy => ae (f9 hy), ?_⟩
  rw [← jZ m]; have bd : rH m (mB x r) = 0 := by
   rw [eV]; have dl : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr d1
   have c1 : μH[(k : ℝ)] (mB x r) < ⊤ := by
    have := ly k; exact fu
   rcases hausdorffMeasure_zero_or_top dl (mB x r) with h0 | htop
   · simp [h0]
   · exact absurd htop c1.ne
  let g : mB x r → aa m := fun p => f p.1; have bv : f '' mB x r = g '' univ := by ext y; simp [g]
  have o : rH m (univ : Set (mB x r)) = 0 := by
   have c3 : Isometry ((↑) : mB x r → aa k) := fun _ _ => rfl
   rw [← jO m c3, Set.image_univ, Subtype.range_coe]; exact bd
  rw [← nonpos_iff_eq_zero]
  calc rH m (f '' mB x r)
        = rH m (g '' univ) := by rw [bv]
   _ ≤ (K : En) ^ m * rH m (univ : Set (mB x r)) :=
    jT m cR.to_restrict univ
   _ = 0 := by simp [o]
 choose r hr bt c0 using w
 obtain ⟨C, z, b0⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : U => mB x.1 (r x))
   (fun _ => bo)
 have c2 : U = ⋃ x ∈ C, mB x.1 (r x) := by
  refine Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion₂_subset fun x _ => bt x)
  have : y ∈ ⋃ x : U, mB x.1 (r x) := fD.mpr ⟨⟨y, hy⟩, hG (hr ⟨y, hy⟩)⟩; rwa [← b0] at this
 rw [c2, Set.image_iUnion₂]; exact (measure_biUnion_null_iff z).mpr fun x _ => c0 x
private lemma area_c1_emb {k m : ℕ} {U : Set (aa k)} (hU : IsOpen U)
  {w : aa k → aa m} (hg : ContDiffOn ℝ 1 w U) (hq : Set.InjOn w U)
  (me : ∀ s ∈ U, Injective (fderiv ℝ w s).toLinearMap) {S : Set (aa k)}
  (my : Mz S) (hm : S ⊆ U) :
  rH k (w '' S) = ∫⁻ s in S, ofReal (aA (fderiv ℝ w s).toLinearMap) := by
 have hi : cN (fun s => aA (fderiv ℝ w s).toLinearMap) U := by
  have cs : cN (fderiv ℝ w) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl; unfold aA
  refine jr.comp_continuousOn ?_
  simp only [eH]
  refine ex _ fun σ _ => eD.mul ?_
  refine fo _ fun i _ => ?_
  exact jc
   ((ContinuousLinearMap.apply ℝ (aa m) (ab (σ i))).continuous.comp_continuousOn cs)
   ((ContinuousLinearMap.apply ℝ (aa m) (ab i)).continuous.comp_continuousOn cs)
 have h4 : ∀ (η : ℝ), 0 < η → η < 1 → ∀ ae ∈ U, ∃ r > 0, mB ae r ⊆ U ∧
   ∀ T : Set (aa k), Mz T → T ⊆ mB ae r → rH k (w '' T) ≤ ofReal ((1 + η) ^ k / (1 - η)) *
      ∫⁻ s in T, ofReal (aA (fderiv ℝ w s).toLinearMap) ∧
    ofReal ((1 - η) ^ k / (1 + η)) * ∫⁻ s in T, ofReal (aA (fderiv ℝ w s).toLinearMap) ≤
     rH k (w '' T) := by
  intro η e0 ho ae c0; let o := fderiv ℝ w ae; have b0 : Injective o.toLinearMap := me ae c0
  obtain ⟨Q, A, h3⟩ := gN o.toLinearMap b0
  have g2 : Injective A := fun x y hR => b0 (by rw [h3]; simp [LinearMap.comp_apply, hR])
  let Aeq : aa k ≃L[ℝ] aa k := (LinearEquiv.ofBijective A ⟨g2, iL.mp g2⟩)
    |>.toContinuousLinearEquiv
  have fk : ∀ u, o u = Q (Aeq u) := fun u => by
   have := a4 (fun f : aa k →ₗ[ℝ] aa m => f u) h3; exact this
  have bv : ∀ u, ‖o u‖ = ‖Aeq u‖ := fun u => by rw [fk, Q.norm_map]
  have f4 : ∀ u, ‖u‖ ≤ ‖(Aeq.symm : aa k →L[ℝ] aa k)‖ * ‖o u‖ := fun u => by
   rw [bv]; simpa using (Aeq.symm : aa k →L[ℝ] aa k).le_opNorm (Aeq u)
  let δ : ℝ := η / (‖(Aeq.symm : aa k →L[ℝ] aa k)‖ + 1); have mm : 0 < δ := cj e0 (by positivity)
  have cs : cN (fderiv ℝ w) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have mF : 0 < aA o.toLinearMap := kc (L := o.toLinearMap) b0
  obtain ⟨ma, h6, fp⟩ := ky.mp (hU.mem_nhds c0)
  obtain ⟨hv, hN, fn⟩ := Metric.continuousOn_iff.mp cs ae c0 δ mm
  obtain ⟨hp, hE, f2⟩ := Metric.continuousOn_iff.mp hi ae c0 (η * aA o.toLinearMap) (bE e0 mF)
  let r := min ma (min hv hp); have hr : 0 < r := lt_min h6 (lt_min hN hE)
  have f3 : mB ae r ⊆ U := fun x hx => fp (ed (min_le_left _ _) hx)
  refine ⟨r, hr, f3, fun T d2 bt => ?_⟩
  have e2 : ∀ x ∈ mB ae r, ∀ y ∈ mB ae r,
    (1 - η) * ‖Aeq (x - y)‖ ≤ ‖w x - w y‖ ∧ ‖w x - w y‖ ≤ (1 + η) * ‖Aeq (x - y)‖ := by
   intro x hx y hy; let g : aa k → aa m := fun z => w z - o z
   have ms : ∀ z ∈ mB ae r, HasFDerivWithinAt g (fderiv ℝ w z - o) (mB ae r) z := fun z hz =>
    ((hg.differentiableOn a1).differentiableAt
     (hU.mem_nhds (f3 hz))).hasFDerivAt.sub o.hasFDerivAt |>.hasFDerivWithinAt
   have mD : ∀ z ∈ mB ae r, ‖fderiv ℝ w z - o‖ ≤ δ := fun z hz => by
    have mv : dist z ae < hv := bj hz ((iw _ _).trans (min_le_left _ _))
    exact le_of_lt (by simpa [dist_eq_norm] using fn z (f3 hz) mv)
   have hS : ‖g x - g y‖ ≤ δ * ‖x - y‖ :=
    (convex_ball ae r).norm_image_sub_le_of_norm_hasFDerivWithin_le ms mD hy hx
   have mI : ‖w x - w y - o (x - y)‖ ≤ η * ‖Aeq (x - y)‖ := by
    have hA : g x - g y = w x - w y - o (x - y) := by simp [g, map_sub]; abel
    rw [← hA]
    calc ‖g x - g y‖ ≤ δ * ‖x - y‖ := hS
     _ ≤ δ * (‖(Aeq.symm : aa k →L[ℝ] aa k)‖ * ‖o (x - y)‖) :=
      bP (f4 (x - y)) mm.le
     _ ≤ η * ‖Aeq (x - y)‖ := by
      rw [bv, ← aR]
      refine dD ?_ (aH _)
      have hden : 0 < ‖(Aeq.symm : aa k →L[ℝ] aa k)‖ + 1 := by positivity
      rw [div_mul_eq_mul_div, en hden]; nlinarith [aH (Aeq.symm : aa k →L[ℝ] aa k)]
   have gp : ‖w x - w y‖ ≤ ‖o (x - y)‖ + ‖w x - w y - o (x - y)‖ := by
    simpa using norm_add_le (o (x - y)) (w x - w y - o (x - y))
   have gs : ‖o (x - y)‖ ≤ ‖w x - w y‖ + ‖w x - w y - o (x - y)‖ := by
    have := norm_sub_le (w x - w y) (w x - w y - o (x - y)); simpa using this
   rw [bv] at gp gs; constructor <;> linarith
  let S' : Set (aa k) := Aeq '' T; let Φ : S' → aa m := fun p => w (Aeq.symm p.1)
  have e1 : w '' T = Φ '' univ := by
   ext z; simp only [Φ, S', fM, Set.mem_univ, true_and, Subtype.exists]
   constructor
   · rintro ⟨x, hx, rfl⟩
     exact ⟨Aeq x, ⟨x, hx, rfl⟩, by simp⟩
   · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
     exact ⟨x, hx, by simp⟩
  have fc : rH k (univ : Set S') = ofReal (aA o.toLinearMap) * volume T := by
   have mc : Isometry ((↑) : S' → aa k) := fun _ _ => rfl; rw [← jO k mc]
   have hZ : ((↑) : S' → aa k) '' univ = A '' T := by
    rw [Set.image_univ, Subtype.range_coe]; rfl
   rw [hZ, jZ, Measure.addHaar_image_linearMap volume A T, h3, gg]
  let Kplus : ℝ≥0 := ⟨1 + η, by linarith⟩
  let Kminus : ℝ≥0 := ⟨(1 - η)⁻¹, inv_nonneg.mpr (by linarith)⟩
  have hk : LipschitzWith Kplus Φ := by
   rw [lipschitzWith_iff_dist_le_mul]; rintro ⟨ml, d1, eu, rfl⟩ ⟨l9, dl, eE, rfl⟩
   simp only [Φ, ContinuousLinearEquiv.symm_apply_apply, Subtype.dist_eq, ix, ← d6]
   exact (e2 d1 (bt eu) dl (bt eE)).2
  have g1 : AntilipschitzWith Kminus Φ := by
   rw [antilipschitzWith_iff_le_mul_dist]; rintro ⟨ml, d1, eu, rfl⟩ ⟨l9, dl, eE, rfl⟩
   simp only [Φ, ContinuousLinearEquiv.symm_apply_apply, Subtype.dist_eq, ix, ← d6]
   have dt : 0 < 1 - η := by linarith
   change ‖Aeq (d1 - dl)‖ ≤ (1 - η)⁻¹ * ‖w d1 - w dl‖; rw [inv_mul_eq_div, jI dt, aO]
   exact (e2 d1 (bt eu) dl (bt eE)).1
  have hu : ∀ s ∈ T, (1 - η) * aA o.toLinearMap ≤ aA (fderiv ℝ w s).toLinearMap ∧
     aA (fderiv ℝ w s).toLinearMap ≤ (1 + η) * aA o.toLinearMap := by
   intro s hs; have mq : dist s ae < hp := bj (bt hs) ((iw _ _).trans (iw _ _))
   have mb : |aA (fderiv ℝ w s).toLinearMap - aA o.toLinearMap| < η * aA o.toLinearMap := by
    simpa [Real.dist_eq] using f2 s (f3 (bt hs)) mq
   rw [b5] at mb; constructor <;> linarith
  have dt : 0 < 1 - η := by linarith
  have cR : 0 < 1 + η := by linarith
  constructor
  · have h1 : rH k (w '' T) ≤ ofReal ((1 + η) ^ k) * (ofReal (aA o.toLinearMap) * volume T) := by
     rw [e1, ← fc]; have hF : (Kplus : En) ^ k = ofReal ((1 + η) ^ k) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]; rfl
     rw [← hF]; exact jT k hk univ
    have h2 : ofReal ((1 - η) * aA o.toLinearMap) * volume T ≤
      ∫⁻ s in T, ofReal (aA (fderiv ℝ w s).toLinearMap) := by
     rw [← gq]; exact fw d2 fun s hs => dk (hu s hs).1
    calc rH k (w '' T)
          ≤ ofReal ((1 + η) ^ k / (1 - η)) * (ofReal ((1 - η) * aA o.toLinearMap) * volume T) := by
           refine h1.trans (le_of_eq ?_)
           rw [← aR, ← aR, ← a8 (bc cR.le k), ← a8 (bC (bc cR.le k) dt.le)]; congr 2
           field_simp [dt.ne']
     _ ≤ _ := fz h2 _
  · have h1 : ofReal ((1 - η) ^ k) * (ofReal (aA o.toLinearMap) * volume T) ≤ rH k (w '' T) := by
     rw [e1, ← fc]; have ha := k4 k g1 univ
     have hF : (Kminus : En) ^ k = ofReal ((1 - η)⁻¹ ^ k) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]; rfl
     rw [hF] at ha
     calc ofReal ((1 - η) ^ k) * rH k (univ : Set S')
           ≤ ofReal ((1 - η) ^ k) * (ofReal ((1 - η)⁻¹ ^ k) * rH k (Φ '' univ)) := fz ha _
      _ = rH k (Φ '' univ) := by
       rw [← aR, ← a8 (bc dt.le k), ← bq, dU dt.ne', bM, ENNReal.ofReal_one, b4]
    have h2 : ∫⁻ s in T, ofReal (aA (fderiv ℝ w s).toLinearMap) ≤
      ofReal ((1 + η) * aA o.toLinearMap) * volume T := by
     rw [← gq]; exact fw d2 fun s hs => dk (hu s hs).2
    calc ofReal ((1 - η) ^ k / (1 + η)) *
          ∫⁻ s in T, ofReal (aA (fderiv ℝ w s).toLinearMap)
          ≤ ofReal ((1 - η) ^ k / (1 + η)) * (ofReal ((1 + η) * aA o.toLinearMap) * volume T) :=
           fz h2 _
     _ = ofReal ((1 - η) ^ k) *
       (ofReal (aA o.toLinearMap) * volume T) := by
      rw [← aR, ← aR, ← a8 (bC (bc dt.le k) cR.le), ← a8 (bc dt.le k)]; congr 2; field_simp [cR.ne']
     _ ≤ rH k (w '' T) := h1
 have c1 : ∀ (η : ℝ), 0 < η → η < 1 → rH k (w '' S) ≤ ofReal ((1 + η) ^ k / (1 - η)) *
     ∫⁻ s in S, ofReal (aA (fderiv ℝ w s).toLinearMap) ∧
   ofReal ((1 - η) ^ k / (1 + η)) * ∫⁻ s in S, ofReal (aA (fderiv ℝ w s).toLinearMap) ≤
    rH k (w '' S) := by
  intro η e0 ho
  choose r hr f3 ht using h4 η e0 ho
  let r2 : ∀ x ∈ U, ℝ := fun x hx => r x hx / 2
  have mw : ∀ x (hx : x ∈ U), 0 < r2 x hx := fun x hx => cQ (hr x hx)
  have c2 : ∀ x (hx : x ∈ U), cB x (r2 x hx) ⊆ mB x (r x hx) :=
   fun x hx => Metric.closedBall_subset_ball (fS (hr x hx))
  obtain ⟨C, hC, l8⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => mB x.1 (r2 x.1 x.2)) (fun _ => bo)
  have gn : ∀ y ∈ U, y ∈ ⋃ x ∈ C, mB x.1 (r2 x.1 x.2) := fun y hy => by
   rw [l8]; exact fD.mpr ⟨⟨y, hy⟩, hG (mw y hy)⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · have mu : S = ∅ := Set.subset_eq_empty
     (fun y hy => by simpa using gn y (hm hy)) rfl
    simp [mu]
  · obtain ⟨mj, mz⟩ := hC.exists_eq_range hCne; let fC : ℕ → aa k := fun n => (mj n).1
    have cd : ∀ n, fC n ∈ U := fun n => (mj n).2
    let B : ℕ → Set (aa k) := fun n => mB (fC n) (r2 (fC n) (cd n))
    let T : ℕ → Set (aa k) := fun n => (S ∩ B n) \ ⋃ j < n, B j
    have d2 : ∀ n, Mz (T n) := fun n => (my.inter cl).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => cl)
    have eF : Pairwise (Function.onFun Disjoint T) := by
     intro i j hK; rw [Function.onFun, kK]; intro x he hh; rcases lt_or_gt_of_ne hK with hlt | hgt
     · exact hh.2 (Set.mem_biUnion hlt he.1.2)
     · exact he.2 (Set.mem_biUnion hgt hh.1.2)
    have c3 : (⋃ n, T n) = S := by
     ext x; simp only [fD, T]
     constructor
     · rintro ⟨_, ⟨hf, _⟩, _⟩; exact hf
     · intro hf
       have hb : ∃ n, x ∈ B n := by
        obtain ⟨c, mi, mA⟩ := kX.mp (gn x (hm hf)); rw [mz] at mi; obtain ⟨n, rfl⟩ := mi
        exact ⟨n, mA⟩
       classical
       refine ⟨Nat.find hb, ⟨hf, Nat.find_spec hb⟩, ?_⟩
       simp only [fD, not_exists]
       intro j hj hh; exact Nat.find_min hb hj hh
    have bt : ∀ n, T n ⊆ mB (fC n) (r (fC n) (cd n)) := fun n x hx => c2 (fC n) (cd n) (f9 hx.1.2)
    have g0 : Pairwise (Function.onFun Disjoint fun n => w '' T n) := by
     intro i j hK; rw [Function.onFun, kK]; rintro _ ⟨x, he, rfl⟩ ⟨y, hyj, hR⟩
     have hA : x = y := hq (hm he.1.1) (hm hyj.1.1) hR.symm; exact kK.mp (eF hK) he (hA ▸ hyj)
    have mg : ∀ n, Mz (w '' T n) := by
     intro n; let K : Set (aa k) := cB (fC n) (r2 (fC n) (cd n))
     have hP : K ⊆ U := (c2 (fC n) (cd n)).trans (f3 (fC n) (cd n))
     have mo : CompactSpace K := isCompact_iff_compactSpace.mp (i6 _ _)
     let g : K → aa m := fun p => w p.1; have hl : Ct g := (hg.continuousOn.mono hP).domRestrict
     have hQ : Injective g := fun p q mt => Subtype.ext (hq (hP p.2) (hP q.2) mt)
     have mx : MeasurableEmbedding g := hl.isClosedEmbedding hQ |>.measurableEmbedding
     have mr : T n ⊆ K := fun x hx => f9 hx.1.2
     have mf : Mz (((↑) : K → aa k) ⁻¹' T n) := measurable_subtype_coe (d2 n)
     have md : w '' T n = g '' (((↑) : K → aa k) ⁻¹' T n) := by
      ext z; simp only [g, fM, il, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, mr hx, hx, rfl⟩
      · rintro ⟨x, _, hx, rfl⟩; exact ⟨x, hx, rfl⟩
     rw [md]; exact mx.measurableSet_image.mpr mf
    have kv : rH k (w '' S) = ∑' n, rH k (w '' T n) := by
     rw [← c3, Set.image_iUnion, measure_iUnion g0 mg]
    have j0 : (∫⁻ s in S, ofReal (aA (fderiv ℝ w s).toLinearMap)) =
      ∑' n, ∫⁻ s in T n, ofReal (aA (fderiv ℝ w s).toLinearMap) := by
     rw [← c3, lintegral_iUnion d2 eF]
    rw [kv, j0, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun n => (ht (fC n) (cd n) (T n) (d2 n) (bt n)).1,
     ENNReal.tsum_le_tsum fun n => (ht (fC n) (cd n) (T n) (d2 n) (bt n)).2⟩
 have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
   fun n => by simp [one_div, add_assoc]; norm_num
 have cR : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) ∧ (1 : ℝ) / ((n : ℝ) + 2) < 1 := fun n =>
  ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [cp (α := ℝ) n])⟩
 have l7 : ∀ s : ℝ, Tendsto (fun n : ℕ =>
   ofReal ((1 + s * (1 / ((n : ℝ) + 2))) ^ k / (1 - s * (1 / ((n : ℝ) + 2)))))
   atTop (𝓝 1) := fun s => by
  rw [← ENNReal.ofReal_one]; refine ENNReal.tendsto_ofReal ?_
  have h2 : Tendsto (fun n : ℕ => (1 + s * (1 / ((n : ℝ) + 2))) ^ k /
    (1 - s * (1 / ((n : ℝ) + 2)))) atTop (𝓝 ((1 + s * 0) ^ k / (1 - s * 0))) :=
   Filter.Tendsto.div ((dR.add (h0.const_mul s)).pow k) (dR.sub (h0.const_mul s)) (by norm_num)
  simpa using h2
 let I := ∫⁻ s in S, ofReal (aA (fderiv ℝ w s).toLinearMap)
 refine le_antisymm ?_ ?_
 · by_cases mh : I = ⊤
   · simp [I, mh]
   · have h1 := ENNReal.Tendsto.mul_const (l7 1) (b := I) (inr mh); rw [b4] at h1
     exact ge_of_tendsto h1 (au fun n => by
      simpa [I] using (c1 _ (cR n).1 (cR n).2).1)
 · have h2 := ENNReal.Tendsto.mul_const (l7 (-1)) (b := I) (inl a1); rw [b4] at h2
   exact le_of_tendsto h2 (au fun n => by
    simpa [I, sub_eq_add_neg] using (c1 _ (cR n).1 (cR n).2).2)
private noncomputable def ad (m : ℕ) : ℝ := 2 * π ^ (((m : ℝ) + 1) / 2) / Gamma (((m : ℝ) + 1) / 2)
private lemma aI (m : ℕ) : 0 < ad m := by
 unfold ad; have h1 : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
 exact cj (bE cb (dE pi_pos _)) (cJ h1)
private noncomputable def ac {m : ℕ} (t : ℝ) (u : aa m) : aa (m + 1) :=
 toLp 2 (Fin.cons t fun i : Fin m => u i)
private noncomputable def as {m : ℕ} (x : aa (m + 1)) : aa m := toLp 2 (fun i : Fin m => x i.succ)
@[simp]
private lemma ch {m : ℕ} (t : ℝ) (u : aa m) : ac t u 0 = t := rfl
@[simp]
private lemma dZ {m : ℕ} (t : ℝ) (u : aa m) (i : Fin m) : ac t u i.succ = u i := rfl
@[simp]
private lemma b8 {m : ℕ} (x : aa (m + 1)) :
  ac (x 0) (as x) = x := by
 ext i; refine cases rfl (fun _ => rfl) i
private lemma fL {m : ℕ} (o r : ℝ) (w z : aa m) :
  inner ℝ (ac o w) (ac r z) = o * r + inner ℝ w z := by
 simp [PiLp.inner_apply, Fin.sum_univ_succ, ac, mul_comm]
private lemma co {m : ℕ} (t : ℝ) (u : aa m) :
  ‖ac t u‖ ^ 2 = t ^ 2 + ‖u‖ ^ 2 := by
 rw [← am, fL, am, ← sq]
private lemma dT {k : ℕ} {n : WithTop ℕ∞} (i : Fin k) :
  ContDiff ℝ n (fun x : aa k => x i) :=
 (proj i : aa k →L[ℝ] ℝ).contDiff
private lemma dH {k : ℕ} {X : Type*} [TopologicalSpace X] {f : X → aa k} :
  Ct f ↔ ∀ i : Fin k, Ct (fun x => f x i) :=
 ⟨fun hf i => (cA i).comp hf,
  fun h => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.continuous.comp
   (continuous_pi h)⟩
private lemma dI {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : WithTop ℕ∞} {s : Set E} {f : E → ℝ} {g : E → aa m}
  (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
  ContDiffOn ℝ n (fun x => ac (f x) (g x)) s := by
 let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
 refine e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
 refine cases hf (fun j => (dT j).comp_contDiffOn hg) i
private lemma hX (m : ℕ) : Ct (as (m := m)) := by
 exact dH.mpr fun i => (cA) i.succ
private lemma ku {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → aa k} {f' : E →L[ℝ] aa k} {x : E} :
  Hf f f' x ↔ ∀ i : Fin k, Hf (fun z => f z i)
    ((proj i : aa k →L[ℝ] ℝ).comp f') x := by
 let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ); constructor
 · intro hf i; exact (proj i : aa k →L[ℝ] ℝ).hasFDerivAt.comp x hf
 · intro h
   have o : Hf (fun z i => f z i) (e.toContinuousLinearMap.comp f') x := hasFDerivAt_pi.mpr h
   exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x o
private lemma hI {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {f' : E →L[ℝ] ℝ} {g : E → aa m} {g' : E →L[ℝ] aa m} {x : E}
  (hf : Hf f f' x) (hg : Hf g g' x) :
  Hf (fun z => ac (f z) (g z))
   (f'.smulRight (ab 0) + ∑ j : Fin m, ((proj j : aa m →L[ℝ] ℝ).comp g').smulRight
     (ab j.succ)) x := by
 rw [ku]; intro i
 refine cases ?_ (fun j => ?_) i
 · refine hf.congr_fderiv (ew fun v => ?_)
   simp [aD, (Fin.succ_ne_zero _).symm]
 · refine ((proj j : aa m →L[ℝ] ℝ).hasFDerivAt.comp x hg).congr_fderiv
    (ew fun v => ?_)
   simp [aD, Fin.succ_inj]
private noncomputable def bg {m : ℕ} (sgn : ℝ) (u : aa m) : aa (m + 1) :=
 ac (sgn * sqrt (1 - ‖u‖ ^ 2)) u
private noncomputable def bG (k : ℕ) : (Fin k → ℝ) ≃ᵐ aa k :=
 (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toHomeomorph.toMeasurableEquiv
private lemma hJ (k : ℕ) :
  MeasurePreserving (bG k) volume volume :=
 PiLp.volume_preserving_toLp (Fin k)
private lemma eb (m : ℕ) :
  MeasurePreserving (fun p : ℝ × aa m => ac p.1 p.2) (volume.prod volume) volume := by
 have ae : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => (p.1, bG m p.2))
   (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).prod (hJ m)
 let w : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
 have o : MeasurePreserving w (volume.prod volume) volume := (k0 (fun _ : Fin (m + 1) => ℝ) 0).symm
 have bd : MeasurePreserving (bG (m + 1)) volume volume := hJ (m + 1)
 have z : ((fun p : ℝ × aa m => ac p.1 p.2) ∘ (fun p : ℝ × (Fin m → ℝ) => (p.1, bG m p.2))) =
   (bG (m + 1) ∘ w) := by
  ext ⟨_, _⟩ i; refine cases rfl (fun _ => rfl) i
 have r : Ms (fun p : ℝ × aa m => ac p.1 p.2) := (continuousOn_univ.mp
   (dI contDiff_fst.contDiffOn contDiff_snd.contDiffOn
    (s := univ) (n := 1)).continuousOn).measurable
 refine ⟨r, ?_⟩
 rw [← ae.map_eq, cY r ae.measurable, z, ← cY bd.measurable o.measurable, o.map_eq, bd.map_eq]
private lemma gQ (m : ℕ) :
  MeasurableEmbedding (fun p : ℝ × aa m => ac p.1 p.2) :=
 (MeasurableEquiv.mk ⟨fun p => ac p.1 p.2, fun z => (z 0, as z),
  fun ⟨_, _⟩ => Prod.ext rfl (by ext; rfl), fun x => b8 x⟩
  (eb m).measurable
  (((cA) 0).measurable.prodMk (hX m).measurable)).measurableEmbedding
private lemma k7 {m : ℕ} {r : ℝ} (hr : 0 < r)
  {θ : aa (m + 1)} (c3 : ‖θ‖ = 1) {L : aa m →ₗ[ℝ] aa (m + 1)}
  (bd : ∀ i : Fin m, inner ℝ θ (L (ab i)) = 0)
  {D : aa (m + 1) →ₗ[ℝ] aa (m + 1)} (c2 : D (ab 0) = θ)
  (cR : ∀ i : Fin m, D (ab i.succ) = r • L (ab i)) :
  |LinearMap.det D| = r ^ m * aA L := by
 have ae : aA D = |LinearMap.det D| :=
  gg (LinearIsometryEquiv.refl ℝ (aa (m + 1))).toLinearIsometry D
 rw [← ae]; let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => inner ℝ (L (ab i)) (L (ab j))
 let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => inner ℝ (D (ab i)) (D (ab j))
 have z : M.det = (r ^ 2) ^ m * G.det := by
  have w : ∀ j : Fin (m + 1), M 0 j = if j = 0 then 1 else 0 := by
   intro j
   refine cases ?_ (fun j' => ?_) j
   · simp [M, c2, c3]
   · simp [M, c2, cR j', inner_smul_right, bd j']
  rw [kd]
  have c0 : (∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det) =
    (M.submatrix Fin.succ Fin.succ).det := by
   rw [hH 0]
   · simp [w]
   · intro j _ hj; simp [w j, hj]
   · simp
  rw [c0]; have b0 : M.submatrix Fin.succ Fin.succ = (r ^ 2) • G := by
   ext i j; simp [M, G, cR, inner_smul_left, inner_smul_right, sq, mul_assoc]
  rw [b0, Matrix.det_smul, eL]
 have d2 : 0 ≤ G.det := by
  by_cases o : Injective L
  · obtain ⟨Q, A, rfl⟩ := gN L o; have eu := kc o; by_contra hlt
    have d1 : G.det ≤ 0 := le_of_not_ge hlt
    have : aA (Q.toLinearMap.comp A) = 0 := sqrt_eq_zero_of_nonpos d1; linarith
  · rw [← LinearMap.ker_eq_bot] at o; obtain ⟨v, bv, c1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot o
    have dt : G.mulVec (fun j => v j) = 0 := by
     ext i; simp only [mulVec, dotProduct, G, ip, jy]
     have : (∑ j : Fin m, inner ℝ (L (ab i)) (L (ab j)) * v j) =
       inner ℝ (L (ab i)) (L (∑ j : Fin m, v j • ab j)) := by
      simp [_root_.map_sum, map_smul, inner_sum, inner_smul_right, mul_comm (v _)]
     rw [this]; have cd : (∑ j : Fin m, v j • ab j) = v := by
      ext r; simp [aD]
     rw [cd, LinearMap.mem_ker.mp bv, inner_zero_right]
    have cs : (fun j => v j) ≠ 0 := fun h0 => c1 (by ext j; exact dq h0 j)
    have bt : G.det = 0 := la.mp ⟨_, cs, dt⟩; simp [bt]
 change sqrt M.det = r ^ m * sqrt G.det
 rw [z, sqrt_mul (by positivity), show (r ^ 2) ^ m = (r ^ m) ^ 2 by ring, cF (bc hr.le m)]
private lemma i0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {g : E → aa k} {g' : E →L[ℝ] aa k} {x : E} (hg : Hf g g' x) :
  Hf (fun w => inner ℝ (g w) (g w)) ((2 : ℝ) • (innerSL ℝ (g x)).comp g') x := by
 refine (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := aa k)).hasFDerivAt
  (g x, g x)).comp x (hg.prodMk hg)).congr_fderiv (ew fun v => ?_)
 simp [real_inner_comm (g' v) (g x), two_mul]
private noncomputable def bs {m : ℕ} (y : aa m) : ℝ := 2 / (1 + ‖y‖ ^ 2)
private noncomputable def bu {m : ℕ} (y : aa m) : aa (m + 1) := ac (bs y - 1) (bs y • y)
private noncomputable def bX {m : ℕ} (y : aa m) : aa m →L[ℝ] aa (m + 1) :=
 let o : aa m →L[ℝ] ℝ := (-(bs y ^ 2)) • innerSL ℝ y
 ⟨⟨⟨fun v => ac (o v) (o v • y + bs y • v), fun v w => by
   ext i; refine cases (by simp [ch])
    (fun j => by simp [dZ, add_smul]; ring) i⟩, fun c v => by
   ext i; refine cases (by simp [ch])
    (fun j => by simp [dZ, mul_smul]; ring) i⟩,
  dH.mpr fun i => cases o.continuous (fun j => (o.continuous.mul al).add (al.mul ((cA) j))) i⟩
private lemma lU (m : ℕ) :
  (∀ y : aa m, 0 < bs y) ∧
  (∀ y : aa m, ‖bu y‖ = 1) ∧
  Injective (bu (m := m)) ∧
  mS (0 : aa (m + 1)) 1 \ {-ab 0} = range (bu (m := m)) ∧
  (∀ y : aa m, Hf bu (bX y) y) ∧
  (∀ y v : aa m, inner ℝ (bu y) (bX y v) = 0) ∧
  (∀ y : aa m, Injective (bX y).toLinearMap) ∧
  (∀ y : aa m, aA (bX y).toLinearMap = bs y ^ m) := by
 have hd : ∀ y : aa m, 0 < 1 + ‖y‖ ^ 2 := fun _ => by positivity
 have r : ∀ y : aa m, 0 < bs y := fun y => cj zero_lt_two (hd y)
 have c3 : ∀ y : aa m, ‖bu y‖ = 1 := fun y => by
  refine (eT (aH _) ci).mp ?_
  rw [bM, bu, co, aV, ai, ax (r y)]; dsimp only [bs]; field_simp [(hd y).ne']; ring
 have c1 : Injective (bu (m := m)) := fun d2 bd h => by
  have hl : bs d2 = bs bd := by
   have h0 := a4 (fun z : aa (m + 1) => z 0) h; simp only [bu, ch] at h0; linarith
  ext i; have hi := a4 (fun z : aa (m + 1) => z i.succ) h; simp only [bu, dZ, dd, aw, hl] at hi
  exact jn (r bd).ne' hi
 have cR : mS (0 : aa (m + 1)) 1 \ {-ab 0} = range bu := by
  ext o; constructor
  · rintro ⟨eE, eu⟩
    have ae : ‖o‖ = 1 := by simpa using eE
    have b0 : 1 + o 0 ≠ 0 := fun h0 => eu (kS.mpr (by
     have hsq := co (o 0) (as o); rw [b8, ae, bM, show o 0 = -1 by linarith] at hsq
     have e1 : as o = 0 := gJ.mp (by nlinarith [aH (as o)])
     rw [← b8 o, e1, show o 0 = -1 by linarith]
     ext i; exact cases (by simp [ch, aD])
      (fun j => by simp [dZ, aD]) i))
    let y : aa m := (1 + o 0)⁻¹ • as o; have d1 : ‖as o‖ ^ 2 = 1 - o 0 ^ 2 := by
     have hsq := co (o 0) (as o); rw [b8, ae, bM] at hsq; linarith
    have fc : 1 + ‖y‖ ^ 2 = 2 / (1 + o 0) := by
     rw [aV, ai, bq, aT, d1, inv_pow]; field_simp [b0]; ring
    have e0 : bs y = 1 + o 0 := by
     dsimp only [bs]; rw [fc]; field_simp [b0]
    refine ⟨y, ?_⟩
    conv_rhs => rw [← b8 o]
    rw [bu, e0, add_sub_cancel_left, smul_inv_smul₀ b0]
  · rintro ⟨y, rfl⟩
    refine ⟨by simp [c3 y], fun h => ?_⟩
    have h0 := a4 (fun z : aa (m + 1) => z 0) (kS.mp h)
    simp only [bu, ch, PiLp.neg_apply, aD, ↓reduceIte] at h0; linarith [r y]
 have eF : ∀ y : aa m, Hf bu (bX y) y := fun y => by
  have fk : Hf (fun u : aa m => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
   have hi := (gD y).inner ℝ (gD y); simp only [am] at hi
   refine hi.congr_fderiv (ew fun v => ?_)
   simp only [iN, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, e4,
    innerSL_apply_apply, a5 v y, aw]; ring
  have dt : Hf bs ((-(bs y ^ 2)) • innerSL ℝ y) y := by
   have h1 : Hf (fun u : aa m => 1 + ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
    ((ie (1 : ℝ) y).add fk).congr_fderiv (dM _)
   have dl := ((hasDerivAt_inv (hd y).ne').comp_hasFDerivAt y h1).const_mul (2 : ℝ)
   change Hf bs _ y at dl
   refine dl.congr_fderiv (ew fun v => ?_)
   simp only [e4, innerSL_apply_apply, aw, bs]
   field_simp [(hd y).ne']
  refine (hI (dt.sub_const 1) (dt.smul (gD y))).congr_fderiv ?_
  ext v i; refine cases ?_ (fun j => ?_) i
  · simp [bX, ch, aD, _root_.smul_apply, (Fin.succ_ne_zero _).symm]
  · simp [bX, dZ, aD, Fin.succ_inj, _root_.smul_apply, add_comm]
 have c2 : ∀ y v w : aa m, inner ℝ (bX y v) (bX y w) = bs y ^ 2 * inner ℝ v w := fun y v w => by
  simp only [bX, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
   fL, e4, innerSL_apply_apply, aw, bR,
   a7, aN, ar, kT, eO,
   am, a5 w y, a5 v y]
  dsimp only [bs]; field_simp [(hd y).ne']; ring
 have bv : ∀ y v : aa m, inner ℝ (bu y) (bX y v) = 0 := fun y v => by
  simp only [bu, bX, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
   fL, e4, innerSL_apply_apply, aw, a7,
   aN, ar, kT, eO,
   am]
  dsimp only [bs]; field_simp [(hd y).ne']; ring
 have e2 : ∀ y : aa m, Injective (bX y).toLinearMap := fun y v w h => by
  have h0 := c2 y (v - w) (v - w); have hs : bX y (v - w) = 0 := by rw [d6]; exact eQ.mpr h
  rw [hs, js, am] at h0
  exact eQ.mp (gJ.mp (sq_eq_zero_iff.mp ((eR.mp h0.symm).resolve_left (pow_ne_zero 2 (r y).ne'))))
 have c0 : ∀ y : aa m, aA (bX y).toLinearMap = bs y ^ m := fun y => by
  change sqrt (Matrix.of fun i j : Fin m => inner ℝ (bX y (ab i)) (bX y (ab j))).det = _
  have cd : (Matrix.of fun i j : Fin m => inner ℝ (bX y (ab i)) (bX y (ab j))) =
    (bs y ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
   ext i j; rw [ip, c2, dm, Matrix.smul_apply, gw, aw, mul_ite, aX, bD]
  rw [cd, Matrix.det_smul, Matrix.det_one, aX, eL, ← cw, aO 2 m, cw, cF (bc (r y).le m)]
 exact ⟨r, c3, c1, cR, eF, bv, e2, c0⟩
private lemma lintegral_polar {m : ℕ} (hm : 1 ≤ m) {F : aa (m + 1) → En}
  (fp : Ms F) :
  (∫⁻ x : aa (m + 1), F x) = ∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ m) *
    (∫⁻ θ in mS (0 : aa (m + 1)) 1, F (r • θ) ∂rH m)
    := by
 obtain ⟨hlp, b0, cs, bd, ae, cR, c2, bt⟩ := lU m
 have gn : Ct (bs (m := m)) := al.div
  (al.add (bf.pow 2)) fun _ => by positivity
 have eu : ContDiffOn ℝ 1 (bu (m := m)) univ := by
  have gs : ContDiffOn ℝ 1 (bs (m := m)) univ := cC.div
   (cC.add (contDiff_norm_sq ℝ).contDiffOn) fun _ _ => by positivity
  exact dI (gs.sub cC) (gs.smul eN)
 have o : Ct (bu (m := m)) := fh.mpr fun y => (ae y).continuousAt
 have f3 : rH m ({-ab 0} : Set (aa (m + 1))) = 0 := by
  rw [eV]
  have : hM (m : ℝ) ({-ab 0} : Set (aa (m + 1))) = 0 := @ig _ _ _ (k5 (X := aa (m + 1))
    (by exact_mod_cast (show 0 < m by omega))) _
  simp [this]
 have g2 : Measure.map bu
   (volume.withDensity fun y : aa m => ofReal (bs y ^ m)) =
   (rH m).restrict (mS 0 1) := by
  ext A hA; have d1 : Mz (bu ⁻¹' A) := o.measurable hA
  have h1 := (area_c1_emb isOpen_univ eu cs.injOn
   (fun y _ => by rw [(ae y).fderiv]; exact c2 y) d1 (subset_univ _)).trans
   (bn d1 fun y _ => by rw [(ae y).fderiv, bt y])
  rw [cW o.measurable hA, ds _ d1, ← h1, image_preimage_eq_inter_range, ← bd, gX hA]
  rw [← Set.inter_sdiff_assoc, measure_sdiff_null f3]
 have dt : ∀ {G : aa (m + 1) → En}, Ms G → (∫⁻ θ in mS (0 : aa (m + 1)) 1, G θ ∂rH m) =
    ∫⁻ y : aa m, ofReal (bs y ^ m) * G (bu y) := fun {G} g1 => by
  rw [← g2, dy g1 o.measurable]; exact jN _ (by fun_prop) (g1.comp o.measurable)
 let Φ : aa (m + 1) → aa (m + 1) := fun z => z 0 • bu (as z)
 let U : Set (aa (m + 1)) := {z | 0 < z 0}; have e0 : Mz U := IsOpen.measurableSet (ca al ((cA) 0))
 have c3 : InjOn Φ U := fun c1 (fk : 0 < c1 0) c0 (dl : 0 < c0 0) h => by
  have hr : c1 0 = c0 0 := by
   simpa [Φ, norm_smul, b0, abs_of_pos fk, abs_of_pos dl] using a4 norm h
  have hy : as c1 = as c0 := cs (smul_right_injective _ dl.ne'
   (by dsimp only [Φ] at h; rwa [hr] at h))
  rw [← b8 c1, ← b8 c0, hr, hy]
 let bv : aa (m + 1) →L[ℝ] aa m := ⟨⟨⟨as, fun _ _ => rfl⟩, fun _ _ => rfl⟩, hX m⟩
 have cd : ∀ z : aa (m + 1), Hf Φ
   ((proj (0 : Fin (m + 1))).smulRight (bu (as z)) + z 0 • ((bX (as z)).comp bv)) z := fun z =>
  ((proj (0 : Fin (m + 1))).hasFDerivAt.smul
   ((ae (as z)).comp z bv.hasFDerivAt)).congr_fderiv (by ext v; simp [add_comm])
 have d2 : ∀ z ∈ U, |(fderiv ℝ Φ z).det| = z 0 ^ m * bs (as z) ^ m := fun z (hz : 0 < z 0) => by
   rw [(cd z).fderiv, ← bt (as z)]
   refine k7 hz (b0 _) (fun _ => cR _ _) ?_ fun i => ?_
   · have h0 : bv (ab 0) = 0 := by
      ext j; change (ab (0 : Fin (m + 1))) j.succ = 0; simp [aD, Fin.succ_ne_zero]
     change ((proj (0 : Fin (m + 1))) (ab 0)) • bu (as z) + z 0 • bX (as z) (bv (ab 0)) = _
     simp [h0, aD]
   · have hs : bv (ab i.succ) = ab i := by
      ext j; change (ab i.succ) j.succ = (ab i) j; simp [aD, Fin.succ_inj]
     change ((proj (0 : Fin (m + 1))) (ab i.succ)) •
      bu (as z) + z 0 • bX (as z) (bv (ab i.succ)) = _
     simp [hs, aD, (Fin.succ_ne_zero i).symm]
 have eE : volume ((Φ '' U)ᶜ) = 0 := by
  refine gu (t := (fun p : ℝ × aa m => ac p.1 p.2) '' (univ ×ˢ {0})) (fun x hx => ?_) ?_
  · by_cases e2 : as x = 0
    · exact ⟨(x 0, 0), ⟨trivial, rfl⟩, by dsimp only; rw [← e2, b8]⟩
    · exfalso; apply hx
      have eF : 0 < ‖x‖ := cO.mpr fun h0 => e2 (by ext j; simp [h0, as])
      have ha : ‖x‖⁻¹ • x ≠ -ab 0 := fun h => e2 (by
       ext j; have hj := a4 (fun w : aa (m + 1) => w j.succ) h
       simp only [dd, aw, PiLp.neg_apply, aD, db, ↓reduceIte, neg_zero] at hj
       exact (eR.mp hj).resolve_left (inv_ne_zero eF.ne'))
      obtain ⟨y, hy⟩ : ‖x‖⁻¹ • x ∈ range bu := by
       rw [← bd]; exact ⟨by simp [norm_smul, inv_mul_cancel₀ eF.ne'], ha⟩
      refine ⟨ac ‖x‖ y, eF, ?_⟩
      have fn : as (ac ‖x‖ y) = y := by ext j; simp [as, dZ]
      dsimp only [Φ]; rw [ch, fn, hy, smul_inv_smul₀ eF.ne']
  · have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have e1 := gQ m
    rw [← (eb m).map_eq, e1.map_apply, preimage_image_eq _ e1.injective, Measure.prod_prod,
     ig (0 : aa m), bD]
 have g0 : Ms (U.indicator fun z : aa (m + 1) => ofReal (z 0 ^ m) *
   (ofReal (bs (as z) ^ m) * F (z 0 • bu (as z)))) := by
  refine kp ?_ e0
  exact (bb.comp (((cA) 0).pow m).measurable).mul
   ((bb.comp ((gn.comp (hX m)).pow m).measurable).mul
    (fp.comp (((cA) 0).smul (o.comp (hX m))).measurable))
 have fc := eb m
 rw [← setLIntegral_univ, ← kG (ae_eq_univ.mpr eE),
  lintegral_image_eq_lintegral_abs_det_fderiv_mul volume e0
   (fun z _ => (cd z).hasFDerivWithinAt) c3 F,
  bn e0 fun z (hz : 0 < z 0) => by
   rw [← (cd z).fderiv, d2 z hz, a8 (bc hz.le m), aR],
  ← bZ e0, ← fc.map_eq, dy g0 fc.measurable,
  fG (fun p : ℝ × aa m => (U.indicator fun z : aa (m + 1) =>
   ofReal (z 0 ^ m) * (ofReal (bs (as z) ^ m) * F (z 0 • bu (as z)))) (ac p.1 p.2))
   (g0.comp fc.measurable).aemeasurable,
  ← bZ a6]
 refine df fun r => ?_
 have fn : ∀ y : aa m, as (ac r y) = y := fun _ => by
  ext j; simp [as, dZ]
 by_cases hr : 0 < r
 · rw [eM (show r ∈ Ioi (0 : ℝ) from hr), dt (G := fun θ => F (r • θ)) (fp.comp (by fun_prop)),
    ← dG _ (show Ms fun y => ofReal (bs y ^ m) * F (r • bu y) from
     (bb.comp (gn.pow m).measurable).mul (fp.comp (o.const_smul r).measurable))]
   exact df fun y => by
    dsimp only; rw [eM (show ac r y ∈ U from hr), ch, fn]
 · rw [fv (show r ∉ Ioi (0 : ℝ) from hr)]; simp [show ∀ y : aa m, ac r y ∉ U from fun _ => hr]
private lemma gV {s : ℝ} (hs : -1 < s) :
  (∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ s * exp (-(r ^ 2)))) = ofReal (Gamma ((s + 1) / 2) / 2) := by
 have ha : 0 < (s + 1) / 2 := by linarith
 have o : ofReal (Gamma ((s + 1) / 2)) = ∫⁻ x in Ioi (0 : ℝ),
    ofReal (exp (-x) * x ^ ((s + 1) / 2 - 1)) := by
  rw [Gamma_eq_integral ha, dB (GammaIntegral_convergent ha)]
  filter_upwards [aE a6] with x (hx : 0 < x)
  exact aW (exp_nonneg _) (dc hx.le _)
 have bv : (fun r : ℝ => r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext x; simp only [fM, Set.mem_Ioi]
  exact ⟨fun ⟨r, hr, c0⟩ => c0 ▸ sq_pos_of_pos hr, fun hx => ⟨sqrt x, bO.mpr hx, sq_sqrt hx.le⟩⟩
 have b0 : InjOn (fun r : ℝ => r ^ 2) (Ioi (0 : ℝ)) := fun cs ae cR bt h => by
  have h1 : 0 < cs := ae; have h2 : 0 < cR := bt; nlinarith
 rw [← bv, lintegral_image_eq_lintegral_abs_deriv_mul a6
  (fun r _ => (iu 2 r).hasDerivWithinAt) b0] at o
 have w : ∀ r ∈ Ioi (0 : ℝ), ofReal |((2 : ℕ) : ℝ) * r ^ (2 - 1)| *
    ofReal (exp (-(r ^ 2)) * (r ^ 2) ^ ((s + 1) / 2 - 1)) =
   ofReal 2 * ofReal (r ^ s * exp (-(r ^ 2))) := by
  intro r hr; have z : 0 < r := hr; rw [← a8 (ay _), ← a8 (by norm_num)]; congr 1
  have h1 : |((2 : ℕ) : ℝ) * r ^ (2 - 1)| = 2 * r := by
   simp [abs_of_pos (mul_pos two_pos z)]
  have h2 : (r ^ 2) ^ ((s + 1) / 2 - 1) = r ^ (s - 1) := by
   rw [← bw r 2, ← dn z.le]; congr 1; push_cast; ring
  have h3 : r * r ^ (s - 1) = r ^ s := by
   have := (cM z 1 (s - 1)).symm; rw [jz] at this; exact this.trans (by congr 1; ring)
  rw [h1, h2]
  calc 2 * r * (exp (-(r ^ 2)) * r ^ (s - 1))
        = 2 * ((r * r ^ (s - 1)) * exp (-(r ^ 2))) := by ring
   _ = 2 * (r ^ s * exp (-(r ^ 2))) := by rw [h3]
 have bd : Ms (fun r : ℝ => ofReal (r ^ s * exp (-(r ^ 2)))) := bb.comp ((b3.pow_const s).mul
   (fH.measurable.comp (b3.pow_const 2).neg))
 rw [bn a6 w, dG _ bd] at o
 have cd : ofReal (Gamma ((s + 1) / 2) / 2) = (ofReal 2)⁻¹ * ofReal (Gamma ((s + 1) / 2)) := by
  rw [fa, a8 (by positivity), ENNReal.ofReal_inv_of_pos cb]
 rw [cd, o, ← aR, ENNReal.inv_mul_cancel (eC.mpr cb).ne' i3, b4]
private lemma lz (k : ℕ) :
  (∫⁻ x : aa k, ofReal (exp (-(‖x‖ ^ 2)))) = ofReal (π ^ ((k : ℝ) / 2)) := by
 induction k with
 | zero =>
  have r : (volume : Measure (aa 0)) univ = 1 := by
   rw [← (hJ 0).map_eq, cW (bG 0).measurable
    jd]; change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) _ = 1; simp
  simp [show ∀ x : aa 0, x = 0 from fun x => Subsingleton.elim x 0, r]
 | succ k ih =>
  have h1 : (∫⁻ t : ℝ, ofReal (exp (-(t ^ 2)))) = ofReal (π ^ ((1 : ℝ) / 2)) := by
   have hn : (∫⁻ t in (Ioi (0 : ℝ))ᶜ, ofReal (exp (-(t ^ 2)))) =
     ∫⁻ t in Ioi (0 : ℝ), ofReal (exp (-(t ^ 2))) := by
    rw [compl_Ioi, kG Iio_ae_eq_Iic.symm,
     ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp]
   have w : (∫⁻ t in Ioi (0 : ℝ), ofReal (exp (-(t ^ 2)))) = ofReal (Gamma (1 / 2) / 2) := by
    simpa using gV (s := 0) (by norm_num)
   rw [← lintegral_add_compl _ a6, hn, w,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    Gamma_one_half_eq, fV]
  rw [← (eb k).lintegral_comp_emb (gQ k)]
  have o := kH (μ := (volume : Measure ℝ)) (ν := (volume : Measure (aa k)))
   (f := fun t : ℝ => ofReal (exp (-(t ^ 2))))
   (g := fun u : aa k => ofReal (exp (-(‖u‖ ^ 2))))
   (bb.comp (by fun_prop)).aemeasurable
   (bb.comp (by fun_prop)).aemeasurable
  simp_rw [co, neg_add, exp_add, a8 (exp_nonneg _)]
  rw [o, h1, ih, ← a8 (by positivity), ← cM pi_pos]; congr 2; push_cast; ring
private lemma ev {m : ℕ} (hm : 1 ≤ m) :
  rH m (mS (0 : aa (m + 1)) 1) = ofReal (ad m) := by
 have hF : Ms (fun x : aa (m + 1) => ofReal (exp (-(‖x‖ ^ 2)))) := bb.comp
   (fH.measurable.comp (bf.measurable.pow_const 2).neg)
 have o := lintegral_polar hm hF; rw [lz (m + 1)] at o
 have bd : ∀ r ∈ Ioi (0 : ℝ), ofReal (r ^ m) * (∫⁻ θ in mS (0 : aa (m + 1)) 1,
     ofReal (exp (-(‖r • θ‖ ^ 2))) ∂rH m) =
   rH m (mS (0 : aa (m + 1)) 1) * ofReal ((r : ℝ) ^ (m : ℝ) * exp (-(r ^ 2))) := by
  intro r hr; have ae : 0 < r := hr
  have z : ∀ θ ∈ mS (0 : aa (m + 1)) 1, ofReal (exp (-(‖r • θ‖ ^ 2))) =
     ofReal (exp (-(r ^ 2))) := fun θ b0 => by
   have h1 : ‖θ‖ = 1 := by simpa using b0
   simp [norm_smul, h1, abs_of_pos ae]
  rw [bn aq z, dV, et, bw, a8 (bc ae.le m)]; ring
 have w : Ms (fun r : ℝ => ofReal ((r : ℝ) ^ (m : ℝ) * exp (-(r ^ 2)))) :=
  bb.comp ((b3.pow_const (m : ℝ)).mul (fH.measurable.comp (b3.pow_const 2).neg))
 rw [bn a6 bd, dG _ w, gV (by linarith [cp (α := ℝ) m])] at o
 have cd : 0 < Gamma (((m : ℝ) + 1) / 2) / 2 := cj (cJ (by positivity)) cb
 have bv : ofReal (π ^ (((m + 1 : ℕ) : ℝ) / 2)) = ofReal (ad m) *
    ofReal (Gamma (((m : ℝ) + 1) / 2) / 2) := by
  rw [← a8 (aI m).le]; congr 1; unfold ad; push_cast
  field_simp [(cJ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 2)).ne']
 rw [bv, aO (rH m _), aO (ofReal (ad m))] at o; exact (km (eC.mpr cd).ne' i3).mp o.symm
private lemma c9 {m : ℕ} (hm : 1 ≤ m) :
  (rH m (mS (0 : aa (m + 1)) 1)).toReal = ad m := by
 rw [ev hm, eg (aI m).le]
private lemma bA {m : ℕ} (hm : 1 ≤ m) :
  IsFiniteMeasure ((rH m).restrict (mS (0 : aa (m + 1)) 1)) :=
 ⟨by rw [et, ev hm]; exact b7⟩
private lemma jP {d : ℕ} (hd : 1 ≤ d) :
  0 < μH[(d : ℝ)] (sD d) ∧ μH[(d : ℝ)] (sD d) < ⊤ := by
 rw [sD, sphere, iK d, ev hd]; have o : 0 < cK d := gk d
 refine ⟨ENNReal.mul_pos (by simp) (eC.mpr (aI d)).ne',
  eh (ENNReal.inv_lt_top.mpr (by exact_mod_cast o)) b7⟩
private lemma h5 {m : ℕ} (hm : 1 ≤ m) {f : aa (m + 1) → ℝ}
  (cR : Ms f) (c0 : Integrable f volume) :
  (∫ x : aa (m + 1), f x) = ∫ r in Ioi (0 : ℝ), r ^ m *
   (∫ o in mS (0 : aa (m + 1)) 1, f (r • o) ∂rH m) := by
 have := bA hm
 have hnn : ∀ {g : aa (m + 1) → ℝ}, Ms g → (∀ x, 0 ≤ g x) → Integrable g volume →
   IntegrableOn (fun r : ℝ => r ^ m * ∫ o in mS (0 : aa (m + 1)) 1, g (r • o) ∂rH m) (Ioi 0) ∧
   (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun o => g (r • o)) (mS 0 1) (rH m)) ∧
   (∫ x, g x) = ∫ r in Ioi (0 : ℝ), r ^ m * ∫ o in mS (0 : aa (m + 1)) 1, g (r • o) ∂rH m := by
  intro g ae z eE
  have c1 : Ms (fun p : ℝ × aa (m + 1) => g (p.1 • p.2)) := ae.comp (aB.smul aU).measurable
  have bt := lintegral_polar hm (F := fun x => ofReal (g x)) (bb.comp ae)
  have b0 : (∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ m) * ∫⁻ o in mS (0 : aa (m + 1)) 1, ofReal (g (r • o))
     ∂rH m) < ⊤ := by
   rw [← bt]; refine b2 (fI fun x => ?_) eE.hasFiniteIntegral
   rw [← ofReal_norm, ai, aJ (z x)]
  have e1 : Ms (fun r : ℝ => ofReal (r ^ m) * ∫⁻ o in mS (0 : aa (m + 1)) 1, ofReal (g (r • o))
     ∂rH m) :=
   (bb.comp (b3.pow_const m)).mul (bb.comp c1).lintegral_prod_right'
  have bv : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
    IntegrableOn (fun o => g (r • o)) (mS 0 1) (rH m) := by
   filter_upwards [ae_lt_top e1 b0.ne, aE a6] with r c2 hr
   have eu : Ms (fun o : aa (m + 1) => g (r • o)) := ae.comp (by fun_prop)
   refine ⟨eu.aestronglyMeasurable, (ea _).mpr ?_⟩
   have h0 : ofReal (r ^ m) ≠ 0 := (eC.mpr (dj hr m)).ne'
   have hs : (∫⁻ o in mS (0 : aa (m + 1)) 1, ofReal (g (r • o)) ∂rH m) < ⊤ := by
    by_contra ht; rw [d7, top_le_iff] at ht; simp [ht, ENNReal.mul_top h0] at c2
   exact b2 (fI fun o => by
    rw [ai, aJ (z _)]) hs
  have cd : AEStronglyMeasurable (fun r : ℝ => r ^ m *
    ∫ o in mS (0 : aa (m + 1)) 1, g (r • o) ∂rH m)
    (volume.restrict (Ioi 0)) :=
   ((b3.pow_const m).mul c1.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  have w : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
    ofReal (r ^ m * ∫ o in mS (0 : aa (m + 1)) 1, g (r • o) ∂rH m) =
    ofReal (r ^ m) * ∫⁻ o in mS (0 : aa (m + 1)) 1, ofReal (g (r • o)) ∂rH m := by
   filter_upwards [bv, aE a6] with r hi (hr : 0 < r)
   rw [a8 (bc hr.le m), dB hi (au fun _ => z _)]
  refine ⟨⟨cd, (ea _).mpr (lt_of_eq_of_lt (eZ ?_) b0)⟩, bv, ?_⟩
  · filter_upwards [w, aE a6] with r he (hr : 0 < r)
    rw [ai, aJ (aW (bc hr.le m) (dx fun _ => z _)), he]
  · rw [cH (au z) ae.aestronglyMeasurable, bt, ← eZ w, ← cH
      ((aE a6).mono fun r (hr : 0 < r) => aW (bc hr.le m) (dx fun _ => z _)) cd]
 let fp : aa (m + 1) → ℝ := fun x => max (f x) 0; let fn : aa (m + 1) → ℝ := fun x => max (-f x) 0
 have bd : f = fun x => fp x - fn x := funext fun x => by
  dsimp only [fp, fn]; rcases le_total 0 (f x) with h | h
  · rw [eo h, em (by linarith), cv]
  · rw [em h, eo (by linarith), gM, neg_neg]
 have c3 : Integrable fp := c0.pos_part; have cs : Integrable fn := c0.neg.pos_part
 obtain ⟨dt, d2, eF⟩ := hnn (cR.max aK) (fun _ => bK _ _) c3
 obtain ⟨e2, f2, e0⟩ := hnn (g := fn) (cR.neg.max aK) (fun _ => bK _ _) cs
 conv_lhs => rw [bd]
 rw [bW c3 cs, eF, e0, ← bW dt e2]
 refine cm ?_
 filter_upwards [d2, f2] with r d1 fk
 rw [← mul_sub, ← bW d1 fk]; congr 1; exact a0 aq fun o _ => (dq bd _).symm
private lemma lintegral_slice {m : ℕ} (hm : 2 ≤ m) {g : aa (m + 1) → En}
  (bt : Ms g) :
  (∫⁻ z in mS (0 : aa (m + 1)) 1, g z ∂rH m) = ∫⁻ φ in Ioo 0 π, ofReal (sin φ ^ (m - 1)) *
    ∫⁻ w in mS (0 : aa m) 1, g (ac (cos φ) (sin φ • w)) ∂rH (m - 1) := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
 have eE : 1 ≤ k := by omega
 have := bA eE; simp only [bN]
 let rf : ℝ → En := fun r => ofReal (r ^ (k + 1) * exp (-(r ^ 2)))
 have c0 : Ms rf := by dsimp only [rf]; fun_prop
 let cR : En := ∫⁻ r in Ioi (0 : ℝ), rf r
 have eu : cR = ofReal (Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2) / 2) := by
  have h := gV (s := ((k + 1 : ℕ) : ℝ)) (by linarith [cp (α := ℝ) k])
  exact (bn a6 fun r (hr : 0 < r) => by
   dsimp only [rf]; rw [← bw]).trans h
 have hc0 : cR ≠ 0 := eu ▸ (eC.mpr (cQ (cJ (by positivity)))).ne'; have fk : cR ≠ ⊤ := eu ▸ b7.ne
 refine (km hc0 fk).mp ?_
 let H : aa (k + 2) → En := fun x => ofReal (exp (-(‖x‖ ^ 2))) * g (‖x‖⁻¹ • x)
 have b0 : Ms H := Measurable.mul (by fun_prop) (bt.comp (bf.measurable.inv.smul b3))
 have hL : (∫⁻ x, H x) = cR * ∫⁻ z in mS (0 : aa (k + 2)) 1, g z ∂rH (k + 1) := by
  rw [lintegral_polar (by omega) b0, ← lintegral_mul_const _ c0]
  refine bn a6 fun r (hr : 0 < r) => ?_
  have bv : ∀ z ∈ mS (0 : aa (k + 2)) 1, H (r • z) = ofReal (exp (-(r ^ 2))) * g z := fun z hz => by
   dsimp only [H]; rw [aV, show ‖z‖ = 1 by simpa using hz, aX, ai, ax hr, inv_smul_smul₀ hr.ne']
  rw [bn aq bv, dG _ bt, ← aR, ← a8 (bc hr.le _)]
 have ae := eb (k + 1)
 have d1 : Ms (fun p : (ℝ × ℝ) × aa (k + 1) => ac (p.1.1 / sqrt (p.1.1 ^ 2 + p.1.2 ^ 2))
    ((p.1.2 / sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)) • p.2)) := by
  have dl : Ms (fun p : (ℝ × ℝ) × aa (k + 1) => sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)) := by fun_prop
  exact ae.measurable.comp ((((aB.comp aB).measurable.div dl)).prodMk
   (((aU.comp aB).measurable.div dl).smul cL))
 let G2 : ℝ × ℝ → En := fun q => ofReal (q.2 ^ k * exp (-(q.1 ^ 2 + q.2 ^ 2))) *
   ∫⁻ w in mS (0 : aa (k + 1)) 1, g (ac (q.1 / sqrt (q.1 ^ 2 + q.2 ^ 2))
     ((q.2 / sqrt (q.1 ^ 2 + q.2 ^ 2)) • w)) ∂rH k
 have dt : Ms G2 := Measurable.mul (by fun_prop) (bt.comp d1).lintegral_prod_right'
 have hR : (∫⁻ x, H x) = cR * ∫⁻ φ in Ioo 0 π, ofReal (sin φ ^ k) * ∫⁻ w in mS (0 : aa (k + 1)) 1,
    g (ac (cos φ) (sin φ • w)) ∂rH k := by
  rw [← ae.map_eq, dy b0 ae.measurable, fG (fun q : ℝ × aa (k + 1) => H (ac q.1 q.2))
    (b0.comp ae.measurable).aemeasurable]
  have e1 : ∀ t : ℝ, (∫⁻ y : aa (k + 1), H (ac t y)) = ∫⁻ o in Ioi (0 : ℝ), G2 (t, o) := fun t => by
   rw [lintegral_polar (F := fun y => H (ac t y)) eE (b0.comp (ae.measurable.comp (aK.prodMk b3)))]
   refine bn a6 fun o (cd : 0 < o) => ?_
   have bv : ∀ w ∈ mS (0 : aa (k + 1)) 1, H (ac t (o • w)) = ofReal (exp (-(t ^ 2 + o ^ 2))) *
      g (ac (t / sqrt (t ^ 2 + o ^ 2)) ((o / sqrt (t ^ 2 + o ^ 2)) • w)) := fun w hw => by
    have e0 : ‖ac t (o • w)‖ ^ 2 = t ^ 2 + o ^ 2 := by
     rw [co, aV, show ‖w‖ = 1 by simpa using hw, aX, ai, ax cd]
    dsimp only [H]
    rw [e0, show ‖ac t (o • w)‖ = sqrt (t ^ 2 + o ^ 2) by
     rw [← cF (aH _), e0]]
    congr 2; ext i
    exact cases (by simp [ch, div_eq_inv_mul])
     (fun j => by simp [dZ, div_eq_inv_mul, mul_assoc]) i
   have e2 : Ms (fun x : aa (k + 1) =>
     g (ac (t / sqrt (t ^ 2 + o ^ 2)) ((o / sqrt (t ^ 2 + o ^ 2)) • x))) :=
    bt.comp (d1.comp ((aK (a := (t, o))).prodMk b3))
   rw [bn aq bv, dG _ e2, ← aR, ← a8 (bc cd.le k)]
  simp_rw [e1]
  have c3 : polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo 0 π) = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
   ext ⟨t, o⟩; constructor
   · rintro ⟨⟨r, φ⟩, ⟨hr, fn⟩, heq⟩
     simp only [polarCoord_symm_apply, Prod.mk.injEq] at heq; exact ⟨trivial, heq.2 ▸ bE hr (ce fn)⟩
   · rintro ⟨_, cd : 0 < o⟩
     have c2 : (t, o) ∈ polarCoord.source := inr cd.ne'; have bd := polarCoord.map_source c2
     simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at bd
     refine ⟨polarCoord (t, o), ⟨bd.1, ?_, bd.2.2⟩, polarCoord.left_inv c2⟩
     by_contra hle
     have h2 : (polarCoord (t, o)).1 * sin (polarCoord (t, o)).2 = o :=
      (Prod.mk.inj (polarCoord.left_inv c2)).2
     nlinarith [bd.1, mul_nonpos_of_nonneg_of_nonpos bd.1.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (d7.mp hle) bd.2.1.le)]
  have bv : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 π,
    ofReal |(fderivPolarCoordSymm p).det| * G2 (polarCoord.symm p) =
     rf p.1 * (ofReal (sin p.2 ^ k) * ∫⁻ w in mS (0 : aa (k + 1)) 1,
       g (ac (cos p.2) (sin p.2 • w)) ∂rH k) := by
   rintro ⟨r, φ⟩ ⟨hr, _⟩
   have cs : 0 < r := hr; have fc : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * cX φ
   rw [det_fderivPolarCoordSymm, ax cs]
   simp only [G2, rf, polarCoord_symm_apply, fc, cF cs.le, ft _ cs.ne']
   rw [bq, show r ^ k * sin φ ^ k * exp (-(r ^ 2)) = (r ^ k * exp (-(r ^ 2))) * sin φ ^ k by ring,
    a8 (by positivity), ← aR, ← aR,
    ← a8 cs.le,
    show r * (r ^ k * exp (-(r ^ 2))) = r ^ (k + 1) * exp (-(r ^ 2)) by
     rw [fZ]; ring, aR]
  have eF : Ms (fun φ : ℝ => ofReal (sin φ ^ k) * ∫⁻ w in mS (0 : aa (k + 1)) 1,
     g (ac (cos φ) (sin φ • w)) ∂rH k) :=
   Measurable.mul (by fun_prop) (lb
                       (bt.comp (ae.measurable.comp ((bJ.comp aB).measurable.prodMk
                        ((bF.comp aB).measurable.smul cL)))))
  rw [show (∫⁻ t : ℝ, ∫⁻ o in Ioi (0 : ℝ), G2 (t, o)) =
    ∫⁻ q in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), G2 q by
    change _ = ∫⁻ q in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), G2 q ∂(volume.prod volume)
    rw [← Measure.prod_restrict, Measure.restrict_univ, fG G2 dt.aemeasurable],
   ← c3, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (a6.prod bi)
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono fun p hp => show p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π from
      ⟨hp.1, by linarith [hp.2.1, pi_pos], hp.2.2⟩) G2,
   bn (a6.prod bi) bv]
  exact (show (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 π, rf p.1 *
    (ofReal (sin p.2 ^ k) * ∫⁻ w in mS (0 : aa (k + 1)) 1, g (ac (cos p.2) (sin p.2 • w)) ∂rH k)) =
   ∫⁻ p, rf p.1 * (ofReal (sin p.2 ^ k) * ∫⁻ w in mS (0 : aa (k + 1)) 1,
     g (ac (cos p.2) (sin p.2 • w)) ∂rH k)
    ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 π)) by
   rw [Measure.prod_restrict]; rfl).trans
   (kH c0.aemeasurable eF.aemeasurable)
 rw [← hL, hR]
private lemma lA {m : ℕ} (hm : 2 ≤ m) {o : aa (m + 1)}
  (w : ‖o‖ = 1) {g : ℝ → En} (ae : Ms g) :
  (∫⁻ r in mS (0 : aa (m + 1)) 1, g (inner ℝ o r) ∂rH m) = ofReal (ad (m - 1)) * ∫⁻ φ in Ioo 0 π,
     g (cos φ) * ofReal (sin φ ^ (m - 1)) := by
 obtain ⟨Q, hQ⟩ := cy (aS (k := m + 1) 0) w; have b0 := j1 m Q.toIsometryEquiv
 have bt : Ms (Q.toIsometryEquiv : aa (m + 1) → aa (m + 1)) := Q.continuous.measurable
 have bd : Q.toIsometryEquiv ⁻¹' mS (0 : aa (m + 1)) 1 = mS 0 1 := by
  ext z; simp
 have bv : (∫⁻ r in mS (0 : aa (m + 1)) 1, g (inner ℝ o r) ∂rH m) =
   ∫⁻ r in mS (0 : aa (m + 1)) 1, g (r 0) ∂rH m := by
  conv_lhs => rw [← b0]
  rw [Measure.restrict_map bt aq, bd, dy (f := fun r => g (inner ℝ o r))
    (ae.comp (al.inner bm).measurable) bt]
  refine df fun r => ?_
  rw [← hQ]; change g (inner ℝ (Q (ab 0)) (Q r)) = _; rw [Q.inner_map_map, bI]
 have cd : rH (m - 1) (mS (0 : aa m) 1) = ofReal (ad (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ev (by omega)
 rw [bv, lintegral_slice (g := fun r => g (r 0)) hm (ae.comp ((cA) 0).measurable),
  ← dG _ (show Ms fun φ : ℝ => g (cos φ) * ofReal (sin φ ^ (m - 1)) from
   (ae.comp bJ.measurable).mul (by fun_prop))]
 refine bn bi fun φ _ => ?_
 simp only [ch, dV, et, cd]
 rw [aO (g (cos φ)), ← aR, aO (ofReal (sin φ ^ (m - 1))), aR, aO (ofReal (sin φ ^ (m - 1)))]
private lemma ey {m : ℕ} (hm : 2 ≤ m) {o : aa (m + 1)}
  (cd : ‖o‖ = 1) {g : ℝ → ℝ} (dt : Ms g)
  (eF : ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ M) :
  (∫ r in mS (0 : aa (m + 1)) 1, g (inner ℝ o r) ∂rH m) = ad (m - 1) *
    ∫ φ in (0 : ℝ)..Real.pi, g (cos φ) * sin φ ^ (m - 1) := by
 obtain ⟨M, hM⟩ := eF; have := bA (by omega : 1 ≤ m)
 have d2 : ∀ r ∈ mS (0 : aa (m + 1)) 1, inner ℝ o r ∈ Icc (-1 : ℝ) 1 := by
  intro r c3; have h1 : ‖r‖ = 1 := by simpa using c3
  exact cx.mp (by simpa [cd, h1] using cz o r)
 have cs : ∀ {h : ℝ → ℝ}, Ms h → (∀ t, 0 ≤ h t) → (∀ t ∈ Icc (-1 : ℝ) 1, h t ≤ max M 0) →
   (∫ r in mS (0 : aa (m + 1)) 1, h (inner ℝ o r) ∂rH m) = ad (m - 1) *
     ∫ φ in Ioo 0 π, h (cos φ) * sin φ ^ (m - 1) := by
  intro h ae c0 c1; have dl := lA hm cd (g := fun t => ofReal (h t)) (bb.comp ae)
  have eE : Ms (fun r : aa (m + 1) => h (inner ℝ o r)) := ae.comp (al.inner bm).measurable
  rw [cH (au fun r => c0 _) eE.aestronglyMeasurable, dl, kC, eg (aI _).le]; congr 1
  have hnn : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)), 0 ≤ h (cos φ) * sin φ ^ (m - 1) := by
   filter_upwards [aE bi] with φ bv
   exact aW (c0 _) (bc (sin_pos_of_pos_of_lt_pi bv.1 bv.2).le _)
  rw [cH hnn ((ae.comp bJ.measurable).mul (bF.measurable.pow_const _)).aestronglyMeasurable]
  congr 1
  refine bn bi fun φ bv => ?_
  rw [a8 (c0 _)]
 let gp : ℝ → ℝ := fun t => max (g t) 0; let gn : ℝ → ℝ := fun t => max (-g t) 0
 have w : ∀ t ∈ Icc (-1 : ℝ) 1, gp t ≤ max M 0 := fun t ht =>
  max_le_max ((le_abs_self _).trans (hM t ht)) le_rfl
 have bd : ∀ t ∈ Icc (-1 : ℝ) 1, gn t ≤ max M 0 := fun t ht =>
  max_le_max ((neg_le_abs _).trans (hM t ht)) le_rfl
 have cR : ∀ {h : ℝ → ℝ}, Ms h → (∀ t ∈ Icc (-1 : ℝ) 1, |h t| ≤ max M 0) →
   Integrable (fun r => h (inner ℝ o r)) ((rH m).restrict (mS 0 1)) := fun {h} ae c1 =>
  e8 (aY (max M 0))
   (ae.comp (al.inner bm).measurable).aestronglyMeasurable
   (by filter_upwards [aE aq] with r c3
       exact c1 _ (d2 r c3))
 have b0 : ∀ {h : ℝ → ℝ}, Ms h → (∀ t ∈ Icc (-1 : ℝ) 1, |h t| ≤ max M 0) →
   Integrable (fun φ => h (cos φ) * sin φ ^ (m - 1)) (volume.restrict (Ioo 0 π)) := fun {h} ae c1 =>
  e8 (aY (max M 0))
   ((ae.comp bJ.measurable).mul (bF.measurable.pow_const _)).aestronglyMeasurable
   (by filter_upwards [aE bi] with φ bv
       have hsp := sin_pos_of_pos_of_lt_pi bv.1 bv.2; rw [ai, aF, aJ (bc hsp.le _)]
       calc |h (cos φ)| * sin φ ^ (m - 1)
             ≤ max M 0 * 1 := c6 (c1 _ (cos_mem_Icc φ)) (c5 hsp.le (fb φ)) (bc hsp.le _) (bK _ _)
        _ = max M 0 := aX _)
 have c2 : ∀ t, g t = gp t - gn t := fun t => by
  simp only [gp, gn]; rcases le_total 0 (g t) with h | h
  · rw [eo h, em (by linarith), cv]
  · rw [em h, eo (by linarith), gM, neg_neg]
 have z : Ms gp := dt.max aK; have bt : Ms gn := dt.neg.max aK
 have h1 : (∫ r in mS (0 : aa (m + 1)) 1, g (inner ℝ o r) ∂rH m) =
   (∫ r in mS (0 : aa (m + 1)) 1, gp (inner ℝ o r) ∂rH m) -
   ∫ r in mS (0 : aa (m + 1)) 1, gn (inner ℝ o r) ∂rH m := by
  rw [← bW (cR z fun t ht => by rw [aJ (bK _ _)]; exact w t ht)
   (cR bt fun t ht => by rw [aJ (bK _ _)]; exact bd t ht)]
  exact cm (au fun r => c2 _)
 rw [h1, cs z (fun _ => bK _ _) w, cs bt (fun _ => bK _ _) bd, ← mul_sub, ← bW
   (b0 z fun t ht => by rw [aJ (bK _ _)]; exact w t ht)
   (b0 bt fun t ht => by rw [aJ (bK _ _)]; exact bd t ht),
  cU pi_pos.le, j4]
 congr 1; exact cm (au fun φ => by dsimp only; rw [← sub_mul, ← c2])
private lemma lo {d : ℕ} (hd : 3 ≤ d) {e : aa d} (he : ‖e‖ = 1) :
  (∫ w in mS (0 : aa d) 1, |inner ℝ e w| ∂rH (d - 1)) = ad d / π := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
 have hk : 2 ≤ k := by omega
 simp only [bN]
 rw [ey hk he bl.measurable ⟨1, fun t ht => by rw [abs_abs]; exact cx.mpr ht⟩]
 have b0 : Ct (fun φ : ℝ => |cos φ| * sin φ ^ (k - 1)) := (bl.comp bJ).mul (bF.pow (k - 1))
 have z := (iI (b0.intervalIntegrable (μ := volume) 0 (π / 2))
  (b0.intervalIntegrable (μ := volume) (π / 2) π)).symm
 rw [z]
 have ae : ∀ φ : ℝ, Hd (fun ψ => sin ψ ^ k / (k : ℝ))
   (cos φ * sin φ ^ (k - 1)) φ := fun φ => by
  have bv : (k : ℝ) ≠ 0 := by positivity
  refine (((iu k (sin φ)).comp φ (cg φ)).div_const (k : ℝ)).congr_deriv ?_
  field_simp [bv]
 have bd : (∫ φ in (0 : ℝ)..(π / 2), |cos φ| * sin φ ^ (k - 1)) = 1 / (k : ℝ) := by
  have hc : EqOn (fun φ => |cos φ| * sin φ ^ (k - 1))
    (fun φ => cos φ * sin φ ^ (k - 1)) (Set.uIcc 0 (π / 2)) := by
   intro φ o; rw [dW (by positivity)] at o
   have bt : 0 ≤ cos φ := i4 ⟨by linarith [o.1, pi_pos], o.2⟩
   dsimp only; rw [aJ bt]
  rw [d9 hc, f1 (fun φ _ => ae φ) ((bJ.mul (bF.pow _)).intervalIntegrable (μ := volume) _ _)]
  simp [show k ≠ 0 by omega]
 have r : (∫ φ in (π / 2)..Real.pi, |cos φ| * sin φ ^ (k - 1)) = 1 / (k : ℝ) := by
  have hc : EqOn (fun φ => |cos φ| * sin φ ^ (k - 1))
    (fun φ => -(cos φ * sin φ ^ (k - 1))) (Set.uIcc (π / 2) π) := by
   intro φ o; rw [dW (by linarith [pi_pos])] at o
   have bt : cos φ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le o.1 (by linarith [o.2, pi_pos])
   dsimp only; rw [abs_of_nonpos bt, neg_mul]
  rw [d9 hc, f1 (fun φ _ => (ae φ).neg)
    ((bJ.mul (bF.pow _)).neg.intervalIntegrable (μ := volume) _ _)]
  simp [show k ≠ 0 by omega]
 rw [bd, r]; unfold ad
 have cR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast show k - 1 + 1 = k by omega
 have hg1 : Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1 / 2) = ((k : ℝ) / 2) * Gamma ((k : ℝ) / 2) := by
  rw [show ((k + 1 : ℕ) : ℝ) / 2 + 1 / 2 = (k : ℝ) / 2 + 1 by push_cast; ring, dp (by positivity)]
 have cs : π ^ (((k + 1 : ℕ) : ℝ) / 2 + 1 / 2) = π ^ ((k : ℝ) / 2) * π := by
  rw [show ((k + 1 : ℕ) : ℝ) / 2 + 1 / 2 = (k : ℝ) / 2 + 1 by push_cast; ring, cM pi_pos, jz]
 rw [cR, show (((k + 1 : ℕ) : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) / 2 + 1 / 2 by ring, hg1, cs]
 have bv : (k : ℝ) ≠ 0 := by positivity
 have cd : Gamma ((k : ℝ) / 2) ≠ 0 := (cJ (by positivity)).ne'; field_simp [bv, cd, pi_pos.ne']
 ring
private lemma iW {d : ℕ} (hd : 3 ≤ d) {e : aa d} (he : ‖e‖ = 1) :
  (∫ w in mS (0 : aa d) 1, inner ℝ e w ^ 2 ∂rH (d - 1)) = ad (d - 1) / (d : ℝ) := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
 have hk : 2 ≤ k := by omega
 simp only [bN]
 have := bA (by omega : 1 ≤ k)
 let I : ℝ := ad (k - 1) * ∫ φ in (0 : ℝ)..Real.pi, cos φ ^ 2 * sin φ ^ (k - 1)
 have r : ∀ u : aa (k + 1), ‖u‖ = 1 → (∫ w in mS (0 : aa (k + 1)) 1, inner ℝ u w ^ 2 ∂rH k) = I :=
  fun u hu => ey hk hu (g := fun t => t ^ 2) (b3.pow_const 2)
   ⟨1, fun t ht => by rw [aJ (aj t)]; nlinarith [ht.1, ht.2]⟩
 have o : (∑ j : Fin (k + 1), ∫ w in mS (0 : aa (k + 1)) 1, inner ℝ (ab j) w ^ 2 ∂rH k) = ad k := by
  rw [← eG _ fun j _ => e8 (aY (1 : ℝ)) ((al.inner bm).pow 2).aestronglyMeasurable
    (by filter_upwards [aE aq] with w hw
        have h1 : ‖w‖ = 1 := by simpa using hw
        have ae := cz (ab j) w; simp only [aS, h1, aX] at ae; rw [ai, aJ (aj _), ← aT]
        nlinarith [ay (inner ℝ (ab j) w)])]
  have z : ∀ w ∈ mS (0 : aa (k + 1)) 1,
    (∑ j : Fin (k + 1), inner ℝ (ab j) w ^ 2) = (1 : ℝ) := fun w hw => by
   have h1 : ‖w‖ = 1 := by simpa using hw
   have := a4 (· ^ 2) h1
   simpa [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
  rw [a0 aq z, cI, aw, aX, Measure.real, c9 (by omega)]
 simp_rw [r _ (aS _), Finset.sum_const, gx, eL, nsmul_eq_mul] at o
 rw [r e he, iB (by positivity), aO, o]
private lemma iT {d : ℕ} (hd : 3 ≤ d) {e : aa d} (he : ‖e‖ = 1) :
  (∫ w in mS (0 : aa d) 1, inner ℝ e w ^ 4 ∂rH (d - 1)) =
   3 * ad (d - 1) / ((d : ℝ) * ((d : ℝ) + 2)) := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
 have hk : 2 ≤ k := by omega
 have hsq := iW hd he; simp only [bN] at hsq ⊢
 rw [ey hk he (g := fun t => t ^ 2) (b3.pow_const 2)
  ⟨1, fun t ht => by rw [aJ (aj t)]; nlinarith [ht.1, ht.2]⟩] at hsq
 rw [ey hk he (g := fun t => t ^ 4) (b3.pow_const 4)
  ⟨1, fun t ht => by
   have h2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
   rw [aJ (by positivity)]; nlinarith [aj t]⟩]
 have bt : ∀ φ : ℝ, Hd (fun ψ => cos ψ ^ 3 * sin ψ ^ k)
   ((k : ℝ) * (cos φ ^ 4 * sin φ ^ (k - 1)) - 3 * (cos φ ^ 2 * sin φ ^ (k - 1) -
     cos φ ^ 4 * sin φ ^ (k - 1))) φ := fun φ => by
  have h1 := ((iu 3 (cos φ)).comp φ (dg φ)).mul ((iu k (sin φ)).comp φ (cg φ))
  refine h1.congr_deriv (Eq.symm ?_)
  have cs : sin φ ^ (k - 1) * sin φ ^ 2 = sin φ ^ k * sin φ := by
   rw [← pow_add, ← pow_succ, show k - 1 + 2 = k + 1 by omega]
  have cd : sin φ ^ 2 = 1 - cos φ ^ 2 := by
   linear_combination cX φ
  calc (k : ℝ) * (cos φ ^ 4 * sin φ ^ (k - 1)) -
        3 * (cos φ ^ 2 * sin φ ^ (k - 1) - cos φ ^ 4 * sin φ ^ (k - 1))
        = (k : ℝ) * cos φ ^ 4 * sin φ ^ (k - 1) -
         3 * cos φ ^ 2 * (sin φ ^ (k - 1) * sin φ ^ 2) := by
         rw [cd]; ring
   _ = ((3 : ℕ) : ℝ) * cos φ ^ (3 - 1) * -sin φ * sin φ ^ k +
    cos φ ^ 3 * ((k : ℝ) * sin φ ^ (k - 1) * cos φ) := by
    rw [cs]; norm_num; ring
 let f2 : ℝ → ℝ := fun φ => cos φ ^ 2 * sin φ ^ (k - 1)
 let f4 : ℝ → ℝ := fun φ => cos φ ^ 4 * sin φ ^ (k - 1)
 have ae : IntervalIntegrable f2 volume 0 π := ((bJ.pow 2).mul (bF.pow _)).intervalIntegrable
   (μ := volume) _ _
 have r : IntervalIntegrable f4 volume 0 π := ((bJ.pow 4).mul (bF.pow _)).intervalIntegrable
   (μ := volume) _ _
 have z := f1 (a := 0) (b := π)
  (fun φ _ => bt φ) ((r.const_mul (k : ℝ)).sub ((ae.sub r).const_mul 3))
 simp only [sin_pi, sin_zero, zero_pow (show k ≠ 0 by omega), bD, sub_self] at z
 rw [gO (r.const_mul _) ((ae.sub r).const_mul _), f7, f7, gO ae r] at z
 have o : (((k : ℝ) + 1) + 2) * (ad (k - 1) * ∫ φ in (0 : ℝ)..Real.pi, f4 φ) =
   3 * (ad (k - 1) * ∫ φ in (0 : ℝ)..Real.pi, f2 φ) := by
  have : ((k : ℝ) + 3) * (∫ φ in (0 : ℝ)..Real.pi, f4 φ) =
   3 * ∫ φ in (0 : ℝ)..Real.pi, f2 φ := by linarith
  calc (((k : ℝ) + 1) + 2) * (ad (k - 1) * ∫ φ in (0 : ℝ)..Real.pi, f4 φ)
        = ad (k - 1) * (((k : ℝ) + 3) * ∫ φ in (0 : ℝ)..Real.pi, f4 φ) := by ring
   _ = 3 * (ad (k - 1) * ∫ φ in (0 : ℝ)..Real.pi, f2 φ) := by rw [this]; ring
 change ad (k - 1) * (∫ φ in (0 : ℝ)..Real.pi, f4 φ) = _
 change ad (k - 1) * (∫ φ in (0 : ℝ)..Real.pi, f2 φ) = _ at hsq; rw [hsq] at o; push_cast at o ⊢
 have b0 : (k : ℝ) + 1 ≠ 0 := by positivity
 have hd3 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
 rw [iB (mul_ne_zero b0 hd3)]; field_simp [b0] at o; linarith
private noncomputable def dN {k : ℕ} (f : aa k → ℝ) (x : aa k) : aa k :=
 toLp 2 fun i : Fin k => fderiv ℝ f x (ab i)
private noncomputable def aL {k : ℕ} (f : aa k → ℝ) (x : aa k) : aa k :=
 dN f x - inner ℝ x (dN f x) • x
private lemma gF {k : ℕ} (f : aa k → ℝ) (x v : aa k) :
  inner ℝ (dN f x) v = fderiv ℝ f x v := by
 have o : (∑ i : Fin k, v i • ab i) = v := by ext i; simp [aD]
 conv_rhs => rw [← o, cD]
 rw [gv]; simp [dN, map_smul, smul_eq_mul]
private lemma ja {k : ℕ} (f : aa k → ℝ) {x : aa k} (hx : ‖x‖ = 1) :
  inner ℝ x (aL f x) = 0 := by
 simp [aL, inner_sub_right, inner_smul_right, hx]
private lemma gW {k : ℕ} (f : aa k → ℝ) {x v : aa k}
  (o : inner ℝ x v = 0) :
  inner ℝ (aL f x) v = fderiv ℝ f x v := by
 simp [aL, inner_sub_left, inner_smul_left, o, gF]
private lemma lD {k : ℕ} {f : aa k → ℝ} (hf : Differentiable ℝ f)
  (Q : aa k ≃ₗᵢ[ℝ] aa k) (x : aa k) :
  aL (f ∘ Q) x = Q.symm (aL f (Q x)) := by
 have w : fderiv ℝ (f ∘ Q) x = (fderiv ℝ f (Q x)).comp Q.toLinearIsometry.toContinuousLinearMap :=
  ((hf (Q x)).hasFDerivAt.comp x Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
 have r : dN (f ∘ Q) x = Q.symm (dN f (Q x)) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [gF, w, iN, show Q.toLinearIsometry.toContinuousLinearMap v = Q v from rfl, ← gF,
   ← Q.symm.inner_map_map, Q.symm_apply_apply]
 have o : inner ℝ x (Q.symm (dN f (Q x))) = inner ℝ (Q x) (dN f (Q x)) := by
  rw [← Q.inner_map_map, Q.apply_symm_apply]
 simp [aL, r, o, map_sub, map_smul]
private lemma gl {k : ℕ} {f : aa k → ℝ} (hf : ContDiff ℝ 1 f) :
  Ct (aL f) := by
 have o : Ct (dN f) := by
  rw [dH]; intro i
  exact (ContinuousLinearMap.apply ℝ ℝ (ab i)).continuous.comp (hf.continuous_fderiv a1)
 exact o.sub ((Continuous.inner (𝕜 := ℝ) bm o).smul bm)
private noncomputable def du {d : ℕ} (f : aa (d + 1) → ℝ) (o : ℝ) : ℝ :=
 (1 / (2 * o)) * ∫ x in sD d, (if |f x| < o then ‖aL f x‖ else 0) ∂rH d
private lemma lH {m : ℕ} {f : aa (m + 2) → ℝ}
  {L : aa (m + 1) →ₗ[ℝ] aa (m + 2)} {L' : aa m →ₗ[ℝ] aa (m + 2)}
  {z : aa (m + 2)} (hz : ‖z‖ = 1) (d1 : Injective L)
  (eu : ∀ v, inner ℝ z (L v) = 0)
  (fc : ∀ i : Fin m, L' (ab i) = L (ab i.succ))
  (fp : ∀ v, inner ℝ (aL f z) (L v) = v 0) :
  aA L * ‖aL f z‖ = aA L' := by
 let g := aL f z; have hg1 : inner ℝ g (L (ab 0)) = 1 := by simp [g, fp]
 have fk : 0 < ‖g‖ := cO.mpr fun h0 => by simp [h0] at hg1
 have hg : inner ℝ z g = 0 := ja f hz
 have f3 : ∀ i : Fin m, inner ℝ g (L' (ab i)) = 0 := fun i => by
  rw [fc i, fp]; simp [aD, (Fin.succ_ne_zero i).symm]
 have cd : L' = L.comp (∑ i : Fin m,
   (proj i : aa m →L[ℝ] ℝ).toLinearMap.smulRight (ab i.succ)) := by
  refine LinearMap.ext fun u => ?_
  have hu : (∑ i : Fin m, u i • ab i) = u := by ext i; simp [aD]
  conv_lhs => rw [← hu, cD]
  simp [fc, map_smul]
 have e1 : Injective L' := fun hE hx h => by
  rw [cd] at h; have hi := d1 h; ext i; have := a4 (fun v : aa (m + 1) => v i.succ) hi
  simpa [aD, Fin.succ_inj] using this
 have f2 : ∀ u, inner ℝ z (L' u) = 0 := fun u => by rw [cd]; exact eu _
 have d2 : ∀ u, inner ℝ g (L' u) = 0 := fun u => by
  have hu : (∑ i : Fin m, u i • ab i) = u := by ext i; simp [aD]
  rw [← hu, cD, inner_sum]; exact kD fun i _ => by rw [bh, ar, f3 i, bD]
 let ν : aa (m + 2) := ‖g‖⁻¹ • g
 have g0 : ‖ν‖ = 1 := by simp [ν, norm_smul, inv_mul_cancel₀ fk.ne']
 let W : Submodule ℝ (aa (m + 2)) := LinearMap.range L'; have e2 : finrank ℝ W = m := by
  rw [LinearMap.finrank_range_of_inj e1, iU]
 let W1 : Submodule ℝ (aa (m + 2)) := span ℝ {g} ⊔ W; have bt : g ∉ W := by
  rintro ⟨u, hu⟩
  have := d2 u; rw [hu, am] at this; nlinarith
 have dt : finrank ℝ W1 = m + 1 := by
  have bv : Disjoint (span ℝ {g}) W := by
   rw [Submodule.disjoint_def]; intro x e0 gs; rw [gb] at e0; obtain ⟨c, rfl⟩ := e0
   by_cases hc : c = 0
   · simp [hc]
   · exact absurd ((Submodule.smul_mem_iff W hc).mp gs) bt
  have := k1 (span ℝ {g}) W
  rw [bv.eq_bot, finrank_bot, di, finrank_span_singleton (cO.mp fk), e2] at this
  have h1 : finrank ℝ W1 + 0 = 1 + m := this; omega
 have r : z ∉ W1 := by
  intro f4; rw [kM] at f4; obtain ⟨hC, eF, hw, ⟨u, rfl⟩, hsum⟩ := f4; rw [gb] at eF
  obtain ⟨c, rfl⟩ := eF; have := a4 (inner ℝ z) hsum; rw [a7, ar, hg, f2 u, am, hz] at this
  norm_num at this
 have hh : span ℝ {z} ⊔ W1 = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  have bv : Disjoint (span ℝ {z}) W1 := by
   rw [Submodule.disjoint_def]; intro x e0 gs; rw [gb] at e0; obtain ⟨c, rfl⟩ := e0
   by_cases hc : c = 0
   · simp [hc]
   · exact absurd ((Submodule.smul_mem_iff W1 hc).mp gs) r
  have := k1 (span ℝ {z}) W1; have g2 : z ≠ 0 := fun h0 => by simp [h0] at hz
  rw [bv.eq_bot, finrank_bot, di, finrank_span_singleton g2, dt] at this; rw [this, iU]; omega
 have c3 : L (ab 0) ∈ span ℝ {z} ⊔ W1 := hh ▸ Submodule.mem_top; rw [kM] at c3
 obtain ⟨hF, c2, hA, dl, cR⟩ := c3; rw [gb] at c2; obtain ⟨a, rfl⟩ := c2
 rw [kM] at dl; obtain ⟨hv, eE, hy, ⟨w, rfl⟩, hy34⟩ := dl; rw [gb] at eE; obtain ⟨b, rfl⟩ := eE
 rw [← hy34] at cR; have he : a = 0 := by
  have := a4 (inner ℝ z) cR; rw [eu, a7, a7, ar, ar, am, hz, hg, f2 w] at this; linarith
 have hb : b = (‖g‖ ^ 2)⁻¹ := by
  have := a4 (inner ℝ g) cR; rw [hg1, he, d3, dM, a7, ar, am, d2 w, di] at this
  exact eq_inv_of_mul_eq_one_left this
 have hm : L (ab 0) = ‖g‖⁻¹ • ν + L' w := by
  rw [← cR, he, d3, dM, hb]; simp [ν, smul_smul, sq]
 let S : aa (m + 1) →ₗ[ℝ] aa (m + 1) :=
  (proj (0 : Fin (m + 1)) : aa (m + 1) →L[ℝ] ℝ).toLinearMap.smulRight
    (‖g‖ • (ab 0 - ac 0 w)) +
   ∑ i : Fin m, (proj i.succ : aa (m + 1) →L[ℝ] ℝ).toLinearMap.smulRight (ab i.succ)
 have g1 : S (ab 0) = ‖g‖ • (ab 0 - ac 0 w) := by
  have ho : (ab (k := m + 1) 0) 0 = 1 := by simp [aD]
  have h1 : (∑ i : Fin m, ((ab (k := m + 1) 0) i.succ) • ab (k := m + 1) i.succ) = 0 :=
   kD fun i _ => by simp [aD]
  have hS : S (ab 0) = ((ab (k := m + 1) 0) 0) • (‖g‖ • (ab 0 - ac 0 w)) +
    (∑ i : Fin m, ((ab (k := m + 1) 0) i.succ) • ab i.succ) := by
   simp only [S, LinearMap.add_apply, j8, kz]; rfl
  rw [hS, ho, dr, h1, di]
 have fn : ∀ i : Fin m, S (ab i.succ) = ab i.succ := fun i => by
  have h0 : (ab (k := m + 1) i.succ) 0 = 0 := by
   simp [aD, (Fin.succ_ne_zero i).symm]
  have h1 : (∑ j : Fin m, ((ab (k := m + 1) i.succ) j.succ) •
    ab (k := m + 1) j.succ) = ab i.succ := by
   rw [hH i (fun j _ hj => by simp [aD, Fin.succ_inj, hj]) (by simp)]
   simp [aD]
  have hS : S (ab i.succ) = ((ab (k := m + 1) i.succ) 0) • (‖g‖ • (ab 0 - ac 0 w)) +
    (∑ j : Fin m, ((ab (k := m + 1) i.succ) j.succ) • ab j.succ) := by
   simp only [S, LinearMap.add_apply, j8, kz]; rfl
  rw [hS, h0, d3, dM, h1]
 have gp : |LinearMap.det S| = ‖g‖ := by
  let b0 := (basisFun (Fin (m + 1)) ℝ).toBasis; let MS := toMatrix b0 b0 S
  have o : ∀ j : Fin (m + 1), MS 0 j = if j = 0 then ‖g‖ else 0 := fun j => by
   refine cases ?_ (fun j' => ?_) j
   · change (S (ab 0)) 0 = ‖g‖; simp [g1]
   · change (S (ab j'.succ)) 0 = if j'.succ = 0 then ‖g‖ else 0
     simp [fn j', aD, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm]
  have c1 : MS.submatrix Fin.succ Fin.succ = 1 := by
   ext i j; change (S (ab j.succ)) i.succ = (1 : Matrix (Fin m) (Fin m) ℝ) i j
   simp [fn j, aD, Matrix.one_apply, Fin.succ_inj]
  have ht : MS.det = ‖g‖ := by
   rw [kd, hH 0 (fun j _ hj => by simp [o j, hj]) (by simp)]
   simp [o 0, c1]
  rw [← gf b0 S, ht, ax fk]
 have cs : aA (L.comp S) = aA L * ‖g‖ := by
  obtain ⟨Q, A, hk⟩ := gN L d1; rw [hk, LinearMap.comp_assoc, gg, gg, LinearMap.det_comp, aF, gp]
 have gn : (L.comp S) (ab 0) = ν := by
  have hr : L (ac 0 w) = L' w := by
   have hc0 : ac 0 w = ∑ i : Fin m, w i • ab i.succ := by
    ext i
    refine cases (by simp [aD, (Fin.succ_ne_zero _).symm])
     (fun j => by simp [aD, Fin.succ_inj]) i
   have hl : L' w = L (∑ i : Fin m, w i • ab i.succ) := by
    rw [cd]; simp only [g9, kz, j8]; rfl
   rw [hl, hc0]
  simp [LinearMap.comp_apply, g1, map_smul, map_sub, hm, hr, smul_smul, mul_inv_cancel₀ fk.ne']
 have c0 : aA (L.comp S) = aA L' := by
  let bd : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
   Matrix.of fun i j => inner ℝ ((L.comp S) (ab i)) ((L.comp S) (ab j))
  let ae : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => inner ℝ (L' (ab i)) (L' (ab j))
  have o : ∀ j : Fin (m + 1), bd 0 j = if j = 0 then 1 else 0 := fun j => by
   refine cases ?_ (fun j' => ?_) j
   · change inner ℝ ((L.comp S) (ab 0)) ((L.comp S) (ab 0)) = 1; rw [gn, am, g0, bM]
   · change inner ℝ ((L.comp S) (ab 0)) (L (S (ab j'.succ))) = if j'.succ = 0 then 1 else 0
     rw [if_neg (db j'), gn, fn j', ← fc j']; simp [ν, inner_smul_left, f3 j']
  have c1 : bd.submatrix Fin.succ Fin.succ = ae := by
   ext i j; simp [bd, ae, fn, fc]
  change sqrt bd.det = sqrt ae.det; congr 1
  rw [kd, hH 0 (fun j _ hj => by simp [o j, hj]) (by simp)]
  simp [o 0, c1]
 rw [← cs, c0]
private lemma lh {k : ℕ} {F G : aa k → aa k} {ρ : ℝ}
  (cR : DifferentiableOn ℝ G (mB 0 ρ))
  (c1 : cN (fun w => fderiv ℝ F (G w)) (mB 0 ρ))
  (c0 : ∀ w ∈ mB (0 : aa k) ρ, (fderiv ℝ F (G w)).toLinearMap.det ≠ 0)
  (d1 : ∀ w ∈ mB (0 : aa k) ρ, ∀ v, fderiv ℝ F (G w) (fderiv ℝ G w v) = v) :
  ContDiffOn ℝ 1 G (mB 0 ρ) := by
 let o : Set (aa k) := mB 0 ρ; let b0 := (basisFun (Fin k) ℝ).toBasis
 let MF : aa k → Matrix (Fin k) (Fin k) ℝ := fun w => toMatrix b0 b0 (fderiv ℝ F (G w)).toLinearMap
 have ae : ∀ (s : Finset (Fin k)) (g : Fin k → aa k) (r : Fin k),
   (∑ j ∈ s, g j) r = ∑ j ∈ s, (g j) r := by
  intro s g r; induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih => rw [e5 hat, e5 hat, ← ih]; rfl
 refine contDiffOn_succ_of_fderivWithin (n := 0) cR (by simp) (contDiffOn_zero.mpr ?_)
 have bv : EqOn (fderivWithin ℝ G o) (fun w =>
   ∑ i : Fin k, (∑ j : Fin k, (((MF w).det)⁻¹ * (MF w).adjugate i j) •
    (proj j : aa k →L[ℝ] ℝ)).smulRight (ab i)) o := fun w hw => by
  rw [fderivWithin_eq_fderiv (bo.uniqueDiffWithinAt hw) (cR.differentiableAt (bo.mem_nhds hw))]
  refine ew fun v => ?_
  let y := fderiv ℝ G w v; have c3 : (MF w).mulVec y.ofLp = v.ofLp := by
   ext i; rw [← a4 (fun z : aa k => z i) (d1 w hw v)]
   have hy : fderiv ℝ F (G w) y = fderiv ℝ F (G w) (∑ j : Fin k, y j • ab j) :=
    a4 _ (by ext r; simp [aD])
   rw [hy, cD]; simp_rw [bh]; rw [ae]
   exact aQ (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ) fun j _ => aO (MF w i j) (y j)
  have bd : (MF w).adjugate.mulVec v.ofLp = (MF w).det • y.ofLp := by
   rw [← c3, kq, kA, kE, kN]
  have dl : (MF w).det ≠ 0 := by simpa [MF, LinearMap.det_toMatrix] using c0 w hw
  ext i; have hi := a4 (fun z : Fin k → ℝ => (MF w).det⁻¹ * z i) bd
  have d2 : ((∑ r : Fin k, (∑ j : Fin k,
    ((MF w).det⁻¹ * (MF w).adjugate r j) • (proj j : aa k →L[ℝ] ℝ)).smulRight
    (ab (k := k) r)) v) i =
    (MF w).det⁻¹ * ∑ j : Fin k, (MF w).adjugate i j * v j := by
   simp only [jk, k6, e4]
   rw [ae, hH i (fun r _ hr => by simp [aD, hr.symm]) (by simp)]
   simp [aD, Finset.mul_sum, mul_assoc]
  rw [d2]; simpa [mulVec, dotProduct, inv_mul_cancel_left₀ dl] using hi.symm
 have cs : ∀ i j, cN (fun w => MF w i j) o := fun i j => ((cA) i).comp_continuousOn
   ((ContinuousLinearMap.apply ℝ _ (ab j)).continuous.comp_continuousOn c1)
 have bt : cN (fun w => (MF w).det) o := by
  simp only [eH]
  exact ex _ fun σ _ => eD.mul (fo _ fun i _ => cs (σ i) i)
 have cd : ∀ i j, cN (fun w => (MF w).adjugate i j) o := fun i j => by
  simp only [Matrix.adjugate_apply, eH]
  refine ex _ fun σ _ => eD.mul (fo _ fun r _ => ?_)
  by_cases dt : σ r = j
  · simp only [ki, dt, ite_true]; exact eD
  · simp only [ki, dt, ite_false]; exact cs (σ r) r
 refine ContinuousOn.congr ?_ bv
 exact ex _ fun i _ => ((ContinuousLinearMap.smulRightL ℝ (aa k) (aa k)).flip
   (ab i)).continuous.comp_continuousOn
   (ex _ fun j _ => ((bt.inv₀ fun w hw => by
      simpa [MF, LinearMap.det_toMatrix] using c0 w hw).mul
     (cd i j)).smul eD)
private lemma ls {k : ℕ} (L : aa k →L[ℝ] aa k)
  (z : L.toLinearMap.det ≠ 0) : Injective L := by
 intro bd w h12; let v : aa k := bd - w; have hv : L v = 0 := by rw [d6, h12, sub_self]
 let b0 := (basisFun (Fin k) ℝ).toBasis; let M := toMatrix b0 b0 L.toLinearMap
 have ae : M.det ≠ 0 := by simpa [M, LinearMap.det_toMatrix] using z
 have o : ∀ (s : Finset (Fin k)) (g : Fin k → aa k) (i : Fin k),
   (∑ j ∈ s, g j) i = ∑ j ∈ s, (g j) i := by
  intro s g i; induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih => rw [e5 hat, e5 hat, ← ih]; rfl
 have bv : M.mulVec v.ofLp = 0 := by
  ext i; have hi : (L (∑ j : Fin k, v j • ab j)) i = 0 := by
   rw [show (∑ j : Fin k, v j • ab j) = v by ext r; simp [aD], hv]; rfl
  rw [cD] at hi; simp_rw [bh] at hi; change ∑ j : Fin k, M i j * v j = 0; rw [← hi, o]
  exact aQ rfl fun j _ => aO (M i j) (v j)
 have h0 : M.det • v.ofLp = 0 := by
  rw [← kN v.ofLp, ← kE, ← kA, ← kq, bv, Matrix.mulVec_zero]
 refine eQ.mp ?_
 ext i; exact (eR.mp (dq h0 i)).resolve_left ae
private lemma lJ {m : ℕ} {f : aa (m + 2) → ℝ} (c0 : Differentiable ℝ f)
  {o : aa (m + 1) → aa (m + 2)} {ρ : ℝ}
  (bv : ContDiffOn ℝ 1 o (mB 0 ρ))
  (r : ∀ w ∈ mB (0 : aa (m + 1)) ρ, ‖o w‖ = 1)
  (ae : ∀ w ∈ mB (0 : aa (m + 1)) ρ, Injective (fderiv ℝ o w))
  (cd : ∀ w ∈ mB (0 : aa (m + 1)) ρ, f (o w) = w 0)
  {s : aa m} (hw : ac 0 s ∈ mB (0 : aa (m + 1)) ρ)
  (b0 : ∀ i : Fin m, fderiv ℝ (fun s' => o (ac 0 s')) s (ab i) = fderiv ℝ o (ac 0 s) (ab i.succ)) :
  aA (fderiv ℝ o (ac 0 s)).toLinearMap * ‖aL f (o (ac 0 s))‖ =
   aA (fderiv ℝ (fun s' => o (ac 0 s')) s).toLinearMap := by
 have bd := ((bv.differentiableOn a1).differentiableAt (bo.mem_nhds hw)).hasFDerivAt
 have z : ∀ v, inner ℝ (o (ac 0 s)) (fderiv ℝ o (ac 0 s) v) = 0 := fun v => by
  have h1 := i0 bd
  have h0 : Hf (fun w => inner ℝ (o w) (o w))
    (0 : aa (m + 1) →L[ℝ] ℝ) (ac 0 s) :=
   (ie (1 : ℝ) _).congr_of_eventuallyEq (by
    filter_upwards [bo.mem_nhds hw] with w' bt
    rw [am, r w' bt, bM])
  have he := a4 (fun L : aa (m + 1) →L[ℝ] ℝ => L v) (h1.unique h0)
  change (2 : ℝ) * inner ℝ (o (ac 0 s)) (fderiv ℝ o (ac 0 s) v) = 0 at he; linarith
 have cR : ∀ v, inner ℝ (aL f (o (ac 0 s))) (fderiv ℝ o (ac 0 s) v) = v 0 := fun v => by
   rw [gW f (z v)]; have h1 := ((c0 (o (ac 0 s))).hasFDerivAt.comp (ac 0 s) bd).fderiv
   have h2 : fderiv ℝ (f ∘ o) (ac 0 s) = (proj 0 : aa (m + 1) →L[ℝ] ℝ) :=
    (((proj 0 : aa (m + 1) →L[ℝ] ℝ).hasFDerivAt (x := ac 0 s)).congr_of_eventuallyEq (by
     filter_upwards [bo.mem_nhds hw] with w' bt
     exact cd w' bt)).fderiv
   exact a4 (fun L : aa (m + 1) →L[ℝ] ℝ => L v) (h1.symm.trans h2)
 exact lH (r _ hw) (ae _ hw) z b0 cR
private lemma kw {d : ℕ} (Q : aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1)) :
  ContDiffOn ℝ 1 (fun u : aa d => Q (bg 1 u)) (mB 0 1) ∧ (Q (bg 1 (0 : aa d)) = Q (ab 0)) ∧
   (∀ u ∈ mB (0 : aa d) 1, ‖Q (bg 1 u)‖ = 1) ∧
   InjOn (fun u : aa d => Q (bg 1 u)) (mB 0 1) ∧
   (∀ u ∈ mB (0 : aa d) 1, Injective (fderiv ℝ (fun w : aa d => Q (bg 1 w)) u)) ∧
   Hf (fun u : aa d => Q (bg 1 u))
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
     (∑ j : Fin d, (proj j).smulRight (ab j.succ))) 0 := by
 let B : Set (aa d) := mB 0 1; let H : aa d → aa (d + 1) := fun u => Q (bg 1 u)
 have ae : ContDiffOn ℝ 1 H B := by
  refine Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
   (dI (cC.mul fun u hu => ?_) eN)
  have c0 : ‖u‖ < 1 := by simpa [B] using hu
  have hsq : (fun w : aa d => 1 - ‖w‖ ^ 2) = fun w => 1 - ∑ i : Fin d, (w i) ^ 2 := by
   ext w; simp [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [show (fun w : aa d => sqrt (1 - ‖w‖ ^ 2)) =
   fun w => sqrt (1 - ∑ i : Fin d, (w i) ^ 2) from funext fun w => by rw [dq hsq w]]
  exact (contDiffAt_sqrt (by rw [← dq hsq u]; nlinarith [aH u])).comp_contDiffWithinAt u
   ((cC.sub (fE fun i _ => ((dT i).pow 2).contDiffOn)) u hu)
 have cd : H 0 = Q (ab 0) := a4 Q (by
  ext i; refine cases (by simp [bg])
   (fun j => by simp [bg, aD, Fin.succ_ne_zero]) i)
 have o : ∀ u ∈ B, ‖H u‖ = 1 := fun u hu => by
  have c0 : ‖u‖ < 1 := by simpa [B] using hu
  rw [Q.norm_map]; have hsq : ‖bg 1 u‖ ^ 2 = 1 := by
   rw [bg, co, b4, sq_sqrt (by nlinarith [aH u])]; ring
  nlinarith [aH (bg 1 u)]
 have bv : InjOn H B := fun _ _ _ _ h => by
  have h' := Q.injective h; ext i; exact a4 (fun x : aa (d + 1) => x i.succ) h'
 have bd : ∀ u ∈ B, Injective (fderiv ℝ H u) := fun u hu z r hv => by
  have hd : DifferentiableAt ℝ (bg (m := d) 1) u := by
   rw [show (bg (m := d) 1) = Q.symm ∘ H by ext w; simp [H]]
   exact Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp u
    ((ae.differentiableOn a1).differentiableAt (bo.mem_nhds hu))
  have cR : fderiv ℝ (bg 1) u z = fderiv ℝ (bg 1) u r := Q.injective (by
    have bt : fderiv ℝ H u =
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (bg 1) u) :=
     (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u hd.hasFDerivAt).fderiv
    rw [bt] at hv; exact hv)
  ext i; have hc : ∀ w, (proj i.succ) (fderiv ℝ (bg 1) u w) = w i := fun w => by
   have h1 := ((proj i.succ).hasFDerivAt.comp u hd.hasFDerivAt).fderiv
   have h2 := (proj i : aa d →L[ℝ] ℝ).hasFDerivAt (x := u) |>.fderiv
   exact a4 (fun L : aa d →L[ℝ] ℝ => L w) (h1.symm.trans h2)
  rw [← hc z, ← hc r, cR]
 have b0 : Hf H
   (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ j : Fin d, (proj j).smulRight (ab j.succ))) 0 := by
  have h1 : Hf (fun u : aa d => inner ℝ u u) (0 : aa d →L[ℝ] ℝ) 0 :=
   (i0 (gD (0 : aa d))).congr_fderiv
    (ew fun v => by change (2 : ℝ) * inner ℝ (0 : aa d) v = 0; simp)
  have hsq : Hf (fun u : aa d => 1 - ‖u‖ ^ 2) (0 : aa d →L[ℝ] ℝ) 0 := by
   rw [show (fun u : aa d => 1 - ‖u‖ ^ 2) = fun u => 1 - inner ℝ u u by
    ext u; rw [am]]
   exact ((ie (1 : ℝ) (0 : aa d)).sub h1).congr_fderiv (by simp)
  have cs : Hf (fun u : aa d => (1 : ℝ) * sqrt (1 - ‖u‖ ^ 2))
    (0 : aa d →L[ℝ] ℝ) 0 :=
   (((jt (by norm_num : (1 - ‖(0 : aa d)‖ ^ 2) ≠ 0)).comp_hasFDerivAt
    0 hsq).const_mul (1 : ℝ)).congr_fderiv (by ext v; simp)
  exact (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
   (hI cs (gD (0 : aa d)))).congr_fderiv (by ext v; simp)
 exact ⟨ae, cd, o, bv, bd, b0⟩
private lemma lE {k : ℕ} {F : aa k → aa k}
  (cR : ContDiffOn ℝ 1 F (mB 0 1)) (eF : OpenPartialHomeomorph (aa k) (aa k))
  (b0 : ∀ u ∈ eF.source, eF.symm (F u) = u)
  (ae : ∀ w ∈ eF.target, F (eF.symm w) = w) {ρ : ℝ}
  (r : mB (0 : aa k) ρ ⊆ eF.target ∩ eF.symm ⁻¹'
   {u ∈ eF.source | u ∈ mB (0 : aa k) (1 / 2) ∧ (fderiv ℝ F u).toLinearMap.det ≠ 0}) :
  ContDiffOn ℝ 1 eF.symm (mB 0 ρ) ∧ ∀ w ∈ mB (0 : aa k) ρ, Injective (fderiv ℝ eF.symm w) := by
 let dl : Set (aa k) := mB 0 ρ
 have bd : ∀ w ∈ dl, DifferentiableAt ℝ eF.symm w ∧
   ∀ v, fderiv ℝ F (eF.symm w) (fderiv ℝ eF.symm w v) = v := fun w hw => by
  have o := r hw; let u := eF.symm w; have eu : u ∈ mB (0 : aa k) 1 := ed (by norm_num) o.2.2.1
  have bt := ls (fderiv ℝ F u) o.2.2.2
  let Au : aa k ≃L[ℝ] aa k := (LinearEquiv.ofBijective (fderiv ℝ F u).toLinearMap
   ⟨bt, iL.mp bt⟩).toContinuousLinearEquiv
  have bv : ContDiffAt ℝ 1 F u := cR.contDiffAt (bo.mem_nhds eu)
  have c1 : Hf F (Au : aa k →L[ℝ] aa k) u := (bv.differentiableAt a1).hasFDerivAt
  let z := bv.hasStrictFDerivAt' c1 a1; let e2 := z.toOpenPartialHomeomorph F
  have dt : F u = w := ae w o.1; have cd : eF.symm =ᶠ[𝓝 w] e2.symm := by
   have c0 : u ∈ e2.source := z.mem_toOpenPartialHomeomorph_source
   have c3 : w ∈ e2.target := dt ▸ e2.map_source c0
   filter_upwards [gy (gy (eF.open_target.mem_nhds o.1) (e2.open_target.mem_nhds c3))
    ((eF.continuousOn_invFun.continuousAt (eF.open_target.mem_nhds o.1)).preimage_mem_nhds
     ((eF.open_source.inter e2.open_source).mem_nhds ⟨o.2.1, c0⟩))]
    with w' ⟨⟨ht1, _⟩, ⟨_, hs2⟩⟩
   have h2 : e2.symm (F (eF.symm w')) = eF.symm w' := e2.left_inv hs2
   rw [ae w' ht1] at h2; exact h2.symm
  have hsd : Hf eF.symm (Au.symm : aa k →L[ℝ] aa k) w :=
   (show Hf e2.symm (Au.symm : aa k →L[ℝ] aa k) w by
    rw [← dt]; exact z.to_localInverse.hasFDerivAt).congr_of_eventuallyEq cd
  exact ⟨hsd.differentiableAt, fun v => by rw [hsd.fderiv]; exact Au.apply_symm_apply v⟩
 have _ := b0
 refine ⟨lh (fun w hw => (bd w hw).1.differentiableWithinAt)
  ((cR.continuousOn_fderiv_of_isOpen bo le_rfl).comp
   (eF.continuousOn_invFun.mono fun w hw => (r hw).1)
   fun w hw => ed (by norm_num) (r hw).2.2.1)
  (fun w hw => (r hw).2.2.2) (fun w hw => (bd w hw).2),
  fun w hw d1 c2 hv => by
   rw [← (bd w hw).2 d1, ← (bd w hw).2 c2, hv]⟩
set_option maxHeartbeats 600000 in
private lemma lu {m : ℕ} {f : aa (m + 2) → ℝ}
  (hf : ContDiff ℝ 1 f) (ae : aa (m + 2))
  (hU : ae ∈ {x ∈ sD (m + 1) | f x = 0}) (h4 : aL f ae ≠ 0) :
  ∃ (U : Set (aa (m + 2))) (ρ : ℝ) (Φ : aa (m + 1) → aa (m + 2)), IsOpen U ∧ ae ∈ U ∧ 0 < ρ ∧
   ContDiffOn ℝ 1 Φ (mB 0 ρ) ∧
   InjOn Φ (mB 0 ρ) ∧
   (∀ w ∈ mB (0 : aa (m + 1)) ρ, Injective (fderiv ℝ Φ w)) ∧
   (∀ w ∈ mB (0 : aa (m + 1)) ρ, f (Φ w) = w 0) ∧
   ({w : aa (m + 1) | |w 0| ≤ ρ / 2 ∧ ‖as w‖ ≤ ρ / 2} ⊆ mB 0 ρ) ∧
   (sD (m + 1) ∩ U = Φ '' {w : aa (m + 1) | |w 0| < ρ / 2 ∧ ‖as w‖ < ρ / 2}) ∧
   ({x ∈ sD (m + 1) | f x = 0} ∩ U = (fun s : aa m => Φ (ac 0 s)) '' mB 0 (ρ / 2)) ∧
   ContDiffOn ℝ 1 (fun s : aa m => Φ (ac 0 s)) (mB 0 (ρ / 2)) ∧
   InjOn (fun s : aa m => Φ (ac 0 s)) (mB 0 (ρ / 2)) ∧
   (∀ s ∈ mB (0 : aa m) (ρ / 2), Injective (fderiv ℝ (fun s' : aa m => Φ (ac 0 s')) s)) ∧
   (∀ s ∈ mB (0 : aa m) (ρ / 2), aA (fderiv ℝ Φ (ac 0 s)).toLinearMap * ‖aL f (Φ (ac 0 s))‖ =
     aA (fderiv ℝ (fun s' : aa m => Φ (ac 0 s')) s).toLinearMap) := by
 have l9 : Differentiable ℝ f := hf.differentiable a1; rcases hU with ⟨ht, hx⟩
 have g2 : ‖ae‖ = 1 := by simpa [sD, sphere] using ht
 let c0 : ℝ := ‖aL f ae‖; have fp : 0 < c0 := cO.mpr h4; let d1 : aa (m + 2) := c0⁻¹ • aL f ae
 have hm : ‖d1‖ = 1 := by
  rw [aV, ai, ax (eU.mpr fp), bV fp.ne']
 have hR : inner ℝ ae d1 = 0 := by simp [d1, inner_smul_right, ja f g2]
 obtain ⟨Q, md, mn⟩ := gc (aS 0) (aS 1) (by simp) g2 hm hR; let B : Set (aa (m + 1)) := mB 0 1
 let H : aa (m + 1) → aa (m + 2) := fun u => Q (bg 1 u); obtain ⟨ho, mc, gs, l7, kv, ha⟩ := kw Q
 have mg : H 0 = ae := mc.trans md; let F : aa (m + 1) → aa (m + 1) := fun u => ac (f (H u)) (as u)
 have he : ContDiffOn ℝ 1 F B := dI (hf.comp_contDiffOn ho)
   ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => (dT i.succ).contDiffOn))
 have hZ : F 0 = 0 := by
  ext i; refine cases (by simp [F, mg, hx]) (fun j => by simp [F, as]) i
 let cd : aa (m + 1) →L[ℝ] aa (m + 1) := ((fderiv ℝ f ae).comp
   (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ j : Fin (m + 1), (proj j).smulRight (ab j.succ)))).smulRight (ab 0) +
   ∑ i : Fin m, (proj i.succ).smulRight (ab i.succ)
 have eu : HasStrictFDerivAt F cd 0 := by
  have h1 := (show Hf f (fderiv ℝ f ae) (H 0) from mg.symm ▸ (l9 ae).hasFDerivAt).comp 0 ha
  have h2 : Hf (as (m := m))
    (∑ i : Fin m, (proj i.succ : aa (m + 1) →L[ℝ] ℝ).smulRight (ab i)) 0 := by
   rw [ku]; intro i
   exact ((proj i.succ : aa (m + 1) →L[ℝ] ℝ).hasFDerivAt (x := (0 : aa (m + 1)))).congr_fderiv
    (ew fun v => by simp [aD])
  have mx : Hf F cd 0 := (hI h1 h2).congr_fderiv
   (ew fun v => by
    ext i; refine cases (by simp [cd, aD])
     (fun j => by simp [cd, aD, Fin.succ_ne_zero, Fin.succ_inj]) i)
  exact (he.contDiffAt (bo.mem_nhds (hG one_pos))).hasStrictFDerivAt' mx a1
 have hr : cd (ab 0) = c0 • ab 0 := by
  have me : (∑ j : Fin (m + 1), (ab (k := m + 1) 0 j) •
    ab (k := m + 2) j.succ) = (ab 1 : aa (m + 2)) := by
   ext r; simp [aD]
  have mh : fderiv ℝ f ae d1 = c0 := by
   rw [← gW f hR, show d1 = c0⁻¹ • aL f ae from rfl, ar, am]
   change c0⁻¹ * c0 ^ 2 = c0; field_simp [fp.ne']
  ext i; refine cases ?_ (fun j => by simp [cd, aD]) i
  have mt : (∑ j : Fin m, ((ab (k := m + 1) 0) j.succ) • ab (k := m + 1) j.succ) = 0 :=
   kD fun j _ => by simp [aD]
  have hA : cd (ab 0) = ((fderiv ℝ f ae) (Q (∑ j : Fin (m + 1),
    ((ab (k := m + 1) 0) j) • ab j.succ))) •
    ab (k := m + 1) 0 +
    (∑ j : Fin m, ((ab (k := m + 1) 0) j.succ) • ab j.succ) := by
   simp only [cd, _root_.add_apply, k6, iN, jk]; rfl
  rw [hA, mt, di, me, mn, mh]
 have eE : Injective cd := by
  change Injective cd.toLinearMap; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  have j0 : ∀ i : Fin m, v i.succ = 0 := fun i => by
   simpa [cd, aD, Fin.succ_inj] using a4 (fun w : aa (m + 1) => w i.succ) hv
  have hv0 : v = (v 0) • ab 0 := by
   ext i; refine cases (by simp) (fun j => by simp [j0 j, aD]) i
  rw [hv0] at hv; have h0 : v 0 * c0 = 0 := by
   simpa [map_smul, hr] using a4 (fun w : aa (m + 1) => w 0) hv
  rw [hv0, (eR.mp h0).resolve_right fp.ne', d3]
 let g0 : aa (m + 1) ≃L[ℝ] aa (m + 1) := (LinearEquiv.ofBijective cd.toLinearMap
   ⟨eE, iL.mp eE⟩).toContinuousLinearEquiv
 have dl : HasStrictFDerivAt F (g0 : aa (m + 1) →L[ℝ] aa (m + 1)) 0 := eu
 let eF := dl.toOpenPartialHomeomorph F
 have fc : (0 : aa (m + 1)) ∈ eF.source := dl.mem_toOpenPartialHomeomorph_source
 have gn : (0 : aa (m + 1)) ∈ eF.target := hZ ▸ eF.map_source fc
 have f3 : cN (fun u => (fderiv ℝ F u).toLinearMap.det) B := by
  have mv := he.continuousOn_fderiv_of_isOpen bo le_rfl
  let b0 := (basisFun (Fin (m + 1)) ℝ).toBasis
  rw [show (fun u => (fderiv ℝ F u).toLinearMap.det) =
   fun u => (toMatrix b0 b0 (fderiv ℝ F u).toLinearMap).det by
    ext u; rw [gf]]
  simp only [eH]
  refine ex _ fun σ _ => eD.mul (fo _ fun i _ => ?_)
  exact ((cA) (σ i)).comp_continuousOn
   ((ContinuousLinearMap.apply ℝ _ (ab i)).continuous.comp_continuousOn mv)
 have h8 : (fderiv ℝ F 0).toLinearMap.det ≠ 0 := by
  rw [eu.hasFDerivAt.fderiv]; exact g0.toLinearEquiv.isUnit_det'.ne_zero
 obtain ⟨ρ, c3, bd⟩ := ky.mp
  (show eF.target ∩ eF.symm ⁻¹' {u ∈ eF.source | u ∈ mB (0 : aa (m + 1)) (1 / 2) ∧
    (fderiv ℝ F u).toLinearMap.det ≠ 0} ∈ 𝓝 (0 : aa (m + 1)) from
   gy (eF.open_target.mem_nhds gn) (by
    have hy : eF.symm 0 = 0 := by conv_lhs => rw [← hZ]; exact eF.left_inv fc
    refine (eF.continuousOn_invFun.continuousAt (eF.open_target.mem_nhds gn)).preimage_mem_nhds ?_
    change _ ∈ 𝓝 (eF.symm 0); rw [hy]
    exact gy (eF.open_source.mem_nhds fc)
     (gy (bo.mem_nhds (by simp)) ((f3.continuousAt (bo.mem_nhds (by simp))).eventually_ne h8))))
 let η : ℝ := ρ / 2; have e2 : 0 < η := cQ c3
 let Rbox : Set (aa (m + 1)) := {w | |w 0| < η ∧ ‖as w‖ < η}
 let Rcl : Set (aa (m + 1)) := {w | |w 0| ≤ η ∧ ‖as w‖ ≤ η}
 have bt : Rcl ⊆ mB (0 : aa (m + 1)) ρ := fun w ⟨h1, h2⟩ => by
  simp only [Metric.mem_ball, ju]
  have hsq := co (w 0) (as w); rw [b8] at hsq
  have h1' : (w 0) ^ 2 ≤ η ^ 2 := by rw [← aT]; nlinarith [ay (w 0)]
  have h2' : ‖as w‖ ^ 2 ≤ η ^ 2 := by nlinarith [aH (as w)]
  have h3 : 2 * η ^ 2 < ρ ^ 2 := by
   change 2 * (ρ / 2) ^ 2 < ρ ^ 2; nlinarith [sq_pos_of_pos c3]
  exact g3 2 c3.le (by linarith)
 have hE : IsOpen Rbox := (ca (bl.comp ((cA) 0)) al).inter
   (ca (bf.comp (by
    exact dH.mpr fun i => (cA) i.succ))
    al)
 have mo : (0 : aa (m + 1)) ∈ Rbox := ⟨by simpa using e2,
  by rw [show as (0 : aa (m + 1)) = 0 by ext i; rfl, dA]; exact e2⟩
 let V : Set (aa (m + 1)) := eF.symm '' (eF.target ∩ Rbox)
 have mw : IsOpen V := eF.isOpen_image_symm_of_subset_target
  (eF.open_target.inter hE) Set.inter_subset_left
 let U : Set (aa (m + 2)) := {x | 0 < (Q.symm x) 0 ∧ as (Q.symm x) ∈ V}
 have mz : IsOpen U := (ca al (((cA) 0).comp Q.symm.continuous)).inter
   (mw.preimage ((show Ct (as (m := m + 1)) by
    exact dH.mpr fun i => (cA) i.succ).comp
    Q.symm.continuous))
 have hK : ae ∈ U := by
  have mi : Q.symm ae = ab 0 := by rw [← md, Q.symm_apply_apply]
  refine ⟨by simp [mi], ?_⟩
  rw [mi, show as (ab (0 : Fin (m + 2))) = 0 by ext i; simp [as, aD]]
  exact ⟨0, ⟨gn, mo⟩, by have h : eF.symm (F 0) = 0 := eF.left_inv fc; rwa [hZ] at h⟩
 let cR : Set (aa (m + 1)) := mB 0 ρ; have bv : cR ⊆ eF.target := fun w hw => (bd hw).1
 obtain ⟨e0, f2⟩ := lE he eF (fun _ => eF.left_inv) (fun _ => eF.right_inv) bd
 let Φ : aa (m + 1) → aa (m + 2) := H ∘ eF.symm
 have fk : ContDiffOn ℝ 1 Φ cR := ho.comp e0 fun w hw => ed (by norm_num) (bd hw).2.2.1
 have gp : InjOn Φ cR := fun mG hk mF hi h => eF.symm.injOn (bv hk) (bv hi)
   (l7 (ed (by norm_num) (bd hk).2.2.1) (ed (by norm_num) (bd hi).2.2.1) h)
 have g1 : ∀ w ∈ cR, f (Φ w) = w 0 := fun w hw =>
  a4 (fun z : aa (m + 1) => z 0) (eF.right_inv (bv hw))
 have hb : ∀ w ∈ cR, ‖Φ w‖ = 1 := fun w hw => gs _ (ed (by norm_num) (bd hw).2.2.1)
 have e1 : ∀ w ∈ cR, Injective (fderiv ℝ Φ w) := fun w hw => by
  have mq := (e0.differentiableOn a1).differentiableAt (bo.mem_nhds hw)
  have mb : eF.symm w ∈ B := ed (by norm_num) (bd hw).2.2.1
  have hd2 := (ho.differentiableOn a1).differentiableAt (bo.mem_nhds mb)
  rw [(hd2.hasFDerivAt.comp w mq.hasFDerivAt).fderiv]; exact (kv _ mb).comp (f2 w hw)
 exact (by
  have mj : sD (m + 1) ∩ U = Φ '' Rbox := by
   ext x; simp only [sD, sphere, U, jh, Metric.mem_sphere, ju, kO, fM, Φ, eB]
   constructor
   · rintro ⟨ms, mr, w, ⟨_, c2⟩, htw⟩
     refine ⟨w, c2, ?_⟩
     have hsq := co ((Q.symm x) 0) (as (Q.symm x)); rw [b8, Q.symm.norm_map, ms, bM] at hsq
     have mm : sqrt (1 - ‖as (Q.symm x)‖ ^ 2) = (Q.symm x) 0 := by
      rw [show 1 - ‖as (Q.symm x)‖ ^ 2 = ((Q.symm x) 0) ^ 2 by linarith, cF mr.le]
     simp [H, show bg 1 (eF.symm w) = Q.symm x by
      rw [htw, bg, mm, one_mul, b8]]
   · rintro ⟨w, c2, rfl⟩
     have ma : w ∈ cR := bt ⟨c2.1.le, c2.2.le⟩
     have hu : eF.symm w ∈ B := ed (by norm_num) (bd ma).2.2.1
     have l8 : ‖eF.symm w‖ < 1 := by simpa [B] using hu
     refine ⟨gs _ hu, ?_, w, ⟨bv ma, c2⟩, by ext i; simp [H, bg, as]⟩
     simp only [H, Q.symm_apply_apply, bg, ch, b4]
     exact bO.mpr (by nlinarith [aH (eF.symm w)])
  let Z : Set (aa (m + 2)) := {x ∈ sD (m + 1) | f x = 0}; let fn : Set (aa m) := mB 0 η
  let Ψ : aa m → aa (m + 2) := fun s => Φ (ac 0 s)
  have o : ∀ s ∈ fn, ac 0 s ∈ Rbox := fun s hs => by
   have l8 : ‖s‖ < η := by simpa [fn] using hs
   exact ⟨by simp [e2], by simpa [show as (ac 0 s) = s from by ext; rfl] using l8⟩
  have ih : ContDiffOn ℝ 1 Ψ fn := fk.comp (dI cC eN)
    (fun s hs => bt ⟨(o s hs).1.le, (o s hs).2.le⟩)
  have hC : InjOn Ψ fn := fun hP hg hN hj h => by
   have hS := gp (bt ⟨(o hP hg).1.le, (o hP hg).2.le⟩) (bt ⟨(o hN hj).1.le, (o hN hj).2.le⟩) h
   ext i; exact a4 (fun w : aa (m + 1) => w i.succ) hS
  have d2 : ∀ s ∈ fn, ∀ i : Fin m, fderiv ℝ Ψ s (ab i) = fderiv ℝ Φ (ac 0 s) (ab i.succ) := by
   intro s hs i; have hw : ac 0 s ∈ cR := bt ⟨(o s hs).1.le, (o s hs).2.le⟩
   have mf := ((fk.differentiableOn a1).differentiableAt (bo.mem_nhds hw)).hasFDerivAt
   have mA := hI (ie (0 : ℝ) s) (gD s); change (fderiv ℝ (Φ ∘ ac 0) s) (ab i) = _
   rw [(mf.comp s mA).fderiv, iN]; congr 1; ext r
   refine cases (by simp [aD, (Fin.succ_ne_zero _).symm])
    (fun j => by simp [aD, Fin.succ_inj]) r
  have hz : ∀ s ∈ fn, Injective (fderiv ℝ Ψ s) := fun s hs hh hl hv => by
   have hw : ac 0 s ∈ cR := bt ⟨(o s hs).1.le, (o s hs).2.le⟩
   have hQ : ∀ v : aa m, fderiv ℝ Ψ s v = fderiv ℝ Φ (ac 0 s) (ac 0 v) := fun v => by
    have h6 : (∑ i : Fin m, v i • ab i) = v := by ext i; simp [aD]
    have mu : (∑ i : Fin m, v i • (ab i.succ : aa (m + 1))) = ac 0 v := by
     ext r; refine cases (by simp [aD, (Fin.succ_ne_zero _).symm])
      (fun j => by simp [aD, Fin.succ_inj]) r
    conv_lhs => rw [← h6, cD]
    simp_rw [bh, d2 s hs, ← bh, ← cD, mu]
   have h6 : fderiv ℝ Φ (ac 0 s) (ac 0 hh) = fderiv ℝ Φ (ac 0 s) (ac 0 hl) := by
    rw [← hQ hh, ← hQ hl, hv]
   have hS : ac 0 hh = ac 0 hl := e1 _ hw h6; ext i; exact a4 (fun z : aa (m + 1) => z i.succ) hS
  have hq : ∀ s ∈ fn, aA (fderiv ℝ Φ (ac 0 s)).toLinearMap * ‖aL f (Ψ s)‖ =
     aA (fderiv ℝ Ψ s).toLinearMap := fun s hs =>
   lJ l9 fk hb e1 g1 (bt ⟨(o s hs).1.le, (o s hs).2.le⟩) (d2 s hs)
  have my : Z ∩ U = Ψ '' fn := by
   ext x
   have : x ∈ Z ∩ U ↔ x ∈ sD (m + 1) ∩ U ∧ f x = 0 :=
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
   rw [this, mj]; simp only [fM, Ψ]
   constructor
   · rintro ⟨⟨w, c2, rfl⟩, hfw⟩
     rw [g1 w (bt ⟨c2.1.le, c2.2.le⟩)] at hfw
     refine ⟨as w, by simpa [fn] using c2.2, ?_⟩
     rw [← hfw, b8]
   · rintro ⟨s, hs, rfl⟩
     have c2 := o s hs; exact ⟨⟨ac 0 s, c2, rfl⟩, g1 _ (bt ⟨c2.1.le, c2.2.le⟩)⟩
  exact ⟨U, ρ, Φ, mz, hK, c3, fk, gp, e1, g1, bt, mj, my, ih, hC, hz, hq⟩)
private lemma lk {m : ℕ} {f : aa (m + 2) → ℝ}
  (hf : ContDiff ℝ 1 f) (gs : aa (m + 2))
  (h8 : gs ∈ {x ∈ sD (m + 1) | f x = 0}) (j0 : aL f gs ≠ 0) :
  ∃ U : Set (aa (m + 2)), IsOpen U ∧ gs ∈ U ∧ rH m ({x ∈ sD (m + 1) | f x = 0} ∩ U) < ⊤ ∧
   ∀ χ : aa (m + 2) → ℝ, Ct χ → (∀ x, 0 ≤ χ x) → (∀ x ∉ U, χ x = 0) →
    Tendsto (fun ε : ℝ => (1 / (2 * ε)) *
     ∫ x in sD (m + 1) ∩ U, (if |f x| < ε then χ x * ‖aL f x‖ else 0) ∂rH (m + 1))
     (𝓝[>] 0)
     (𝓝 (∫ x in {x ∈ sD (m + 1) | f x = 0} ∩ U, χ x ∂rH m)) := by
 let S : Set (aa (m + 2)) := sD (m + 1); let Z : Set (aa (m + 2)) := {x ∈ S | f x = 0}
 obtain ⟨U, ρ, Φ, mz, hF, hq, z, ht, hp, mh, o, my, mj, fp, g1, g0, f4⟩ := lu hf gs h8 j0
 let e0 : Set (aa (m + 1)) := mB 0 ρ; let η : ℝ := ρ / 2; have eF : 0 < η := cQ hq
 let ae : Set (aa m) := mB 0 η; let Rbox : Set (aa (m + 1)) := {w | |w 0| < η ∧ ‖as w‖ < η}
 let Rcl : Set (aa (m + 1)) := {w | |w 0| ≤ η ∧ ‖as w‖ ≤ η}
 let Ψ : aa m → aa (m + 2) := fun s => Φ (ac 0 s); have d2 : Ct (as : aa (m + 1) → aa m) := by
  exact dH.mpr fun i => (cA) i.succ
 have cd : IsOpen Rbox := (ca (bl.comp ((cA) 0)) al).inter (ca (bf.comp d2) al)
 have c1 : IsCompact Rcl := (i6 (0 : aa (m + 1)) ρ).of_isClosed_subset
   ((isClosed_le (bl.comp ((cA) 0)) al).inter (isClosed_le (bf.comp d2) al))
   (fun w hw => f9 (o hw))
 have c2 : ∀ s ∈ ae, ac 0 s ∈ Rbox := fun s hs => ⟨by simpa using eF,
   by simpa [ae, show as (ac 0 s) = s by ext; rfl] using hs⟩
 let J : aa (m + 1) → ℝ := fun w => aA (fderiv ℝ Φ w).toLinearMap * ‖aL f (Φ w)‖
 have bt : cN J e0 := by
  have fc := z.continuousOn_fderiv_of_isOpen bo le_rfl
  refine (jr.comp_continuousOn ?_).mul
   ((bf.comp (gl hf)).comp_continuousOn z.continuousOn)
  simp only [eH]
  refine ex _ fun σ _ => eD.mul
   (fo _ fun i _ => jc ((ContinuousLinearMap.apply ℝ _ (ab (σ i))).continuous.comp_continuousOn fc)
    ((ContinuousLinearMap.apply ℝ _ (ab i)).continuous.comp_continuousOn fc))
 obtain ⟨MJ, ms⟩ := c1.exists_bound_of_continuousOn (bt.mono o)
 have hi : ∀ w, 0 ≤ J w := fun w => aW (fX _) (aH _); have ho : rH m (Z ∩ U) < ⊤ := by
  rw [mj, area_c1_emb bo fp g1 g0 cl Subset.rfl]
  refine b2 (fw cl fun s hs => dk (show aA (fderiv ℝ Ψ s).toLinearMap ≤ max MJ 0 by
    rw [← f4 s hs]
    exact ((le_abs_self _).trans (ms _ ⟨(c2 s hs).1.le, (c2 s hs).2.le⟩)).trans (bB _ _))) ?_
  rw [gq]; exact eh b7 fu
 refine ⟨U, mz, hF, ho, fun χ c0 eE _ => ?_⟩
 classical
 let bd : aa (m + 1) → aa (m + 2) := fun w => if w ∈ Rbox then Φ w else 0; have b0 : Ms bd := by
  refine measurable_of_isOpen fun A ma => ?_
  have hb : bd ⁻¹' A = (Rbox ∩ Φ ⁻¹' A) ∪ (Rboxᶜ ∩ if (0 : aa (m + 2)) ∈ A then univ else ∅) := by
   ext w; by_cases hw : w ∈ Rbox <;> by_cases hC : (0 : aa (m + 2)) ∈ A <;>
    simp [bd, hw, hC]
  rw [hb]
  obtain ⟨O, h3, hm⟩ := continuousOn_iff'.mp
   (z.continuousOn.mono fun w (hw : w ∈ Rbox) => o ⟨hw.1.le, hw.2.le⟩) A ma
  have h1 : Rbox ∩ Φ ⁻¹' A = O ∩ Rbox := by rw [Set.inter_comm, hm]
  rw [h1]
  refine (h3.inter cd).measurableSet.union (cd.isClosed_compl.measurableSet.inter ?_)
  by_cases hC : (0 : aa (m + 2)) ∈ A
  · rw [if_pos hC]; exact jd
  · rw [if_neg hC]; exact MeasurableSet.empty
 have hK : Measure.map bd ((volume.restrict Rbox).withDensity
   fun w => ofReal (aA (fderiv ℝ Φ w).toLinearMap)) =
   (rH (m + 1)).restrict (S ∩ U) := by
  ext A hAm; rw [cW b0 hAm, gX hAm, ds _ (b0 hAm), Measure.restrict_restrict (b0 hAm)]
  have e2 : bd ⁻¹' A ∩ Rbox = Φ ⁻¹' A ∩ Rbox := by
   ext w; by_cases hw : w ∈ Rbox <;> simp [bd, hw]
  have hk : Φ '' (Φ ⁻¹' A ∩ Rbox) = A ∩ (S ∩ U) := by
   rw [my]; ext x; simp only [fM, jh, il]
   constructor
   · rintro ⟨w, ⟨mu, hS⟩, rfl⟩; exact ⟨mu, w, hS, rfl⟩
   · rintro ⟨h4, w, hS, rfl⟩; exact ⟨w, ⟨h4, hS⟩, rfl⟩
  rw [e2, ← hk, area_c1_emb cd (z.mono fun w hw => o ⟨hw.1.le, hw.2.le⟩)
   (ht.mono fun w hw => o ⟨hw.1.le, hw.2.le⟩)
   (fun w hw => hp w (o ⟨hw.1.le, hw.2.le⟩))
   (e2 ▸ (b0 hAm).inter cd.measurableSet) Set.inter_subset_right]
 let cs : aa m → aa (m + 2) := fun s => if s ∈ ae then Ψ s else 0; have cR : Ms cs := by
  have hb : cs = bd ∘ fun s => ac 0 s := by
   funext s
   by_cases hs : s ∈ ae
   · dsimp only [cs, bd, Function.comp_apply]; rw [if_pos hs, if_pos (c2 s hs)]
   · have hn : ac 0 s ∉ Rbox := fun h =>
      hs (by simpa [ae, show as (ac 0 s) = s from by ext; rfl] using h.2)
     simp [cs, bd, hs, hn]
  rw [hb]; exact b0.comp ((eb m).measurable.comp (aK.prodMk b3))
 have hu : Measure.map cs ((volume.restrict ae).withDensity
   fun s => ofReal (aA (fderiv ℝ Ψ s).toLinearMap)) =
   (rH m).restrict (Z ∩ U) := by
  ext A hAm; rw [cW cR hAm, gX hAm, ds _ (cR hAm), Measure.restrict_restrict (cR hAm)]
  have e2 : cs ⁻¹' A ∩ ae = Ψ ⁻¹' A ∩ ae := by
   ext s; by_cases hs : s ∈ ae <;> simp [cs, hs]
  have hk : Ψ '' (Ψ ⁻¹' A ∩ ae) = A ∩ (Z ∩ U) := by
   rw [mj]; ext x; simp only [fM, jh, il]
   constructor
   · rintro ⟨s, ⟨mx, hQ⟩, rfl⟩; exact ⟨mx, s, hQ, rfl⟩
   · rintro ⟨h4, s, hQ, rfl⟩; exact ⟨s, ⟨h4, hQ⟩, rfl⟩
  rw [e2, ← hk, area_c1_emb bo fp g1 g0 (e2 ▸ (cR hAm).inter cl) Set.inter_subset_right]
 have ih : cN (fun w => aA (fderiv ℝ Φ w).toLinearMap) e0 := by
  have fc := z.continuousOn_fderiv_of_isOpen bo le_rfl
  refine jr.comp_continuousOn ?_
  simp only [eH]
  refine ex _ fun σ _ => eD.mul
   (fo _ fun i _ => jc ((ContinuousLinearMap.apply ℝ _ (ab (σ i))).continuous.comp_continuousOn fc)
    ((ContinuousLinearMap.apply ℝ _ (ab i)).continuous.comp_continuousOn fc))
 have hR : cN (fun s => aA (fderiv ℝ Ψ s).toLinearMap) ae := by
  have fc := fp.continuousOn_fderiv_of_isOpen bo le_rfl
  refine jr.comp_continuousOn ?_
  simp only [eH]
  refine ex _ fun σ _ => eD.mul
   (fo _ fun i _ => jc ((ContinuousLinearMap.apply ℝ _ (ab (σ i))).continuous.comp_continuousOn fc)
    ((ContinuousLinearMap.apply ℝ _ (ab i)).continuous.comp_continuousOn fc))
 let G : ℝ → ℝ := fun y => ∫ s in ae, χ (Φ (ac y s)) * J (ac y s)
 have hj : (∫ x in Z ∩ U, χ x ∂rH m) = G 0 := by
  rw [cH (au eE) c0.aestronglyMeasurable, ← hu, dy (f := fun x => ofReal (χ x))
    (bb.comp c0.measurable) cR]
  have mb := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict ae)
   (f := fun s => ofReal (aA (fderiv ℝ Ψ s).toLinearMap))
   (g := fun s => ofReal (χ (cs s)))
   ((j9.comp_continuousOn hR).aemeasurable cl)
   (bb.comp (c0.measurable.comp cR)).aemeasurable
  rw [mb]
  have hnn : ∀ᵐ s ∂(volume.restrict ae), 0 ≤ χ (Φ (ac 0 s)) * J (ac 0 s) :=
   au fun s => aW (eE _) (hi _)
  have hZ : cN (fun s => χ (Φ (ac 0 s)) * J (ac 0 s)) ae :=
   ((c0.comp_continuousOn z.continuousOn).mul bt).comp
    (dI (n := 1) cC eN).continuousOn
    (fun s hs => o ⟨(c2 s hs).1.le, (c2 s hs).2.le⟩)
  simp only [G]
  rw [cH hnn (hZ.aestronglyMeasurable cl)]; congr 1
  refine bn cl fun s hs => ?_
  change ofReal (aA (fderiv ℝ Ψ s).toLinearMap) * ofReal (χ (cs s)) = _
  rw [show cs s = Ψ s from if_pos hs, ← f4 s hs,
   ← a8 (show 0 ≤ aA (fderiv ℝ Φ (ac 0 s)).toLinearMap * ‖aL f (Ψ s)‖ from aW (fX _) (aH _))]
  congr 1; dsimp only [J, Ψ]; ring
 have c3 : cN (fun w => χ (Φ w) * J w) Rbox := ((c0.comp_continuousOn z.continuousOn).mul bt).mono
   (fun _ hw => o ⟨hw.1.le, hw.2.le⟩)
 have gn : cN G (Ioo (-η) η) := by
  obtain ⟨h6, hg⟩ := c1.exists_bound_of_continuousOn
   (((c0.comp_continuousOn z.continuousOn).mul bt).mono o)
  intro hN f2
  refine ContinuousAt.continuousWithinAt ?_
  refine k2 (bound := fun _ => max h6 0) ?_ ?_
   (dS fu.ne) ?_
  · filter_upwards [iC.mem_nhds f2] with y hy
    refine ContinuousOn.aestronglyMeasurable ?_ cl
    exact c3.comp
     (dI (n := 1) cC eN).continuousOn
     fun s hs => ⟨b5.mpr hy, by simpa [ae, show as (ac y s) = s from by ext; rfl] using hs⟩
  · filter_upwards [iC.mem_nhds f2] with y hy
    filter_upwards [aE cl] with s hs
    have he : ‖s‖ < η := by simpa [ae] using hs
    exact (hg (ac y s) ⟨(b5.mpr hy).le,
     by simpa [show as (ac y s) = s from by ext; rfl] using he.le⟩).trans
     (bB _ _)
  · filter_upwards [aE cl] with s hs
    have he : ‖s‖ < η := by simpa [ae] using hs
    have hw : ac hN s ∈ e0 := o ⟨(b5.mpr f2).le,
     by simpa [show as (ac hN s) = s from by ext; rfl] using he.le⟩
    have mn : Ct (fun y : ℝ => (ac y s : aa (m + 1))) :=
     (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp
      (continuous_pi fun i : Fin (m + 1) =>
       cases bm (fun _ => al) i)
    exact ContinuousAt.comp (f := fun y : ℝ => ac y s)
     (((c0.comp_continuousOn z.continuousOn).mul bt).continuousAt (bo.mem_nhds hw)) mn.continuousAt
 have hh : ∀ ε : ℝ, 0 < ε → ε < η → (∫ x in S ∩ U, (if |f x| < ε then χ x * ‖aL f x‖ else 0)
    ∂rH (m + 1)) = ∫ y in (-ε)..ε, G y := by
  intro ε hε d1; let e1 : aa (m + 2) → ℝ := fun x => if |f x| < ε then χ x * ‖aL f x‖ else 0
  have fk : Ms e1 := cZ
    (ca (bl.comp hf.continuous) al).measurableSet
    (c0.measurable.mul (bf.comp (gl hf)).measurable)
    aK
  have hv : ∀ x, 0 ≤ e1 x := fun x => by
   simp only [e1]; split_ifs
   · exact aW (eE x) (aH _)
   · exact le_rfl
  rw [cH (au hv) fk.aestronglyMeasurable, ← hK, dy (f := fun x => ofReal (e1 x)) (bb.comp fk) b0]
  have mi := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict Rbox)
   (f := fun w => ofReal (aA (fderiv ℝ Φ w).toLinearMap))
   (g := fun w => ofReal (e1 (bd w)))
   ((j9.comp_continuousOn (ih.mono fun w hw => o ⟨hw.1.le, hw.2.le⟩)).aemeasurable cd.measurableSet)
   (bb.comp (fk.comp b0)).aemeasurable
  rw [mi]
  have hE : ∀ w ∈ Rbox, ofReal (aA (fderiv ℝ Φ w).toLinearMap) * ofReal (e1 (bd w)) =
     ofReal (if |w 0| < ε then χ (Φ w) * J w else 0) := fun w hw => by
   have mq : w ∈ e0 := o ⟨hw.1.le, hw.2.le⟩
   dsimp only [bd]; rw [if_pos hw]; dsimp only [e1]; rw [mh w mq]; split_ifs
   · rw [← a8 (show 0 ≤ aA (fderiv ℝ Φ w).toLinearMap from fX _)]; congr 1; dsimp only [J]; ring
   · simp
  rw [bn cd.measurableSet (fun w hw => show
    ((fun w => ofReal (aA (fderiv ℝ Φ w).toLinearMap)) *
     fun w => ofReal (e1 (bd w))) w = _ from hE w hw),
   ← bZ cd.measurableSet]
  have mg : MeasurableEmbedding (fun p : ℝ × aa m => ac p.1 p.2) := gQ m
  have c3 : cN (fun w => χ (Φ w) * J w) Rbox := ((c0.comp_continuousOn z.continuousOn).mul bt).mono
    fun w hw => o ⟨hw.1.le, hw.2.le⟩
  have mA : Ms (Rbox.indicator fun w => ofReal (if |w 0| < ε then χ (Φ w) * J w else 0)) := by
   have hb : (Rbox.indicator fun w => ofReal (if |w 0| < ε then χ (Φ w) * J w else 0)) =
     ({w ∈ Rbox | |w 0| < ε}).indicator (fun w => ofReal (χ (Φ w) * J w)) := by
    ext w; by_cases hw : w ∈ Rbox <;> by_cases h0 : |w 0| < ε <;> simp [hw, h0]
   rw [hb]; have f3 : IsOpen {w ∈ Rbox | |w 0| < ε} := cd.inter (ca (bl.comp ((cA) 0)) al)
   exact measurable_of_isOpen fun A ma => by
    obtain ⟨O, h3, hm⟩ := continuousOn_iff'.mp
     (show cN (fun w => ofReal (χ (Φ w) * J w)) {w ∈ Rbox | |w 0| < ε} from
      (j9.comp_continuousOn c3).mono fun _ h => h.1) A ma
    have h1 : {w ∈ Rbox | |w 0| < ε}.indicator
      (fun w => ofReal (χ (Φ w) * J w)) ⁻¹' A =
      (O ∩ {w ∈ Rbox | |w 0| < ε}) ∪ if (0 : En) ∈ A then {w ∈ Rbox | |w 0| < ε}ᶜ else ∅ := by
     ext w; have := Set.ext_iff.mp hm w; by_cases hw : w ∈ {w ∈ Rbox | |w 0| < ε}
     · simp only [il, bQ hw, Set.mem_union, jh]
       exact ⟨fun hA => inl ⟨(this.mp ⟨hA, hw⟩).1, hw⟩, fun h => h.elim (fun h1 => (this.mpr h1).1)
         (fun h2 => by split_ifs at h2 <;> simp_all)⟩
     · by_cases h0 : (0 : En) ∈ A <;>
        simp [hw, h0]
    rw [h1]; refine (h3.inter f3).measurableSet.union ?_
    split_ifs <;> simp [f3.isClosed_compl.measurableSet]
  have mc : Ms (fun p : ℝ × aa m =>
   (Rbox.indicator fun w => ofReal (if |w 0| < ε then χ (Φ w) * J w else 0))
    (ac p.1 p.2)) := mA.comp mg.measurable
  rw [← (eb m).lintegral_comp_emb mg, fG _ mc.aemeasurable]
  have mf : ∀ y ∈ Ioo (-ε) ε, 0 ≤ G y := fun y _ => dx fun s => aW (eE _) (hi _)
  have hx : ∀ y : ℝ, (∫⁻ s : aa m, (Rbox.indicator fun w =>
     ofReal (if |w 0| < ε then χ (Φ w) * J w else 0)) (ac y s)) =
    (Ioo (-ε) ε).indicator (fun y' => ofReal (G y')) y := fun y => by
   by_cases hy : |y| < ε
   · have l8 : y ∈ Ioo (-ε) ε := b5.mp hy; have hl : |y| < η := hy.trans d1; rw [bQ l8]
     have hZ : cN (fun s => χ (Φ (ac y s)) * J (ac y s)) ae :=
      c3.comp (dI (n := 1) cC eN).continuousOn
       fun s hs => ⟨hl, by simpa [ae, show as (ac y s) = s from by ext; rfl]
        using hs⟩
     simp only [G]
     have l7 : (∫⁻ s, ae.indicator (fun a => ofReal (χ (Φ (ac y a)) * J (ac y a))) s) ≠ ⊤ := by
      obtain ⟨M0, mv⟩ := c1.exists_bound_of_continuousOn
       (((c0.comp_continuousOn z.continuousOn).mul bt).mono o)
      rw [bZ cl]
      refine ne_of_lt (b2 (fw cl fun s hs => dk (le_trans (le_abs_self _) (by
        exact mv (ac y s) ⟨hl.le, by simpa [ae, show as (ac y s) = s from by ext; rfl]
             using (Metric.mem_ball.mp hs).le⟩))) ?_)
      rw [dV, et]; exact eh b7 fu
     rw [cH (au fun s => aW (eE _) (hi _)) (hZ.aestronglyMeasurable cl),
      ← bZ cl, ENNReal.ofReal_toReal l7]
     refine df fun s => ?_
     have md : as (ac y s) = s := by ext; rfl
     by_cases hs : s ∈ ae
     · have hw : ac y s ∈ Rbox := ⟨hl, by simpa [ae, md] using hs⟩
       simp [hs, hw, hy]
     · have hw : ac y s ∉ Rbox := fun h => hs (by simpa [ae, md] using h.2); simp [hs, hw]
   · have l8 : y ∉ Ioo (-ε) ε := fun h => hy (b5.mpr h); rw [b6 l8]
     have hz : ∀ s : aa m, (Rbox.indicator fun w =>
       ofReal (if |w 0| < ε then χ (Φ w) * J w else 0)) (ac y s) = 0 :=
      fun s => by by_cases hw : ac y s ∈ Rbox <;> simp [hw, hy]
     simp [hz]
  simp_rw [hx]
  rw [bZ bi, cU (by linarith), j4, cH (by filter_upwards [aE bi] with y hy using mf y hy)]
  · -- Continuity of `G` on `Ioo (-η) η` gives `AEStronglyMeasurable`:
    exact (gn.mono (Ioo_subset_Ioo (by linarith) d1.le)).aestronglyMeasurable bi
 have mo : ContinuousAt G 0 := gn.continuousAt (iC.mem_nhds ⟨by linarith, eF⟩)
 rw [hj, Metric.tendsto_nhds]; intro δ mm; obtain ⟨r, mw, hr⟩ := kf.mp mo (δ / 2) (cQ mm)
 have fn : Ioo (0 : ℝ) (min η r) ∈ 𝓝[>] (0 : ℝ) :=
  mem_nhdsWithin.mpr ⟨Iio (min η r), isOpen_Iio, lt_min eF mw, fun ε ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
 filter_upwards [fn] with ε ⟨gp, hP⟩
 have d1 : ε < η := hP.trans_le (min_le_left _ _); have mD : ε < r := hP.trans_le (iw _ _)
 rw [hh ε gp d1, c4]; have l9 : IntervalIntegrable G volume (-ε) ε := by
  refine ContinuousOn.intervalIntegrable fun y hy => ?_
  rw [dW (by linarith)] at hy
  obtain ⟨h6, hg⟩ := c1.exists_bound_of_continuousOn
   (((c0.comp_continuousOn z.continuousOn).mul bt).mono o)
  refine ContinuousAt.continuousWithinAt (k2 (bound := fun _ => max h6 0) ?_ ?_ (dS fu.ne) ?_)
  · filter_upwards [iC.mem_nhds (show y ∈ Ioo (-η) η from
     ⟨by linarith [hy.1], by linarith [hy.2]⟩)] with y' g2
    exact (((c0.comp_continuousOn z.continuousOn).mul bt).comp (dI (n := 1) cC eN).continuousOn
     fun s hs => o ⟨(b5.mpr g2).le, by simpa [show as (ac y' s) = s from by ext; rfl] using
          (show ‖s‖ < η by simpa [ae] using hs).le⟩).aestronglyMeasurable cl
  · filter_upwards [iC.mem_nhds (show y ∈ Ioo (-η) η from
     ⟨by linarith [hy.1], by linarith [hy.2]⟩)] with y' g2
    filter_upwards [aE cl] with s hs
    exact (hg (ac y' s) ⟨(b5.mpr g2).le, by simpa [show as (ac y' s) = s from by ext; rfl] using
         (show ‖s‖ < η by simpa [ae] using hs).le⟩).trans (bB _ _)
  · filter_upwards [aE cl] with s hs
    have hU : |y| ≤ η := cx.mpr ⟨by linarith [hy.1, d1], by linarith [hy.2, d1]⟩
    have hw : ac y s ∈ e0 := o ⟨by simpa using hU,
     by simpa [show as (ac y s) = s from by ext; rfl] using
         (show ‖s‖ < η by simpa [ae] using hs).le⟩
    have mr : Ct (fun y' : ℝ => ac y' s) := continuousOn_univ.mp
      (dI eN cC (s := univ) (n := 1)).continuousOn
    exact ContinuousAt.comp (g := fun w => χ (Φ w) * J w)
     (((c0.comp_continuousOn z.continuousOn).mul bt).continuousAt (bo.mem_nhds hw)) mr.continuousAt
 have kv : (1 / (2 * ε)) * (∫ y in (-ε)..ε, G y) - G 0 =
   (1 / (2 * ε)) * ∫ y in (-ε)..ε, (G y - G 0) := by
  rw [gO l9 ke, jV, aw]; field_simp [gp.ne']; ring
 rw [kv, aF, ax (by positivity : 0 < 1 / (2 * ε))]
 have hbd : |∫ y in (-ε)..ε, (G y - G 0)| ≤ (δ / 2) * |ε - (-ε)| := by
  rw [← ai]
  refine jL fun y hy => ?_
  have g2 : -ε < y ∧ y ≤ ε := by rwa [Set.uIoc_of_le (by linarith : -ε ≤ ε)] at hy
  have he : dist y 0 < r := by
   rw [c4, cv, b5]; exact ⟨by linarith [g2.1], by linarith [g2.2]⟩
  simpa only [c4, ai] using (hr he).le
 rw [show ε - (-ε) = 2 * ε by ring, ax (by linarith [gp] : 0 < 2 * ε)] at hbd
 calc 1 / (2 * ε) * |∫ y in (-ε)..ε, (G y - G 0)|
       ≤ 1 / (2 * ε) * (δ / 2 * (2 * ε)) := bP hbd (by positivity)
  _ = δ / 2 := by field_simp [gp.ne']
  _ < δ := fS mm
private lemma tubular_nodal_lim {d : ℕ} (hd : 3 ≤ d) {f : aa (d + 1) → ℝ}
  (hf : ContDiff ℝ 1 f) (hy : ∀ x ∈ sD d, f x = 0 → aL f x ≠ 0) :
  rH (d - 1) {x ∈ sD d | f x = 0} < ⊤ ∧ Tendsto (du f) (𝓝[>] 0)
    (𝓝 (rH (d - 1) {x ∈ sD d | f x = 0}).toReal) := by
 obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
 simp only [bN]
 let S : Set (aa (m + 2)) := sD (m + 1); let Z : Set (aa (m + 2)) := {x ∈ S | f x = 0}
 have g2 : IsCompact Z := (dw (0 : aa (m + 2)) 1).inter_right (isClosed_eq hf.continuous al)
 have ha : ∀ eE ∈ Z, ∃ U : Set (aa (m + 2)), IsOpen U ∧ eE ∈ U ∧ rH m (Z ∩ U) < ⊤ ∧
   ∀ χ : aa (m + 2) → ℝ, Ct χ → (∀ x, 0 ≤ χ x) → (∀ x ∉ U, χ x = 0) →
    Tendsto (fun ε : ℝ => (1 / (2 * ε)) * ∫ x in S ∩ U, (if |f x| < ε then χ x * ‖aL f x‖ else 0)
      ∂rH (m + 1))
     (𝓝[>] 0) (𝓝 (∫ x in Z ∩ U, χ x ∂rH m)) :=
  fun eE dt => lk hf eE dt (hy eE dt.1 dt.2)
 by_cases bd : Z = ∅
 · change rH m Z < ⊤ ∧ Tendsto (du f) (𝓝[>] 0) (𝓝 (rH m Z).toReal)
   refine ⟨by simp [bd], ?_⟩
   simp only [bd, measure_empty, ENNReal.toReal_zero]
   have hK : ∀ x ∈ S, 0 < |f x| := fun x hx =>
    abs_pos.mpr fun h0 => Set.notMem_empty x (bd ▸ ⟨hx, h0⟩)
   obtain ⟨fp, gp, e0⟩ := (dw (0 : aa (m + 2)) 1).exists_isMinOn
    ⟨ab 0, by simp⟩ (bl.comp hf.continuous).continuousOn
   have g0 : 0 < |f fp| := hK fp gp
   refine dR.congr' ?_
   filter_upwards [self_mem_nhdsWithin,
    gr (isOpen_Iio.mem_nhds g0)] with ε (hQ : 0 < ε) (dl : ε < |f fp|)
   have hm : ∀ x ∈ S, (if |f x| < ε then ‖aL f x‖ else 0) = 0 := fun x hx =>
    if_neg (d7.mpr (dl.le.trans (e0 hx)))
   have hr : (∫ x in sD (m + 1), (if |f x| < ε then ‖aL f x‖ else 0) ∂rH (m + 1)) = 0 :=
    (a0 aq hm).trans (by simp)
   simp [du, hr]
 choose U hj hP g1 hi using ha
 choose fk c1 c0 using fun z hz => kJ.mp (hj z hz) z (hP z hz)
 obtain ⟨b0, d2⟩ := g2.elim_finite_subcover
  (fun z : Z => mB z.1 (fk z.1 z.2 / 2))
  (fun _ => bo)
  (fun x hx => fD.mpr ⟨⟨x, hx⟩, hG (cQ (c1 x hx))⟩)
 let ψ : Z → aa (m + 2) → ℝ := fun z x => max 0 (fk z.1 z.2 - ‖x - z.1‖)
 let o : aa (m + 2) → ℝ := fun x => ∑ z ∈ b0, ψ z x
 have ae : Ct o := eA _ fun z _ => al.max (al.sub (bf.comp (bm.sub al)))
 have bv : ∀ x ∈ Z, 0 < o x := fun x hx => by
  obtain ⟨z, f4, hk⟩ := kX.mp (d2 hx)
  refine Finset.sum_pos' (fun w _ => bB 0 _) ⟨z, f4, lt_max_of_lt_right ?_⟩
  have gs : ‖x - z.1‖ < fk z.1 z.2 / 2 := by simpa [dist_eq_norm] using hk
  linarith [c1 z.1 z.2]
 obtain ⟨e2, d1, hl⟩ := g2.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr bd) ae.continuousOn
 let r : ℝ := o e2 / 2; have bt : 0 < r := cQ (bv e2 d1); let Ω : Set (aa (m + 2)) := {x | r < o x}
 have hE : IsOpen Ω := ca al ae; have hg : Z ⊆ Ω := fun x hx => bj (fS (bv e2 d1)) (hl hx)
 let χ : Z → aa (m + 2) → ℝ := fun z x => ψ z x / max r (o x)
 have gn : ∀ z, Ct (χ z) := fun z => (al.max (al.sub (bf.comp (bm.sub al)))).div
   (al.max ae) fun _ => (bj bt (bB _ _)).ne'
 have c3 : ∀ z x, 0 ≤ χ z x := fun z x => bC (bB 0 _) (bt.le.trans (bB r _))
 have cd : ∀ z x, x ∉ U z.1 z.2 → χ z x = 0 := fun z x hx => by
  have hge : fk z.1 z.2 ≤ ‖x - z.1‖ := by
   by_contra gs
   exact hx (c0 z.1 z.2 (by simpa [dist_eq_norm] using lt_of_not_ge gs))
  simp [χ, ψ, max_eq_left (by linarith : fk z.1 z.2 - ‖x - z.1‖ ≤ 0)]
 have eu : ∀ x ∈ Ω, ∑ z ∈ b0, χ z x = 1 := fun x hx => by
  have hC : r < o x := hx; simp only [χ, ← ei, em hC.le]
  exact div_self (bt.trans hC).ne'
 have fc : rH m Z < ⊤ := by
  have hq : Z ⊆ ⋃ z ∈ b0, Z ∩ U z.1 z.2 := fun x hx => by
   obtain ⟨z, f4, hk⟩ := kX.mp (d2 hx)
   exact Set.mem_biUnion f4 ⟨hx, c0 z.1 z.2 (ed (by linarith [c1 z.1 z.2]) hk)⟩
  exact b2 (measure_mono hq)
   (b2 (measure_biUnion_finset_le b0 _) (ENNReal.sum_lt_top.mpr fun z _ => g1 z.1 z.2))
 refine ⟨fc, ?_⟩
 have : IsFiniteMeasure ((rH m).restrict Z) := ⟨by rw [et]; exact fc⟩
 have := bA (show 1 ≤ m + 1 by omega)
 have cR := tendsto_finsetSum b0 fun z _ => hi z.1 z.2 (χ z) (gn z) (c3 z) (cd z)
 have e1 : (∑ z ∈ b0, ∫ x in Z ∩ U z.1 z.2, χ z x ∂rH m) = (rH m Z).toReal := by
  have fn : ∀ z ∈ b0, (∫ x in Z ∩ U z.1 z.2, χ z x ∂rH m) = ∫ x in Z, χ z x ∂rH m := fun z _ => by
   rw [← i5 (hj z.1 z.2).measurableSet]
   refine a0 g2.isClosed.measurableSet fun x _ => ?_
   by_cases hx : x ∈ U z.1 z.2 <;> simp [hx, cd z x]
  rw [aQ rfl fn, ← eG b0 fun z _ => e8 (aY (1 : ℝ)) (gn z).aestronglyMeasurable
    (au fun x => by
     rw [ai, aJ (c3 z x)]
     refine jj ?_ (bt.le.trans (bB _ _))
     exact (Finset.single_le_sum (f := fun w => ψ w x)
      (fun w _ => bB 0 _) ‹z ∈ b0›).trans (bK r (o x))),
   a0 g2.isClosed.measurableSet (fun x hx => eu x (hg hx)),
   cI, aw, aX, Measure.real]
 rw [e1] at cR; have he : IsCompact (S \ Ω) := (dw 0 1).diff hE
 have f2 : ∃ c2 > 0, ∀ x ∈ S, |f x| < c2 → x ∈ Ω := by
  by_cases hA : S \ Ω = ∅
  · exact ⟨1, one_pos, fun x hx _ => by
     by_contra hn; exact Set.notMem_empty x (hA ▸ ⟨hx, hn⟩)⟩
  · obtain ⟨hh, f3, ht⟩ := he.exists_isMinOn
     (Set.nonempty_iff_ne_empty.mpr hA) (bl.comp hf.continuous).continuousOn
    have hF : 0 < |f hh| := abs_pos.mpr fun h0 => f3.2 (hg ⟨f3.1, h0⟩)
    exact ⟨|f hh|, hF, fun x hx gs => by
     by_contra hn; exact not_le_of_gt gs (ht ⟨hx, hn⟩)⟩
 obtain ⟨c2, hb, hv⟩ := f2
 refine cR.congr' ?_
 filter_upwards [self_mem_nhdsWithin, gr (isOpen_Iio.mem_nhds hb)] with ε _ (dl : ε < c2)
 simp only [du, ← b1]
 congr 1; have : IsFiniteMeasure ((rH (m + 1)).restrict S) := bA (by omega : 1 ≤ m + 1)
 obtain ⟨Mg, hN⟩ := (dw (0 : aa (m + 2)) 1).exists_bound_of_continuousOn
  (bf.comp (gl hf)).continuousOn
 have fn : ∀ z ∈ b0, (∫ x in S ∩ U z.1 z.2, (if |f x| < ε then χ z x * ‖aL f x‖ else 0)
    ∂rH (m + 1)) =
   ∫ x in S, (if |f x| < ε then χ z x * ‖aL f x‖ else 0)
    ∂rH (m + 1) := fun z _ => by
  rw [← i5 (hj z.1 z.2).measurableSet]
  refine a0 aq fun x _ => ?_
  by_cases hx : x ∈ U z.1 z.2 <;> simp [hx, cd z x]
 rw [aQ rfl fn, ← eG b0 (f := fun z x => if |f x| < ε then χ z x * ‖aL f x‖ else 0)
   fun z f4 => e8 (aY (max Mg 0))
    (cZ (ca (bl.comp hf.continuous) al).measurableSet
     ((gn z).measurable.mul (bf.comp (gl hf)).measurable)
     aK).aestronglyMeasurable
    (by filter_upwards [aE aq] with x hx
        split_ifs
        · have hw : χ z x ≤ 1 := jj
           ((Finset.single_le_sum (f := fun w => ψ w x) (fun w _ => bB 0 _) f4).trans (bK r (o x)))
           (bt.le.trans (bB _ _))
          rw [ai, aJ (aW (c3 z x) (aH _))]
          calc χ z x * ‖aL f x‖ ≤ 1 * max Mg 0 :=
                c6 hw
                 ((show ‖aL f x‖ ≤ Mg by simpa using hN x hx).trans (bB _ _))
                 (aH _) ci
           _ = max Mg 0 := b4 _
        · rw [ai, abs_zero]; exact bK _ _)]
 refine a0 aq fun x hx => ?_
 by_cases ho : |f x| < ε
 · simp [ho, ← Finset.sum_mul, eu x (hv x hx (ho.trans dl))]
 · simp [ho]
private noncomputable def aZ (k : ℕ) : Measure (aa k) :=
 Measure.map (EuclideanSpace.equiv (Fin k) ℝ).symm (gC k)
private lemma f5 (k : ℕ) :
  IsProbabilityMeasure (gC k) := by
 unfold gC gaussianCoefficients; infer_instance
private lemma dC (k : ℕ) :
  IsProbabilityMeasure (aZ k) := by
 have := f5 k
 exact Measure.isProbabilityMeasure_map (bG k).measurable.aemeasurable
private lemma fi (k : ℕ) :
  aZ k = volume.withDensity fun x : aa k =>
   ofReal ((sqrt (2 * π))⁻¹ ^ k * exp (-(‖x‖ ^ 2) / 2)) := by
 have bt : gC k = volume.withDensity fun a : Fin k → ℝ => ∏ i : Fin k, gaussianPDF 0 1 (a i) := by
  refine Measure.pi_eq (μ := fun _ : Fin k => gR 0 1) fun s hs => ?_
  rw [ds _ (kn hs), ← bZ (kn hs)]
  have ae : ((Set.univ.pi s).indicator fun a : Fin k → ℝ => ∏ i, gaussianPDF 0 1 (a i)) =
    fun a => ∏ i, (s i).indicator (gaussianPDF 0 1) (a i) := funext fun a => by
   by_cases ha : a ∈ Set.univ.pi s
   · rw [eM ha]; exact ic rfl fun i _ => (bQ (ha i trivial) _).symm
   · rw [fv ha]; obtain ⟨i, hi⟩ := not_forall.mp fun h => ha fun i _ => h i
     exact (Finset.prod_eq_zero (fB i) (b6 hi _)).symm
  have h1 : ∀ m : ℕ, ∀ g : Fin m → ℝ → En, (∀ i, Ms (g i)) →
    (∫⁻ a : Fin m → ℝ, ∏ i, g i (a i)) = ∏ i, ∫⁻ t, g i t := by
   intro m; induction m with
   | zero => intro _ _; simp [show (volume : Measure (Fin 0 → ℝ)) univ = 1 by
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1; simp]
   | succ r ih =>
    intro g w; have z := (k0 (fun _ : Fin (r + 1) => ℝ) 0).symm
    have bd : Ms (fun a : Fin (r + 1) → ℝ => ∏ i, g i (a i)) :=
     Finset.measurable_prod _ fun i _ => (w i).comp (bT i)
    rw [← z.map_eq, dy bd z.measurable, df fun p : ℝ × (Fin r → ℝ) => show
      (∏ i : Fin (r + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p i)) =
      g 0 p.1 * ∏ i : Fin r, g i.succ (p.2 i) by
      rw [Fin.prod_univ_succ]; simp]
    have bv : Ms (fun b : Fin r → ℝ => ∏ i : Fin r, g i.succ (b i)) :=
     Finset.measurable_prod _ fun i _ => (w i.succ).comp (bT i)
    rw [Measure.volume_eq_prod, kH (w 0).aemeasurable bv.aemeasurable,
     ih _ fun i => w i.succ, Fin.prod_univ_succ]
  simp_rw [ae, h1 k _ fun i => (i2 0 1).indicator (hs i), bZ (hs _), ← ds _ (hs _), ← iS 0 a1]
 ext E hEm; let o := bG k
 rw [aZ, show ((EuclideanSpace.equiv (Fin k) ℝ).symm : (Fin k → ℝ) → aa k) = o from rfl,
  cW o.measurable hEm, bt, ds _ (o.measurable hEm),
  ds _ hEm, ← bZ hEm,
  ← (hJ k).lintegral_comp_emb o.measurableEmbedding,
  ← bZ (o.measurable hEm)]
 refine df fun a => ?_
 by_cases ha : o a ∈ E
 · rw [eM (show a ∈ o ⁻¹' E from ha), eM ha]
   simp_rw [show ∀ i : Fin k, gaussianPDF 0 1 (a i) = ofReal
    ((sqrt (2 * π))⁻¹ * exp (-(a i ^ 2) / 2)) from fun _ => by
     simp [gaussianPDF, gaussianPDFReal]]
   rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, kg,
    Finset.prod_const, gx, eL, ← exp_sum]
   congr 3
   have b0 : ‖o a‖ ^ 2 = ∑ i : Fin k, a i ^ 2 := by
    simp [EuclideanSpace.norm_eq, show ∀ i, (o a) i = a i from fun _ => rfl,
     sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
   rw [b0, neg_div, ei, ← Finset.sum_neg_distrib]; exact aQ rfl fun _ _ => neg_div _ _
 · have h1 : a ∉ o ⁻¹' E := ha; have h2 : bG k a ∉ E := ha; simp only [b6 h1, b6 h2]
private lemma gd {k : ℕ} (Q : aa k ≃ₗᵢ[ℝ] aa k) :
  Measure.map Q (aZ k) = aZ k := by
 ext E hEm
 rw [cW Q.continuous.measurable hEm, fi k, ds _ (Q.continuous.measurable hEm), ds _ hEm,
  ← bZ (Q.continuous.measurable hEm),
  ← bZ hEm]
 conv_rhs =>
  rw [← Q.measurePreserving.lintegral_comp_emb Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
 refine df fun x => ?_
 by_cases hx : Q x ∈ E
 · have o : x ∈ Q ⁻¹' E := hx; simp only [bQ hx, bQ o, Q.norm_map]
 · have o : x ∉ Q ⁻¹' E := hx; simp only [b6 hx, b6 o]
private lemma fg {k : ℕ} {E : Set (aa k)} (hE : volume E = 0) :
  aZ k E = 0 := by
 rw [fi k]; exact withDensity_absolutelyContinuous _ _ hE
private lemma lK (m : ℕ) :
  MeasurePreserving (fun p : ℝ × aa m => ac p.1 p.2)
   ((gR 0 1).prod (aZ m)) (aZ (m + 1)) := by
 have := dC m; have r : Ms (fun p : ℝ × aa m => ac p.1 p.2) := (eb m).measurable
 refine ⟨r, ?_⟩
 ext E hEm; have h1 : gR 0 1 = volume.withDensity (gaussianPDF 0 1) := iS 0 a1
 rw [cW r hEm, Measure.prod_apply (r hEm), fi (m + 1), ds _ hEm, ← bZ hEm,
  ← (eb m).lintegral_comp_emb (gQ m)]
 have hd : Ms (fun x : aa (m + 1) => ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-(‖x‖ ^ 2) / 2))) :=
  bb.comp (aK.mul (fH.measurable.comp ((bf.measurable.pow_const 2).neg.div_const 2)))
 rw [fG (fun p : ℝ × aa m => (E.indicator fun x =>
  ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-(‖x‖ ^ 2) / 2)))
  (ac p.1 p.2)) ((hd.indicator hEm).comp r).aemeasurable]
 conv_lhs => rw [h1]
 have w : Ms (fun y : aa m => ofReal ((sqrt (2 * π))⁻¹ ^ m * exp (-(‖y‖ ^ 2) / 2))) :=
  bb.comp (aK.mul (fH.measurable.comp ((bf.measurable.pow_const 2).neg.div_const 2)))
 have o : Ms (fun t : ℝ => aZ m (Prod.mk t ⁻¹' ((fun p : ℝ × aa m => ac p.1 p.2) ⁻¹' E))) := by
  have bd : (fun t : ℝ => aZ m (Prod.mk t ⁻¹' ((fun p : ℝ × aa m => ac p.1 p.2) ⁻¹' E))) =
    fun t => ∫⁻ y, ((fun p : ℝ × aa m => ac p.1 p.2) ⁻¹' E).indicator
     (fun p => ofReal ((sqrt (2 * π))⁻¹ ^ m * exp (-(‖p.2‖ ^ 2) / 2))) (t, y) := by
   ext t; rw [fi m, ds _ (g4 (r hEm)), ← bZ (g4 (r hEm))]
   exact df fun y => by by_cases hy : ac t y ∈ E <;> simp [hy]
  rw [bd]; exact lb ((w.comp cL).indicator (r hEm))
 rw [jN _ (i2 0 1) o]
 refine df fun t => ?_
 simp only [Pi.mul_apply]
 rw [fi m, ds _ (g4 (r hEm)), ← bZ (g4 (r hEm)), ← dG _ (w.indicator (g4 (r hEm)))]
 refine df fun y => ?_
 by_cases hy : ac t y ∈ E
 · have z : y ∈ Prod.mk t ⁻¹' ((fun p : ℝ × aa m => ac p.1 p.2) ⁻¹' E) := hy
   have ae : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
   simp only [bQ z, bQ hy, gaussianPDF, ← a8 ae]
   simp only [gaussianPDFReal, cv, NNReal.coe_one, aX]
   congr 1
   rw [co, show -(t ^ 2 + ‖y‖ ^ 2) / 2 = -(t ^ 2) / 2 + -(‖y‖ ^ 2) / 2 by ring, exp_add, pow_succ]
   ring
 · have z : y ∉ Prod.mk t ⁻¹' ((fun p : ℝ × aa m => ac p.1 p.2) ⁻¹' E) := hy; simp [hy, z]
private lemma j7 {m : ℕ} (hm : 1 ≤ m) :
  Measure.map (fun x : aa (m + 1) => ‖x‖⁻¹ • x) (aZ (m + 1)) = (ofReal (ad m))⁻¹ •
    (rH m).restrict (mS 0 1) := by
 have := dC (m + 1); have bt : Ms (fun x : aa (m + 1) => ‖x‖⁻¹ • x) := bf.measurable.inv.smul b3
 let c : En := ∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ m) *
  ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-(r ^ 2) / 2))
 have bv : ∀ E : Set (aa (m + 1)), Mz E → Measure.map (fun x => ‖x‖⁻¹ • x) (aZ (m + 1)) E =
    c * ((rH m).restrict (mS 0 1) E) := fun E w => by
  rw [cW bt w, fi (m + 1), ds _ (bt w), ← bZ (bt w),
   lintegral_polar hm (show Ms (((fun x : aa (m + 1) => ‖x‖⁻¹ • x) ⁻¹' E).indicator
    fun x : aa (m + 1) => ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) *
     exp (-‖x‖ ^ 2 / 2))) from (bb.comp (aK.mul
    (fH.measurable.comp ((bf.measurable.pow_const 2).neg.div_const 2)))).indicator (bt w))]
  have hc : ∀ r ∈ Ioi (0 : ℝ), ofReal (r ^ m) * (∫⁻ o in mS (0 : aa (m + 1)) 1,
     ((fun x => ‖x‖⁻¹ • x) ⁻¹' E).indicator (fun x => ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) *
       exp (-(‖x‖ ^ 2) / 2))) (r • o) ∂rH m) =
    (ofReal (r ^ m) * ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-(r ^ 2) / 2))) *
     (rH m).restrict (mS 0 1) E := fun r hr => by
   have c1 : 0 < r := hr
   have c0 : ∀ o ∈ mS (0 : aa (m + 1)) 1, ((fun x => ‖x‖⁻¹ • x) ⁻¹' E).indicator (fun x =>
      ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-(‖x‖ ^ 2) / 2))) (r • o) =
     ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-(r ^ 2) / 2)) * E.indicator 1 o := fun o c2 => by
    have h1 : ‖o‖ = 1 := by simpa using c2
    have bd : ‖r • o‖ = r := by simp [norm_smul, h1, abs_of_pos c1]
    have b0 : ‖r • o‖⁻¹ • (r • o) = o := by
     rw [bd, c7, bV c1.ne', dr]
    by_cases cs : o ∈ E
    · have ae : r • o ∈ (fun x : aa (m + 1) => ‖x‖⁻¹ • x) ⁻¹' E := by
       change ‖r • o‖⁻¹ • (r • o) ∈ E; rwa [b0]
      rw [bQ ae, bQ cs, bd]; simp
    · have ae : r • o ∉ (fun x : aa (m + 1) => ‖x‖⁻¹ • x) ⁻¹' E := by
       change ‖r • o‖⁻¹ • (r • o) ∉ E; rwa [b0]
      rw [b6 ae, b6 cs]; simp
   rw [bn aq c0, dG _ (measurable_one.indicator w), iZ w, ← aR]
  have z : Ms (fun r : ℝ => ofReal (r ^ m) *
    ofReal ((sqrt (2 * π))⁻¹ ^ (m + 1) * exp (-r ^ 2 / 2))) :=
   (bb.comp (b3.pow_const m)).mul
    (bb.comp (aK.mul (fH.measurable.comp ((b3.pow_const 2).neg.div_const 2))))
  rw [bn a6 hc, lintegral_mul_const _ z]
 have cR : c = (ofReal (ad m))⁻¹ := by
  have h1 := bv univ jd; rw [cW bt jd, Set.preimage_univ, iy, et, ev hm] at h1
  have cd : ofReal (ad m) ≠ 0 := (eC.mpr (aI m)).ne'
  exact (km cd i3).mp (by rw [aO, ← h1, ENNReal.mul_inv_cancel cd i3])
 ext E w; rw [bv E w, cR, Measure.smul_apply, aw]
private noncomputable def cu {k : ℕ} (p : aa k × aa k) : aa k × aa k :=
 let u : aa k := ‖p.1‖⁻¹ • p.1; let w : aa k := p.2 - inner ℝ u p.2 • u
 (u, ‖w‖⁻¹ • w)
private noncomputable def aP {k : ℕ} (φ : ℝ) (p : aa k × aa k) : aa k × aa k :=
 (cos φ • p.1 + sin φ • p.2, -(sin φ) • p.1 + cos φ • p.2)
private def a3 (d : ℕ) : Set (aa (d + 1) × aa (d + 1)) :=
 {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}
private lemma fl (d : ℕ) : Mz (a3 d) := by
 have w : Ct (fun p : Am d × Am d => ‖p.1‖) := bf.comp aB
 have r : Ct (fun p : Am d × Am d => ‖p.2‖) := bf.comp aU
 have o : Ct (fun p : Am d × Am d => inner ℝ p.1 p.2) := Continuous.inner aB aU
 exact ((isClosed_eq w al).inter ((isClosed_eq r al).inter (isClosed_eq o al))).measurableSet
private noncomputable def aC (d : ℕ) : Measure (aa (d + 1) × aa (d + 1)) :=
 Measure.map cu ((aZ (d + 1)).prod (aZ (d + 1)))
private lemma ef {k : ℕ} : Ms (cu (k := k)) := by
 have o : Ms (fun p : aa k × aa k => ‖p.1‖⁻¹ • p.1) := (bf.comp aB).measurable.inv.smul cq
 have r : Ms (fun p : aa k × aa k => p.2 - inner ℝ (‖p.1‖⁻¹ • p.1) p.2 • (‖p.1‖⁻¹ • p.1)) :=
  cL.sub ((g8 o cL).smul o)
 exact o.prodMk ((bf.measurable.comp r).inv.smul r)
private lemma d8 (d : ℕ) :
  IsProbabilityMeasure (aC d) := by
 have := dC (d + 1)
 exact Measure.isProbabilityMeasure_map ef.aemeasurable
private lemma ij {d : ℕ} (hd : 2 ≤ d)
  {H : aa (d + 1) × aa (d + 1) → En} (bd : Ms H)
  (Q : aa (d + 1) → (aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1)))
  (hQ : ∀ u ∈ sD d, Q u (ab 0) = u) {x : aa (d + 1)} (hx : x ≠ 0) :
  (∫⁻ y, H (cu (x, y)) ∂aZ (d + 1)) = (ofReal (ad (d - 1)))⁻¹ * ∫⁻ w in mS (0 : aa d) 1,
    H (‖x‖⁻¹ • x, Q (‖x‖⁻¹ • x) (ac 0 w)) ∂rH (d - 1) := by
 have := dC d; have := dC 1; have bv : 0 < ‖x‖ := cO.mpr hx; let u : aa (d + 1) := ‖x‖⁻¹ • x
 have hu : u ∈ sD d := by simp [u, sD, sphere, norm_smul, inv_mul_cancel₀ bv.ne']
 have r : Ms (fun y : aa (d + 1) => H (cu (x, y))) := bd.comp (ef.comp (aK.prodMk b3))
 have ae := lK d
 have c3 : Ms (fun w : aa d => (u, Q u (ac 0 w))) := aK.prodMk ((Q u).continuous.measurable.comp
   (dH.mpr fun i => cases al (fun j => (cA) j) i).measurable)
 have cs : Ms (fun z : aa (d + 1) => H (cu (x, Q u z))) := r.comp (Q u).continuous.measurable
 rw [← gd (Q u), dy r (Q u).continuous.measurable, ← ae.map_eq, dy cs ae.measurable,
  fG (fun q : ℝ × aa d => H (cu (x, Q u (ac q.1 q.2))))
   ((r.comp (Q u).continuous.measurable).comp ae.measurable).aemeasurable]
 have cR : aZ d {(0 : aa d)} = 0 := fg
  (by have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; exact ig 0)
 have bt : ∀ t : ℝ, (∫⁻ z : aa d, H (cu (x, Q u (ac t z))) ∂aZ d) =
   (ofReal (ad (d - 1)))⁻¹ * ∫⁻ w in mS (0 : aa d) 1, H (u, Q u (ac 0 w)) ∂rH (d - 1) := fun t => by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have c0 : (ofReal (ad k))⁻¹ * (∫⁻ w in mS (0 : aa (k + 1)) 1, H (u, Q u (ac 0 w)) ∂rH k) =
    ∫⁻ z : aa (k + 1), H (u, Q u (ac 0 (‖z‖⁻¹ • z))) ∂aZ (k + 1) := by
   rw [← dy (f := fun w => H (u, Q u (ac 0 w))) (g := fun z : aa (k + 1) => ‖z‖⁻¹ • z) (bd.comp c3)
     (bf.measurable.inv.smul b3),
    j7 (by omega : 1 ≤ k), lintegral_smul_measure, aw]
  change _ = (ofReal (ad k))⁻¹ * ∫⁻ w in mS (0 : aa (k + 1)) 1, H (u, Q u (ac 0 w)) ∂rH k; rw [c0]
  refine eZ (Filter.Eventually.mono (compl_mem_ae_iff.mpr cR) fun z (hz : z ≠ 0) => ?_)
  have o : 0 < ‖z‖ := cO.mpr hz; have b0 : inner ℝ u (Q u (ac t z)) = t := by
   have h0 : inner ℝ (Q u (ab 0)) (Q u (ac t z)) = t := by
    rw [(Q u).inner_map_map, bI, ch]
   rwa [hQ u hu] at h0
  have c1 : Q u (ac t z) - inner ℝ u (Q u (ac t z)) • u = ‖z‖ • Q u (ac 0 (‖z‖⁻¹ • z)) := by
   have hc : ac t z - t • ab 0 = ‖z‖ • ac 0 (‖z‖⁻¹ • z) := by
    ext i; exact cases (by simp [ch, aD])
     (fun j => by simp [dZ, aD, mul_inv_cancel_left₀ o.ne']) i
   have h0 : t • u = Q u (t • ab 0) := by rw [bh, hQ u hu]
   rw [b0, h0, ← d6, hc, bh]
  have c2 : ‖ac 0 (‖z‖⁻¹ • z)‖ = 1 := (eT (aH _) ci).mp
   (by rw [co, aV, ai, abs_inv, ax o, bV o.ne']; ring)
  dsimp only [cu, u]; rw [c1, aV, (Q u).norm_map, c2, aX, ai, ax o, inv_smul_smul₀ o.ne']
 simp_rw [bt, dV, iy, aX]; rfl
private lemma g6 {d : ℕ} (hd : 2 ≤ d)
  {H : aa (d + 1) × aa (d + 1) → En} (o : Ms H)
  (Q : aa (d + 1) → (aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1)))
  (hQ : ∀ u ∈ sD d, Q u (ab 0) = u) :
  (∫⁻ p, H p ∂aC d) = (ofReal (ad d * ad (d - 1)))⁻¹ * ∫⁻ u in sD d, (∫⁻ w in mS (0 : aa d) 1,
    H (u, Q u (ac 0 w)) ∂rH (d - 1)) ∂rH d := by
 have := dC (d + 1)
 have z : Ms (fun x : aa (d + 1) => ∫⁻ y, H (cu (x, y)) ∂aZ (d + 1)) :=
  (o.comp ef).lintegral_prod_right'
 have h0 : aZ (d + 1) {(0 : aa (d + 1))} = 0 := fg (by simp)
 have hsc : ∀ x : aa (d + 1), x ≠ 0 → (∫⁻ y, H (cu (x, y)) ∂aZ (d + 1)) =
   ∫⁻ y, H (cu (‖x‖⁻¹ • x, y)) ∂aZ (d + 1) := fun x hx => by
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
   simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']
  rw [ij hd o Q hQ hx, ij hd o Q hQ (fun h => by simp [h] at h1), h1, inv_one, dr]
 rw [aC, dy o ef, fG (fun p => H (cu p)) (o.comp ef).aemeasurable, eZ
   (Filter.Eventually.mono (compl_mem_ae_iff.mpr h0) fun x hx => hsc x hx),
  ← dy (g := fun x : aa (d + 1) => ‖x‖⁻¹ • x) z (bf.measurable.inv.smul b3),
  j7 (by omega : 1 ≤ d), lintegral_smul_measure, aw,
  bn aq fun u hu => show
   (∫⁻ y, H (cu (u, y)) ∂aZ (d + 1)) = (ofReal (ad (d - 1)))⁻¹ * ∫⁻ w in mS (0 : aa d) 1,
     H (u, Q u (ac 0 w)) ∂rH (d - 1) by
   have r : ‖u‖ = 1 := by simpa using hu
   rw [ij hd o Q hQ (fun h => by simp [h] at r), r, inv_one, dr],
  lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (eC.mpr (aI _)).ne'),
  ← aR, ← ENNReal.mul_inv (inl (eC.mpr (aI _)).ne') (inl b7.ne),
  a8 (aI d).le]; rfl
private lemma gi {d : ℕ} (hd : 2 ≤ d)
  {H : aa (d + 1) × aa (d + 1) → ℝ} (z : Ms H)
  (c2 : ∃ M : ℝ, ∀ p ∈ a3 d, |H p| ≤ M)
  (Q : aa (d + 1) → (aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1)))
  (hQ : ∀ u ∈ sD d, Q u (ab 0) = u) :
  (∫ p, H p ∂aC d) = (ad d * ad (d - 1))⁻¹ * ∫ u in sD d, (∫ w in mS (0 : aa d) 1,
    H (u, Q u (ac 0 w)) ∂rH (d - 1)) ∂rH d := by
 obtain ⟨M, hM⟩ := c2; let B := max M 0; have hBp : 0 ≤ B := bK _ _; have := d8 d
 have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA (by omega : 1 ≤ d)
 have : IsFiniteMeasure ((rH (d - 1)).restrict (mS (0 : aa d) 1)) :=
  by obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
     exact bA (by omega)
 have ae : ∀ u ∈ sD d, ∀ w ∈ mS (0 : aa d) 1, (u, Q u (ac 0 w)) ∈ a3 d := fun u hu w hw => by
  have bd : ‖u‖ = 1 := by simpa [sD, sphere] using hu
  have eu : ‖ac 0 w‖ = 1 := (eT (aH _) ci).mp
   (by rw [co, show ‖w‖ = 1 by simpa using hw]; ring)
  refine ⟨bd, by rw [(Q u).norm_map, eu], ?_⟩
  calc inner ℝ u (Q u (ac 0 w))
        = inner ℝ (Q u (ab 0)) (Q u (ac 0 w)) := by
         rw [hQ u hu]
   _ = 0 := by rw [(Q u).inner_map_map, bI, ch]
 have eE : ∀ᵐ p ∂aC d, p ∈ a3 d := by
  have c0 := fl d
  rw [er, show {p | p ∉ a3 d} = (a3 d)ᶜ from rfl, ← iZ c0.compl, g6 hd (H := (a3 d)ᶜ.indicator 1)
    (aK.indicator c0.compl) Q hQ,
   show (∫⁻ u in sD d, (∫⁻ w in mS (0 : aa d) 1, (a3 d)ᶜ.indicator 1 (u, Q u (ac 0 w)) ∂rH (d - 1))
     ∂rH d) = 0 by
    unfold sD sphere; rw [bn aq fun u hu => by
     rw [bn aq fun w hw =>
     b6 (show (u, Q u (ac 0 w)) ∉ (a3 d)ᶜ from fun hc => hc (ae u hu w hw)) 1, fJ], fJ],
   bD]
 have dl : ∀ u, Ms (fun w : aa d => (u, Q u (ac 0 w))) := fun u =>
  aK.prodMk ((Q u).continuous.measurable.comp
   (dH.mpr fun i => cases al (fun j => (cA) j) i).measurable)
 have bt : ∀ {G : aa (d + 1) × aa (d + 1) → ℝ}, Ms G → (∀ p ∈ a3 d, |G p| ≤ B) → ∀ u ∈ sD d,
   IntegrableOn (fun w => G (u, Q u (ac 0 w))) (mS 0 1) (rH (d - 1)) := fun {G} o r u hu =>
  (aY B).mono' (o.comp (dl u)).aestronglyMeasurable
   ((aE aq).mono fun w hw => (ai _).trans_le (r _ (ae u hu w hw)))
 have hnn : ∀ {G : aa (d + 1) × aa (d + 1) → ℝ}, Ms G → (∀ p, 0 ≤ G p) → (∀ p ∈ a3 d, |G p| ≤ B) →
   IntegrableOn (fun u => ∫ w in mS (0 : aa d) 1, G (u, Q u (ac 0 w)) ∂rH (d - 1)) (sD d) (rH d) ∧
   (∫ p, G p ∂aC d) = (ad d * ad (d - 1))⁻¹ * ∫ u in sD d, (∫ w in mS (0 : aa d) 1,
     G (u, Q u (ac 0 w)) ∂rH (d - 1)) ∂rH d := by
  intro G o hG0 r; have hL := g6 hd (H := fun p => ofReal (G p)) (bb.comp o) Q hQ
  have hsp := bE (aI d) (aI (d - 1))
  have cR : ∀ u ∈ sD d, ofReal (∫ w in mS (0 : aa d) 1, G (u, Q u (ac 0 w)) ∂rH (d - 1)) =
    ∫⁻ w in mS (0 : aa d) 1, ofReal (G (u, Q u (ac 0 w))) ∂rH (d - 1) := fun u hu =>
   dB (bt o r u hu) (au fun _ => hG0 _)
  have c3 : AEStronglyMeasurable (fun u => ∫ w in mS (0 : aa d) 1, G (u, Q u (ac 0 w)) ∂rH (d - 1))
    ((rH d).restrict (sD d)) := by
   have h1 : AEMeasurable (fun u => ∫⁻ w in mS (0 : aa d) 1,
     ofReal (G (u, Q u (ac 0 w))) ∂rH (d - 1))
     ((rH d).restrict (sD d)) := by
    have d2 : Ms (fun x : aa (d + 1) => ofReal (ad (d - 1)) *
       ∫⁻ y, ofReal (G (cu (x, y))) ∂aZ (d + 1)) := by
     have := dC (d + 1); exact ((bb.comp o).comp ef).lintegral_prod_right'.const_mul _
    refine d2.aemeasurable.congr ((aE aq).mono fun u hu => ?_)
    dsimp only
    have bd : ‖u‖ = 1 := by simpa [sD, sphere] using hu
    have dt : u ≠ 0 := fun h => by simp [h] at bd
    have d1 := ij hd (H := fun p => ofReal (G p)) (bb.comp o) Q hQ dt
    rw [d1, bd, inv_one, dr, ← aR, ENNReal.mul_inv_cancel (eC.mpr (aI _)).ne' b7.ne, b4]
   exact (aestronglyMeasurable_iff_aemeasurable.mpr
    (by exact (ENNReal.measurable_toReal.comp_aemeasurable h1))).congr
    ((aE (aq : Mz (sD d))).mono fun u hu => by
     change (∫⁻ w in mS (0 : aa d) 1, ofReal (G (u, Q u (ac 0 w))) ∂rH (d - 1)).toReal = _
     rw [← cR u hu, eg (dx fun _ => hG0 _)])
  have cs : IntegrableOn (fun u => ∫ w in mS (0 : aa d) 1, G (u, Q u (ac 0 w)) ∂rH (d - 1)) (sD d)
    (rH d) :=
   (aY (ad (d - 1) * B)).mono' c3
    ((aE aq).mono fun u hu => by
     rw [ai, aJ (dx fun _ => hG0 _)]
     refine (kB (bt o r u hu) (aY B) aq
      fun w hw => (le_abs_self _).trans (r _ (ae u hu w hw))).trans_eq ?_
     obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
     rw [cI, aw, Measure.real, c9 (by omega)])
  refine ⟨cs, ?_⟩
  rw [cH (au hG0) o.aestronglyMeasurable, hL, kC, ENNReal.toReal_inv, eg hsp.le,
   ← bn (s := sD d) aq cR,
   ← dB cs (au fun _ => dx fun _ => hG0 _),
   eg (dx fun _ => dx fun _ => hG0 _)]
 let Hp : aa (d + 1) × aa (d + 1) → ℝ := fun p => max (H p) 0
 let Hn : aa (d + 1) × aa (d + 1) → ℝ := fun p => max (-H p) 0
 have b0 : ∀ p ∈ a3 d, |Hp p| ≤ B := fun p hp => by
  rw [aJ (bK _ _)]; exact max_le ((le_abs_self _).trans ((hM p hp).trans (bB _ _))) hBp
 have cd : ∀ p ∈ a3 d, |Hn p| ≤ B := fun p hp => by
  rw [aJ (bK _ _)]; exact max_le ((neg_le_abs _).trans ((hM p hp).trans (bB _ _))) hBp
 have c1 : ∀ {G : aa (d + 1) × aa (d + 1) → ℝ}, Ms G →
   (∀ p ∈ a3 d, |G p| ≤ B) → Integrable G (aC d) := fun {G} o r =>
  (aY B).mono' o.aestronglyMeasurable (eE.mono fun p hp => (ai _).trans_le (r p hp))
 have bv : H = fun p => Hp p - Hn p := funext fun p => by
  dsimp only [Hp, Hn]; rcases le_total 0 (H p) with h | h
  · rw [eo h, em (by linarith), cv]
  · rw [em h, eo (by linarith), gM, neg_neg]
 have h1 := hnn (z.max aK) (fun _ => bK _ _) b0
 have h2 := hnn (G := Hn) (z.neg.max aK) (fun _ => bK _ _) cd
 conv_lhs => rw [bv]
 rw [bW (c1 (G := Hp) (z.max aK) b0) (c1 (G := Hn) (z.neg.max aK) cd),
  h1.2, h2.2, ← mul_sub, ← bW h1.1 h2.1]
 congr 1; refine a0 aq fun u hu => ?_
 rw [← bW (bt (G := Hp) (z.max aK) b0 u hu) (bt (G := Hn) (z.neg.max aK) cd u hu)]
 exact a0 aq fun w _ => (dq bv _).symm
private noncomputable def bx {k : ℕ} (g : Fin k → aa k) (x : aa k) : aa k :=
 toLp 2 fun j => inner ℝ (gramSchmidtNormed ℝ g j) x
private lemma lM {k : ℕ} (Q : aa k ≃ₗᵢ[ℝ] aa k) (g : Fin k → aa k) :
  ∀ j : Fin k, gramSchmidtNormed ℝ (fun i => Q (g i)) j = Q (gramSchmidtNormed ℝ g j) := by
 have o : ∀ j : Fin k, gramSchmidt ℝ (fun i => Q (g i)) j = Q (gramSchmidt ℝ g j) := fun j => by
  induction j using Fin.strong_induction_on with
  | h j ih =>
   rw [jS, jS, d6, cD]; congr 1
   refine aQ rfl fun i hi => ?_
   rw [ih i (Finset.mem_Iio.mp hi), jR, jR, Q.norm_map, Q.inner_map_map, bh]
 intro j; simp only [gramSchmidtNormed, o j, Q.norm_map, bh]
private lemma lN {α ι : Type*} [MeasurableSpace α] {k : ℕ}
  (s : Finset ι) {f : ι → α → aa k} (hf : ∀ i ∈ s, Ms (f i)) :
  Ms (fun a => ∑ i ∈ s, f i a) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [measurable_const]
 | insert i t hit ih =>
  simp_rw [e5 hit]
  exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
private lemma kx {k : ℕ} (j : Fin k) :
  Ms (fun g : Fin k → aa k => gramSchmidtNormed ℝ g j) := by
 have o : ∀ j : Fin k, Ms (fun g : Fin k → aa k => gramSchmidt ℝ g j) := fun j => by
  induction j using Fin.strong_induction_on with
  | h j ih =>
   have r : (fun g : Fin k → aa k => gramSchmidt ℝ g j) = fun g => g j - ∑ i ∈ Finset.Iio j,
      (inner ℝ (gramSchmidt ℝ g i) (g j) /
      ‖gramSchmidt ℝ g i‖ ^ 2) • gramSchmidt ℝ g i := funext fun g => by
    rw [jS]; congr 1; refine aQ rfl fun i _ => ?_
    rw [jR]; simp
   rw [r]; refine (bT j).sub (lN _ fun i hi => ?_)
   have z := ih i (Finset.mem_Iio.mp hi)
   have w : Ms (fun g : Fin k → aa k => inner ℝ (gramSchmidt ℝ g i) (g j)) :=
    jl.measurable.comp (z.prodMk (bT j))
   exact (w.div (z.norm.pow_const 2)).smul z
 exact (o j).norm.inv.smul (o j)
private lemma li {k m : ℕ} (r : m < k) :
  Mz {g : Fin k → aa k |
   g ⟨m, r⟩ ∈ span ℝ (range fun i : Fin m => g ⟨i.1, d5 i.2 r⟩)} := by
 have bt : {g : Fin k → aa k |
   g ⟨m, r⟩ ∈ span ℝ (range fun i : Fin m => g ⟨i.1, d5 i.2 r⟩)} =
   ⋃ N : ℕ, {g : Fin k → aa k | ∃ c ∈ cB (0 : aa m) (N : ℝ),
    (∑ i : Fin m, c i • g ⟨i.1, d5 i.2 r⟩) = g ⟨m, r⟩} := by
  ext g; simp only [kO, fD, Metric.mem_closedBall, ju, k3]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨_, c, _, hc⟩ => ⟨fun i => c i, hc⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ‖(toLp 2 c : aa m)‖; exact ⟨N, toLp 2 c, hN, hc⟩
 rw [bt]
 refine MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
 rw [← isSeqClosed_iff_isClosed]; intro gs g bv hlim
 choose cs bd z using bv
 obtain ⟨c, ae, sub, o, w⟩ := (i6 (0 : aa m) N).tendsto_subseq bd
 refine ⟨c, ae, hT (f := fun n => ∑ i : Fin m, cs (sub n) i • gs (sub n) ⟨i.1, d5 i.2 r⟩)
  (l := atTop) ?_ ?_⟩
 · exact tendsto_finsetSum _ fun i _ => (((cA) i).continuousAt.tendsto.comp w).smul
     ((fA _).continuousAt.tendsto.comp (hlim.comp o.tendsto_atTop))
 · have ht : Tendsto (fun n => gs (sub n) ⟨m, r⟩) atTop (𝓝 (g ⟨m, r⟩)) :=
    (fA (⟨m, r⟩ : Fin k)).continuousAt.tendsto.comp (hlim.comp o.tendsto_atTop)
   exact ht.congr fun n => (z (sub n)).symm
private lemma lB {k' m : ℕ} (o : m < k' + 1) :
  ∀ᵐ g ∂(Measure.pi fun _ : Fin (k' + 1) => aZ (k' + 1)), g ⟨m, o⟩ ∉ span ℝ
    (range fun i : Fin m => g ⟨i.1, d5 i.2 o⟩) := by
 have := dC (k' + 1)
 have hσ : ∀ _ : Fin (k' + 1), SigmaFinite (aZ (k' + 1)) :=
  fun _ => IsFiniteMeasure.toSigmaFinite _
 let z : Fin (k' + 1) := ⟨m, o⟩
 let Sbad : Set (Fin (k' + 1) → aa (k' + 1)) :=
  {g | g z ∈ span ℝ (range fun i : Fin m => g ⟨i.1, d5 i.2 o⟩)}
 have b0 : Mz Sbad := li o
 rw [er, show {g : Fin (k' + 1) → aa (k' + 1) | ¬g z ∉
  span ℝ (range fun i : Fin m => g ⟨i.1, d5 i.2 o⟩)} = Sbad by
   ext g; simp [Sbad]]
 let mp := (@measurePreserving_piFinSuccAbove k' (fun _ => aa (k' + 1)) _
  (fun _ => aZ (k' + 1)) hσ z).symm
 rw [← mp.map_eq, cW mp.measurable b0, Measure.prod_apply_symm (mp.measurable b0)]
 refine (df fun r => ?_).trans fJ
 let w : Fin m → aa (k' + 1) := fun i => z.insertNth (α := fun _ => aa (k' + 1)) 0 r ⟨i.1, d5 i.2 o⟩
 let W : Submodule ℝ (aa (k' + 1)) := span ℝ (range w)
 have ae : (fun v : aa (k' + 1) => (v, r)) ⁻¹'
   ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => aa (k' + 1)) z).symm ⁻¹' Sbad) ⊆
   (W : Set (aa (k' + 1))) := fun v hv => by
  have bd : z.insertNth (α := fun _ => aa (k' + 1)) v r z ∈ span ℝ
   (range fun i : Fin m => z.insertNth (α := fun _ => aa (k' + 1)) v r ⟨i.1, d5 i.2 o⟩) := hv
  rw [z.insertNth_apply_same] at bd
  have bt : (fun i : Fin m => z.insertNth (α := fun _ => aa (k' + 1)) v r
    ⟨i.1, d5 i.2 o⟩) = w := funext fun i => by
   obtain ⟨i', cs⟩ := Fin.exists_succAbove_eq
    (show (⟨i.1, d5 i.2 o⟩ : Fin (k' + 1)) ≠ z from dv (ne_of_lt i.2))
   dsimp only [w]; rw [← cs, z.insertNth_apply_succAbove, z.insertNth_apply_succAbove]
  rwa [bt] at bd
 refine gu ae (fg (ka volume W fun cd => ?_))
 have bv : finrank ℝ W < k' + 1 := b2 (finrank_span_le_card _)
   (b2 (by
    have cR : (Finset.univ.image w).card ≤ (Finset.univ : Finset (Fin m)).card :=
     Finset.card_image_le
    simpa [Set.toFinset_range] using cR) (by simpa using o))
 rw [cd, finrank_top, iU] at bv; exact lt_irrefl _ bv
private lemma k9 (k : ℕ) :
  ∀ᵐ g ∂(Measure.pi fun _ : Fin k => aZ k), LinearIndependent ℝ g := by
 have ae : ∀ (m : ℕ) (w : m ≤ k), ∀ᵐ g ∂(Measure.pi fun _ : Fin k => aZ k),
    LinearIndependent ℝ (fun i : Fin m => g ⟨i.1, bj i.2 w⟩) := by
  intro m; induction m with
  | zero => intro _; exact au fun _ => linearIndependent_empty_type
  | succ m ih =>
   intro w; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
   filter_upwards [ih (Nat.le_of_lt w), lB w] with g hg1 z
   refine gP.mpr fun c hc => ?_
   rw [Fin.sum_univ_castSucc] at hc; by_cases o : c (last m) = 0
   · simp only [o, d3, di] at hc
     exact fun i => Fin.lastCases o (fun i' => gP.mp hg1 (fun r => c r.castSucc) hc i') i
   · exfalso; refine z (by
      rw [k3]
      refine ⟨fun i => -(c (last m))⁻¹ * c i.castSucc, ?_⟩
      have bd := a4 ((c (last m))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hc)
      simp only [c7, bV o, dr, smul_neg, Finset.smul_sum] at bd
      rw [show g ⟨m, w⟩ = _ from bd, ← Finset.sum_neg_distrib]
      exact aQ rfl fun i _ => by simp [neg_mul])
 simpa using ae k le_rfl
private lemma lF (k : ℕ) :
  Ms (fun q : (Fin k → aa k) × (aa k × aa k) => (bx q.1 q.2.1, bx q.1 q.2.2)) := by
 have h1 : Ms (fun q : (Fin k → aa k) × (aa k × aa k) => bx q.1 q.2.1) :=
  (bG k).measurable.comp (measurable_of_coordinates fun j => g8 ((kx j).comp cq) (cq.comp cL))
 have h2 : Ms (fun q : (Fin k → aa k) × (aa k × aa k) => bx q.1 q.2.2) :=
  (bG k).measurable.comp (measurable_of_coordinates fun j => g8 ((kx j).comp cq) (cL.comp cL))
 exact h1.prodMk h2
private noncomputable def hO {k : ℕ} {v : Fin k → aa k}
  (hv : Orthonormal ℝ v) : OrthonormalBasis (Fin k) ℝ (aa k) :=
 let b := (hv.comp _ Subtype.val_injective).exists_orthonormalBasis_extension_of_card_eq
  (ι := Fin k) (s := univ) (by simp)
 OrthonormalBasis.mk hv (by
  have o : ⇑b.choose = v := funext fun i => b.choose_spec i (Set.mem_univ i)
  rw [← o]; exact b.choose.toBasis.span_eq.ge)
private lemma j3 {d : ℕ} (hd : 1 ≤ d)
  {ν : Measure (aa (d + 1) × aa (d + 1))} (c0 : IsProbabilityMeasure ν)
  (b0 : ∀ᵐ p ∂ν, p ∈ a3 d)
  (ae : ∀ Q : aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1), Measure.map (fun p => (Q p.1, Q p.2)) ν = ν)
  {E : Set (aa (d + 1) × aa (d + 1))} (cd : Mz E) :
  ν E = (Measure.pi fun _ : Fin (d + 1) => aZ (d + 1))
   {g | (bx g (ab 0), bx g (ab ⟨1, by omega⟩)) ∈ E} := by
 have := dC (d + 1); have := c0
 let o : Measure (Fin (d + 1) → aa (d + 1)) := Measure.pi fun _ => aZ (d + 1)
 have : IsProbabilityMeasure o := by infer_instance
 have w := lF (d + 1); have bd : ν E = ∫⁻ g, ν {p | (bx g p.1, bx g p.2) ∈ E} ∂o := by
  have d2 : ∀ᵐ g ∂o, ν {p | (bx g p.1, bx g p.2) ∈ E} = ν E := by
   filter_upwards [k9 (d + 1)] with g c2
   let b : OrthonormalBasis (Fin (d + 1)) ℝ (aa (d + 1)) :=
    hO (InnerProductSpace.gramSchmidtNormed_orthonormal c2)
   let Qg : aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1) := b.repr; have eu : ∀ x, bx g x = Qg x := fun x => by
    ext j; change inner ℝ (gramSchmidtNormed ℝ g j) x = (b.repr x) j
    rw [b.repr_apply_apply]; simp [b, hO]
   simp_rw [eu]
   have c1 : Ms (fun p : aa (d + 1) × aa (d + 1) => (Qg p.1, Qg p.2)) :=
    (Qg.continuous.comp aB).measurable.prodMk (Qg.continuous.comp aU).measurable
   conv_rhs => rw [← ae Qg, cW c1 cd]
   rfl
  rw [eZ d2, dV, iy, aX]
 have z : Mz {q : (Fin (d + 1) → aa (d + 1)) × (aa (d + 1) × aa (d + 1)) |
  (bx q.1 q.2.1, bx q.1 q.2.2) ∈ E} := w cd
 have eE := Measure.prod_apply (μ := o) (ν := ν) z
 have dt := Measure.prod_apply_symm (μ := o) (ν := ν) z
 refine bd.trans (eE.symm.trans (dt.trans ?_))
 have e01_ne : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := dv (by simp)
 have bt : ∀ᵐ p ∂ν, o {g | (bx g p.1, bx g p.2) ∈ E} =
   o {g | (bx g (ab 0), bx g (ab ⟨1, by omega⟩)) ∈ E} := by
  filter_upwards [b0] with p ⟨h1, h2, h12⟩
  obtain ⟨Q, d1, dl⟩ := gc (aS 0)
   (aS (⟨1, by omega⟩ : Fin (d + 1)))
   (by rw [dm, if_neg e01_ne]) h1 h2 h12
  have cR : MeasurePreserving (fun g : Fin (d + 1) → aa (d + 1) => fun i => Q (g i)) o o :=
   measurePreserving_pi _ _ fun _ => ⟨Q.continuous.measurable, gd Q⟩
  have c3 : Mz {g : Fin (d + 1) → aa (d + 1) |
    (bx g p.1, bx g p.2) ∈ E} :=
   (w.comp (b3.prodMk aK)) cd
  conv_lhs => rw [← cR.map_eq]
  rw [cW cR.measurable c3]
  have cs : (fun g : Fin (d + 1) → aa (d + 1) => fun r => Q (g r)) ⁻¹'
    {g | (bx g p.1, bx g p.2) ∈ E} =
    {g | (bx g (ab 0), bx g (ab ⟨1, by omega⟩)) ∈ E} := by
   ext g
   have bv : ∀ x, bx (fun r : Fin (d + 1) => Q (g r)) (Q x) = bx g x :=
    fun x => by ext j; simp [bx, lM Q g j]
   change (bx (fun r : Fin (d + 1) => Q (g r)) p.1, bx (fun r : Fin (d + 1) => Q (g r)) p.2) ∈ E ↔ _
   rw [← d1, ← dl, bv, bv]; rfl
  rw [cs]
 refine (eZ bt).trans ?_
 rw [dV, iy, aX]
private lemma gm {d : ℕ} (hd : 1 ≤ d) :
  ∀ᵐ p ∂aC d, p ∈ a3 d := by
 have := dC (d + 1)
 refine (ae_map_iff (p := fun y => y ∈ a3 d) ef.aemeasurable (fl d)).mpr ?_
 have bd : Mz {p : aa (d + 1) × aa (d + 1) |
   p.1 ≠ 0 ∧ p.2 - inner ℝ (‖p.1‖⁻¹ • p.1) p.2 • (‖p.1‖⁻¹ • p.1) ≠ 0} :=
  (cq (measurableSet_singleton 0)).compl.inter
   ((cL.sub ((g8 ((bf.comp aB).measurable.inv.smul cq) cL).smul
    ((bf.comp aB).measurable.inv.smul cq)))
    (measurableSet_singleton 0)).compl
 have o : ∀ᵐ p ∂(aZ (d + 1)).prod (aZ (d + 1)),
   p.1 ≠ 0 ∧ p.2 - inner ℝ (‖p.1‖⁻¹ • p.1) p.2 • (‖p.1‖⁻¹ • p.1) ≠ 0 := by
  rw [iV bd]; have h0 : ∀ᵐ x ∂aZ (d + 1), x ≠ 0 := by
   rw [er]
   have ae : volume ({(0 : aa (d + 1))} : Set (aa (d + 1))) = 0 :=
    ka volume (⊥ : Submodule ℝ (aa (d + 1))) (by
     intro h; have := (bot_ne_top : (⊥ : Submodule ℝ (aa (d + 1))) ≠ ⊤) h; exact this)
   simpa using fg ae
  filter_upwards [h0] with x hx
  let u := ‖x‖⁻¹ • x; rw [er]
  refine gu (fun y hy => ?_)
   (fg
    (ka volume (span ℝ {u}) fun r => by
     have bt : finrank ℝ (span ℝ ({u} : Set (aa (d + 1)))) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({u} : Set (aa (d + 1)))
     rw [r, finrank_top, iU] at bt; omega))
  simp only [kO, not_and_or, not_not] at hy
  exact gb.mpr ⟨inner ℝ u y, (eQ.mp (hy.resolve_left hx)).symm⟩
 filter_upwards [o] with ⟨x, y⟩ ⟨hx, hw⟩
 have w : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
 have z : ‖‖y - inner ℝ (‖x‖⁻¹ • x) y • (‖x‖⁻¹ • x)‖⁻¹ •
   (y - inner ℝ (‖x‖⁻¹ • x) y • (‖x‖⁻¹ • x))‖ = 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
 exact ⟨w, z, by
  simp [cu, inner_smul_right, inner_sub_right, w]⟩
private lemma fm {d : ℕ} (hd : 1 ≤ d) (φ : ℝ) :
  Measure.map (aP φ) (aC d) = aC d := by
 let k := d + 1; have := dC k; have := d8 d
 have w : ∀ Q : aa k ≃ₗᵢ[ℝ] aa k, Measure.map (fun p => (Q p.1, Q p.2)) (aC d) = aC d := fun Q => by
  have bv : Ms (fun p : aa k × aa k => (Q p.1, Q p.2)) :=
   Q.continuous.measurable.prodMap Q.continuous.measurable
  rw [aC, cY bv ef]
  have z : ((fun p : aa k × aa k => (Q p.1, Q p.2)) ∘ cu) =
    (cu ∘ fun p : aa k × aa k => (Q p.1, Q p.2)) :=
   funext fun ⟨x, y⟩ => by
    have h1 : Q (‖x‖⁻¹ • x) = ‖Q x‖⁻¹ • Q x := by rw [bh, Q.norm_map]
    have h2 : Q (y - inner ℝ (‖x‖⁻¹ • x) y • (‖x‖⁻¹ • x)) =
      Q y - inner ℝ (‖Q x‖⁻¹ • Q x) (Q y) • (‖Q x‖⁻¹ • Q x) := by
     rw [d6, bh, ← h1, Q.inner_map_map]
    dsimp only [Function.comp_apply, cu]; rw [h1, ← h2, bh, Q.norm_map, Q.norm_map]
  have cs : Measure.map (fun p : aa k × aa k => (Q p.1, Q p.2))
    ((aZ k).prod (aZ k)) = (aZ k).prod (aZ k) :=
   ((⟨Q.continuous.measurable, gd Q⟩ : MeasurePreserving Q (aZ k) (aZ k)).prod
    ⟨Q.continuous.measurable, gd Q⟩).map_eq
  rw [z, ← cY ef bv, cs]
 have bd : ∀ᵐ p ∂aC d, p ∈ a3 d := gm hd
 have cd : Ct (aP (k := k) φ) := ((aB.const_smul (cos φ)).add (aU.const_smul (sin φ))).prodMk
   ((aB.const_smul (-(sin φ))).add (aU.const_smul (cos φ)))
 have o : Ms (aP (k := k) φ) := cd.measurable; let r := Measure.map (aP φ) (aC d)
 have b0 : IsProbabilityMeasure r := (jU o.aemeasurable).2 (d8 d); have bt : ∀ᵐ p ∂r, p ∈ a3 d := by
  exact (ae_map_iff (p := fun y => y ∈ a3 d) o.aemeasurable (fl d)).mpr (by
  filter_upwards [bd] with ⟨u, v⟩ ⟨hu, hv, huv⟩
  have cR : inner ℝ v u = 0 := by rw [a5, huv]
  have h1 : ‖cos φ • u + sin φ • v‖ ^ 2 = 1 := by
   rw [← am]; simp only [bR, a7, aN, ar, bk, am u, am v, hu, hv, huv, cR]
   linear_combination cX φ
  have h2 : ‖-(sin φ) • u + cos φ • v‖ ^ 2 = 1 := by
   rw [← am]; simp only [bR, a7, aN, ar, bk, am u, am v, hu, hv, huv, cR]
   linear_combination cX φ
  refine ⟨show ‖cos φ • u + sin φ • v‖ = 1 by
    nlinarith [aH (cos φ • u + sin φ • v)],
   show ‖-(sin φ) • u + cos φ • v‖ = 1 by
    nlinarith [aH (-(sin φ) • u + cos φ • v)], ?_⟩
  simp only [aP, bR, a7, aN, ar, bk, am u, am v, hu, hv, huv, cR]
  ring)
 have ae : ∀ Q : aa k ≃ₗᵢ[ℝ] aa k, Measure.map (fun p => (Q p.1, Q p.2)) r = r := fun Q => by
  have bv : Ms (fun p : aa k × aa k => (Q p.1, Q p.2)) :=
   Q.continuous.measurable.prodMap Q.continuous.measurable
  have z : ((fun p : aa k × aa k => (Q p.1, Q p.2)) ∘ aP φ) =
    (aP φ ∘ fun p : aa k × aa k => (Q p.1, Q p.2)) := by
   ext ⟨u, v⟩ : 1; simp [aP, map_add, map_smul]
  rw [cY bv o, z, ← cY o bv, w Q]
 ext E hEm; rw [j3 hd b0 bt ae hEm, j3 hd inferInstance bd w hEm]
private lemma smoothed_crofton {d : ℕ} (hd : 3 ≤ d) {f : aa (d + 1) → ℝ}
  (hf : ContDiff ℝ 1 f) {ε : ℝ} (fk : 0 < ε) :
  du f ε = (ad (d - 1) / (4 * ε)) * ∫ p, (∫ φ in 0..(2 * π),
    if |f (cos φ • p.1 + sin φ • p.2)| < ε then
     |fderiv ℝ f (cos φ • p.1 + sin φ • p.2) (-(sin φ) • p.1 + cos φ • p.2)|
    else 0) ∂aC d := by
 have := d8 d
 let K : aa (d + 1) × aa (d + 1) → ℝ := fun p => if |f p.1| < ε then |fderiv ℝ f p.1 p.2| else 0
 have cR : Ms K := cZ (ca (bl.comp (hf.continuous.comp aB)) al).measurableSet
   (bl.comp (kr ((hf.continuous_fderiv a1).comp aB) aU)).measurable
   aK
 obtain ⟨Mg, gs⟩ := (dw (0 : aa (d + 1)) 1).exists_bound_of_continuousOn
  (hf.continuous_fderiv a1).continuousOn
 have c1 : ∀ p ∈ a3 d, |K p| ≤ max Mg 0 := fun p ⟨h1, h2, _⟩ => by
  simp only [K]; split_ifs
  · rw [abs_abs]
    calc |fderiv ℝ f p.1 p.2| ≤ ‖fderiv ℝ f p.1‖ * ‖p.2‖ :=
          ContinuousLinearMap.le_opNorm (fderiv ℝ f p.1) p.2
     _ ≤ max Mg 0 := by rw [h2, aX]; exact (gs p.1 (by simp [h1])).trans (bB _ _)
  · simp
 have z : Ms (fun q : ℝ × (aa (d + 1) × aa (d + 1)) => K (aP q.1 q.2)) :=
  cR.comp (((bJ.comp aB).smul (aB.comp aU)
   |>.add ((bF.comp aB).smul (aU.comp aU))).prodMk
   ((bF.neg.comp aB).smul (aB.comp aU)
    |>.add ((bJ.comp aB).smul (aU.comp aU)))).measurable
 have ae : (∫ p, (∫ φ in 0..(2 * π), K (aP φ p)) ∂aC d) = 2 * π * ∫ p, K p ∂aC d := by
  have hnn : ∀ φ p, 0 ≤ K (aP φ p) := fun φ p => by
   simp only [K]; split_ifs <;> positivity
  have c2 : (0 : ℝ) ≤ 2 * π := by positivity
  simp_rw [cU c2]
  have d2 : ∀ p, AEStronglyMeasurable (fun φ => K (aP φ p))
    (volume.restrict (Ioc 0 (2 * π))) := fun p =>
   (z.comp (b3.prodMk aK)).aestronglyMeasurable
  have d1 : (∫ p, (∫ φ in Ioc 0 (2 * π), K (aP φ p)) ∂aC d) = (∫⁻ p, ∫⁻ φ in Ioc 0 (2 * π),
     ofReal (K (aP φ p)) ∂volume ∂aC d).toReal := by
   rw [cH (au fun p => dx fun φ => hnn φ p)
    (z.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)]
   congr 1
   refine eZ ?_
   have c0 : ∀ᵐ p ∂aC d, ∀ φ, K (aP φ p) ≤ max Mg 0 := by
    have bd : Mz (a3 d) := fl d; have h0 : aC d (a3 d)ᶜ = 0 := by
     obtain ⟨Q, hQ⟩ : ∃ Q : aa (d + 1) → (aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1)),
       ∀ u ∈ sD d, Q u (ab 0) = u := by
      classical
      refine ⟨fun u => if hu : ‖u‖ = 1 then (cy (aS 0) hu).choose
       else LinearIsometryEquiv.refl ℝ _, fun u hu => ?_⟩
      have h1 : ‖u‖ = 1 := by simpa [sD, sphere] using hu
      simp only [dif_pos h1]
      exact (cy (aS 0) h1).choose_spec
     have f2 := g6 (d := d) (by omega)
      (H := (a3 d)ᶜ.indicator (fun _ => (1 : En)))
      (aK.indicator bd.compl) Q hQ
     rw [← iZ bd.compl]; exact f2.trans (by
     have hz : ∀ u ∈ sD d, (∫⁻ w in mS (0 : aa d) 1,
       (a3 d)ᶜ.indicator (fun _ => (1 : En)) (u, Q u (ac 0 w))
       ∂rH (d - 1)) = 0 := fun u hu => by
      have e1 : ∀ w ∈ mS (0 : aa d) 1,
        (a3 d)ᶜ.indicator (fun _ => (1 : En)) (u, Q u (ac 0 w)) = 0 :=
       fun w hw => b6 (not_not.mpr (by
        have c3 : ‖u‖ = 1 := by simpa [sD, sphere] using hu
        have ha : ‖w‖ = 1 := by simpa using hw
        have gn : ‖ac 0 w‖ = 1 := by
         have := co 0 w; rw [ha] at this; nlinarith [aH (ac 0 w)]
        refine ⟨c3, by rw [(Q u).norm_map, gn], ?_⟩
        rw [← (Q u).symm.inner_map_map, (Q u).symm_apply_apply, show (Q u).symm u = ab 0 from
          (Q u).injective (by rw [(Q u).apply_symm_apply, hQ u hu]),
         bI, ch])) _
      simp [setLIntegral_congr_fun aq e1]
     rw [bn (μ := rH d) (s := sD d) aq hz, fJ, bD])
    filter_upwards [show ∀ᵐ p ∂aC d, p ∈ a3 d from by
     rwa [er]] with ⟨u, v⟩ ⟨hu, hv, huv⟩ φ
    have hr : aP φ (u, v) ∈ a3 d := by
     have dl : inner ℝ v u = 0 := by rw [a5, huv]
     have h1 : ‖cos φ • u + sin φ • v‖ ^ 2 = 1 := by
      rw [← am]; simp only [bR, a7, aN, ar, bk, am u, am v, hu, hv, huv, dl]
      linear_combination cX φ
     have h2 : ‖-(sin φ) • u + cos φ • v‖ ^ 2 = 1 := by
      rw [← am]; simp only [bR, a7, aN, ar, bk, am u, am v, hu, hv, huv, dl]
      linear_combination cX φ
     have hb : 0 ≤ ‖cos φ • u + sin φ • v‖ := aH _; have g1 : 0 ≤ ‖-(sin φ) • u + cos φ • v‖ := aH _
     have e0 : ‖cos φ • u + sin φ • v‖ = 1 := by
      rw [← cF hb, h1, sqrt_one]
     have fp : ‖-(sin φ) • u + cos φ • v‖ = 1 := by
      rw [← cF g1, h2, sqrt_one]
     refine ⟨e0, fp, ?_⟩
     simp only [aP, bR, a7, aN, ar, bk, am u, am v, hu, hv, huv, dl]; ring
    exact (le_abs_self _).trans (c1 _ hr)
   filter_upwards [c0] with p hp
   rw [cH (au fun φ => hnn φ p) (d2 p), ENNReal.ofReal_toReal]
   have fc : (∫⁻ φ in Ioc 0 (2 * π), ofReal (K (aP φ p))) < ⊤ := b2 (fI fun φ => dk (hp φ))
     (by rw [gq]
         exact eh b7 (by rw [iq]; exact b7))
   exact fc.ne
  rw [d1, lintegral_lintegral_swap
   (show AEMeasurable (fun q : (Am d × Am d) × ℝ => ofReal (K (aP q.2 q.1)))
     ((aC d).prod (volume.restrict (Ioc 0 (2 * π)))) from
    ((bb.comp z).comp measurable_swap).aemeasurable)]
  have eF : ∀ φ : ℝ, (∫⁻ p, ofReal (K (aP φ p)) ∂aC d) = ∫⁻ p, ofReal (K p) ∂aC d := fun φ => by
   have e2 : Ct (aP (k := d + 1) φ) := ((aB.const_smul (cos φ)).add (aU.const_smul (sin φ))).prodMk
     ((aB.const_smul (-(sin φ))).add (aU.const_smul (cos φ)))
   have f4 : Ms (aP (k := d + 1) φ) := e2.measurable
   rw [← dy (f := fun p => ofReal (K p)) (bb.comp cR) f4, fm (by omega) φ]
  simp_rw [eF, gq, iq, cv, kC, eg c2, aO _ (2 * π)]; congr 1
  rw [cH (au fun p => by
   simp only [K]; split_ifs <;> positivity) cR.aestronglyMeasurable]
 change du f ε = (ad (d - 1) / (4 * ε)) * ∫ p, (∫ φ in 0..(2 * π), K (aP φ p)) ∂aC d; rw [ae]
 classical
 let Q : aa (d + 1) → (aa (d + 1) ≃ₗᵢ[ℝ] aa (d + 1)) := fun u => if hu : ‖u‖ = 1 then
   (cy (aS 0) hu).choose
  else LinearIsometryEquiv.refl ℝ _
 have hQ : ∀ u ∈ sD d, Q u (ab 0) = u := fun u hu => by
  have h1 : ‖u‖ = 1 := by simpa [sD, sphere] using hu
  simp only [Q, dif_pos h1]
  exact (cy (aS 0) h1).choose_spec
 rw [gi (by omega) cR ⟨max Mg 0, c1⟩ Q hQ]
 have b0 : ∀ u ∈ sD d, (∫ w in mS (0 : aa d) 1, K (u, Q u (ac 0 w)) ∂rH (d - 1)) =
   (ad d / π) * (if |f u| < ε then ‖aL f u‖ else 0) := fun u hu => by
  have c3 : ‖u‖ = 1 := by simpa [sD, sphere] using hu
  by_cases eE : |f u| < ε
  · simp only [K, eE, ↓reduceIte]
    let g0 : aa d := as ((Q u).symm (aL f u)); have o : ((Q u).symm (aL f u)) 0 = 0 := by
     rw [← bI, ← (Q u).inner_map_map, hQ u hu, (Q u).apply_symm_apply, ja f c3]
    have r : ‖g0‖ = ‖aL f u‖ := by
     have hsq := co (((Q u).symm (aL f u)) 0) g0; rw [b8, (Q u).symm.norm_map, o] at hsq
     nlinarith [aH g0, aH (aL f u)]
    have gp : ∀ w ∈ mS (0 : aa d) 1,
      |fderiv ℝ f u (Q u (ac 0 w))| = |inner ℝ g0 w| := fun w _ => by
     have g2 : inner ℝ u (Q u (ac 0 w)) = 0 := by
      rw [← (Q u).symm.inner_map_map, (Q u).symm_apply_apply]
      have f3 : (Q u).symm u = ab 0 := (Q u).injective (by rw [(Q u).apply_symm_apply, hQ u hu])
      rw [f3, bI, ch]
     rw [← gW f g2, ← (Q u).symm.inner_map_map, (Q u).symm_apply_apply, ← b8 ((Q u).symm (aL f u)),
      o, fL, ff, dM]
    rw [a0 aq gp]; by_cases cs : ‖g0‖ = 0
    · have h0 : g0 = 0 := gJ.mp cs; simp [h0, ← r]
    · have he : 0 < ‖g0‖ := lt_of_le_of_ne (aH _) (Ne.symm cs); let e : aa d := ‖g0‖⁻¹ • g0
      have fn : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ cs]
      have hsc : ∀ w : aa d, |inner ℝ g0 w| = ‖g0‖ * |inner ℝ e w| := fun w => by
       have : g0 = ‖g0‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ cs]
       conv_lhs => rw [this]
       rw [aN, bk, aF, ax he]
      simp_rw [hsc, aG, lo hd fn, r, aO]
  · simp [K, eE]
 have bv := a0 (μ := rH d) (s := sD d) aq b0; rw [bv, aG]; unfold du
 have hsd : ad d ≠ 0 := (aI d).ne'; have eu : ad (d - 1) ≠ 0 := (aI (d - 1)).ne'
 field_simp [hsd, eu, pi_pos.ne', fk.ne']; ring
private lemma l3 {g g' : ℝ → ℝ} {a b o η : ℝ} (cR : a ≤ b) (fn : 0 < o) (e1 : 0 < η)
  (c0 : ∀ x, Hd g (g' x) x) (w : Ct g')
  (eE : ∀ x ∈ Ioo a b, g' x ≠ 0) :
  (∫ x in a..b, if |g x| < o then |g' x| else 0) ≤ 2 * (o + π * η) := by
 let ψ : ℝ → ℝ := fun t => (1 + (max (|t| - o) 0 / η) ^ 2)⁻¹
 have ae : Ct ψ := Continuous.inv₀ (by fun_prop) fun _ => by positivity
 have c2 : ∀ t, 0 ≤ ψ t := fun _ => by dsimp only [ψ]; positivity
 let Φ : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, ψ t; have b0 : ∀ y, |Φ y| ≤ o + π * η := fun y => by
  have bv : ∀ u : ℝ, 0 ≤ u → 0 ≤ Φ u ∧ Φ u ≤ o + π * η := fun u hu => by
   refine ⟨intervalIntegral.integral_nonneg hu fun t _ => c2 t, ?_⟩
   have cd : ∀ r, 0 ≤ r → r ≤ o → Φ r ≤ o := fun r hr gp => by
    refine (k8 hr (ae.intervalIntegrable _ _) ke
     fun t _ => inv_le_one_of_one_le₀ (by linarith [aj (max (|t| - o) 0 / η)])).trans ?_
    rw [jV, aw, aX, cv]; exact gp
   rcases le_or_gt u o with hue | hue
   · linarith [cd u hu hue, bE pi_pos e1]
   · rw [show Φ u = Φ o + ∫ t in o..u, ψ t from (iI
      (ae.intervalIntegrable _ _) (ae.intervalIntegrable _ _)).symm]
     have f4 : ∀ t, Hd (fun s => η * arctan ((s - o) / η))
       ((1 + ((t - o) / η) ^ 2)⁻¹) t := fun t => by
      have h1 := ((ii ((t - o) / η)).comp t (((be t).sub_const o).div_const η)).const_mul η
      exact h1.congr_deriv (by field_simp [e1.ne'])
     have gn : (∫ t in o..u, ψ t) = η * arctan ((u - o) / η) := by
      have gs : ∫ t in o..u, ψ t = ∫ t in o..u, (1 + ((t - o) / η) ^ 2)⁻¹ := d9 fun t ht => by
        have hte : o ≤ t := (dW hue.le ▸ ht).1
        simp only [ψ, aJ (by linarith : 0 ≤ t), eo (by linarith : 0 ≤ t - o)]
      rw [gs, f1 (fun t _ => f4 t)
       ((Continuous.inv₀ (by fun_prop) fun _ => by positivity).intervalIntegrable _ _)]
      simp [arctan_zero]
     have dl := arctan_lt_pi_div_two ((u - o) / η); nlinarith [cd o fn.le le_rfl, pi_pos]
  rcases le_total 0 y with hy | hy
  · rw [aJ (bv y hy).1]; exact (bv y hy).2
  · have e2 : Φ y = -Φ (-y) := by
     have h := intervalIntegral.integral_comp_neg ψ (a := 0) (b := -y)
     simp only [neg_zero, neg_neg, show ∀ x, ψ (-x) = ψ x from fun x => by simp [ψ, abs_neg]] at h
     dsimp only [Φ]; rw [h, intervalIntegral.integral_symm]
    rw [e2, abs_neg, aJ (bv (-y) (by linarith)).1]; exact (bv (-y) (by linarith)).2
 have d1 : (∀ x ∈ Icc a b, 0 ≤ g' x) ∨ (∀ x ∈ Icc a b, g' x ≤ 0) := by
  have fc : (∀ x ∈ Ioo a b, 0 ≤ g' x) ∨ (∀ x ∈ Ioo a b, g' x ≤ 0) := by
   by_cases eF : ∃ x ∈ Ioo a b, 0 < g' x
   · refine inl fun y hy => le_of_not_gt fun e0 => ?_
     obtain ⟨x, hx, d2⟩ := eF; rcases lt_trichotomy x y with hxy | rfl | hyx
     · obtain ⟨z, hz, c3⟩ := intermediate_value_Icc' hxy.le w.continuousOn
        (show (0 : ℝ) ∈ Icc (g' y) (g' x) from ⟨e0.le, d2.le⟩)
       exact eE z ⟨bj hx.1 hz.1, b2 hz.2 hy.2⟩ c3
     · linarith
     · obtain ⟨z, hz, c3⟩ := intermediate_value_Icc hyx.le w.continuousOn
        (show (0 : ℝ) ∈ Icc (g' y) (g' x) from ⟨e0.le, d2.le⟩)
       exact eE z ⟨bj hy.1 hz.1, b2 hz.2 hx.2⟩ c3
   · exact inr fun y hy => le_of_not_gt fun fp => eF ⟨y, hy, fp⟩
  rcases eq_or_lt_of_le cR with rfl | dl
  · simp only [Icc_self, kS, forall_eq]; exact le_total 0 (g' a)
  · have dt : closure (Ioo a b) = Icc a b := closure_Ioo dl.ne
    refine fc.imp (fun h x hx => ?_) (fun h x hx => ?_)
    · exact (isClosed_le al w).closure_subset_iff.mpr h (dt.symm ▸ hx)
    · exact (isClosed_le w al).closure_subset_iff.mpr h (dt.symm ▸ hx)
 have c1 : (∫ x in a..b, ψ (g x) * g' x) = Φ (g b) - Φ (g a) := f1
   (fun x _ => ((intervalIntegral.integral_hasDerivAt_right (ae.intervalIntegrable _ _)
    (ae.stronglyMeasurableAtFilter _ _) ae.continuousAt).comp x (c0 x)))
   (Continuous.intervalIntegrable ((ae.comp (fh.mpr fun x => (c0 x).continuousAt)).mul w) _ _)
 have f3 : IntervalIntegrable (fun x => if |g x| < o then |g' x| else 0) volume a b := by
  have fk : Ct g := fh.mpr fun x => (c0 x).continuousAt
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le cR).mpr
   (w.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.mono'
    (cZ (ca (bl.comp fk) al).measurableSet w.abs.measurable aK).aestronglyMeasurable
    (au fun x => by split_ifs <;> simp))
 have f2 : (∫ x in a..b, if |g x| < o then |g' x| else 0) ≤ ∫ x in a..b, ψ (g x) * |g' x| :=
  k8 cR f3
   (Continuous.intervalIntegrable ((ae.comp (fh.mpr fun x => (c0 x).continuousAt)).mul w.abs) _ _)
   fun x _ => by
    split_ifs with h
    · have h1 : ψ (g x) = 1 := by simp [ψ, max_eq_right (by linarith : |g x| - o ≤ 0)]
      rw [h1, b4]
    · exact aW (c2 _) (ay _)
 refine f2.trans ?_
 rcases d1 with hp | hn
 · rw [d9 fun x hx => by
    rw [aJ (hp x (dW cR ▸ hx))], c1]
   linarith [(cx.mp (b0 (g b))).2, (cx.mp (b0 (g a))).1]
 · have eu : (∫ x in a..b, ψ (g x) * |g' x|) = -(∫ x in a..b, ψ (g x) * g' x) := by
    rw [← j2]; exact d9 fun x hx => by
     rw [abs_of_nonpos (hn x (dW cR ▸ hx)), mul_neg]
   rw [eu, c1]; linarith [(cx.mp (b0 (g a))).2, (cx.mp (b0 (g b))).1]
private lemma lG {f : ℝ → ℝ} {a b C : ℝ} (cs : a ≤ b) (_ : 0 ≤ C)
  (ae : ∀ u v, IntervalIntegrable f volume u v) (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo a b)
  (o : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Ioo u v, x ∉ S) → (∫ x in u..v, f x) ≤ C) :
  (∫ x in a..b, f x) ≤ ((S.card + 1 : ℕ) : ℝ) * C := by
 induction hn : S.card generalizing S a with
 | zero =>
  obtain rfl := Finset.card_eq_zero.mp hn
  simpa using o a b le_rfl cs le_rfl fun _ _ => Finset.notMem_empty _
 | succ k ih =>
  have z : S.Nonempty := Finset.card_pos.mp (by omega); let m := S.min' z
  have bd : m ∈ S := Finset.min'_mem S z; have r : m ∈ Ioo a b := hS m bd
  have h1 : (∫ x in a..m, f x) ≤ C := o a m le_rfl r.1.le r.2.le fun x hx w =>
   d7.mpr (Finset.min'_le S x w) hx.2
  have h2 : (∫ x in m..b, f x) ≤ ((k + 1 : ℕ) : ℝ) * C := ih r.2.le (S.erase m)
    (fun s hs => ⟨lt_of_le_of_ne (Finset.min'_le S s (Finset.mem_of_mem_erase hs))
     (Finset.ne_of_mem_erase hs).symm, (hS s (Finset.mem_of_mem_erase hs)).2⟩)
    (fun u v bt b0 bv cd => o u v (r.1.le.trans bt) b0 bv fun x hx w =>
     cd x hx (Finset.mem_erase.mpr ⟨(b2 bt hx.1).ne', w⟩))
    (by rw [Finset.card_erase_of_mem bd, hn]; rfl)
  rw [← iI (ae a m) (ae m b)]; push_cast at h2 ⊢; linarith
private lemma trig_tube_le {d o : ℕ} (_ : 1 ≤ o) (p : Poly d)
  (hp : IsHomogeneous p o) (c3 : ContDiff ℝ ⊤ (eP p))
  {ε : ℝ} (f4 : 0 < ε) (q : aa (d + 1) × aa (d + 1)) :
  (∫ φ in 0..(2 * π), if |eP p (cos φ • q.1 + sin φ • q.2)| < ε then
    |fderiv ℝ (eP p) (cos φ • q.1 + sin φ • q.2) (-(sin φ) • q.1 + cos φ • q.2)|
   else 0) ≤ 4 * ((o : ℝ) + 1) * ε := by
 let g : ℝ → ℝ := fun φ => eP p (cos φ • q.1 + sin φ • q.2)
 let g' : ℝ → ℝ := fun φ => fderiv ℝ (eP p) (cos φ • q.1 + sin φ • q.2)
  (-(sin φ) • q.1 + cos φ • q.2)
 have hh : ∀ φ, Hd g (g' φ) φ := fun φ =>
  ((c3.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt φ
   (((dg φ).smul_const q.1).add ((cg φ).smul_const q.2))
 by_cases c2 : ∀ φ, g' φ = 0
 · change (∫ φ in 0..(2 * π), if |g φ| < ε then |g' φ| else 0) ≤ _
   simp_rw [c2, abs_zero, ite_self]; rw [intervalIntegral.integral_zero]; positivity
 · obtain ⟨ae, c1⟩ : ∃ ae, g' ae ≠ 0 := not_forall.mp c2; let α := ae - π
   let u : aa (d + 1) := cos α • q.1 + sin α • q.2
   let v : aa (d + 1) := -(sin α) • q.1 + cos α • q.2; let z : ℝ → ℝ := fun w => g (w + α)
   let r : ℝ → ℝ := fun w => g' (w + α)
   have fp : ∀ w, cos (w + α) • q.1 + sin (w + α) • q.2 = cos w • u + sin w • v := fun w => by
    ext i; simp [u, v, cos_add, sin_add]; ring
   have b0 : ∀ w, Hd z (r w) w := fun w => by
    simpa only [Function.comp_def, aX] using de w (hh (w + α)) ((hasDerivAt_id' w).add_const α)
   have bd : Ct r := kr (((c3.of_le le_top).continuous_fderiv a1).comp (by fun_prop)) (by fun_prop)
   let L : Fin (d + 1) → Polynomial ℝ := fun i =>
    Polynomial.C (u i) * (1 - Polynomial.X ^ 2) + Polynomial.C (2 * v i) * Polynomial.X
   have hf : ∀ i, (L i).natDegree ≤ 2 := fun i => (Polynomial.natDegree_add_le _ _).trans (max_le
     ((iQ _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))))
     ((iQ _ _).trans (by simp [Polynomial.natDegree_X])))
   let Q : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C L p; have eu : Q.natDegree ≤ 2 * o := by
    dsimp only [Q]; rw [MvPolynomial.eval₂_eq']
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (iQ _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
     (Nat.mul_le_mul_left (m i) (hf i))).trans ?_
    have dl : ∑ i, m i = o := by
     have h := hp (iR.mp hm)
     rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h; simpa using h
    rw [← dX, dl, aO]
   have d2 : ∀ t : ℝ, z (2 * arctan t) = (1 + t ^ 2)⁻¹ ^ o * Q.eval t := fun t => by
    have hd : 0 < 1 + t ^ 2 := by positivity
    have hg : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
     rw [cos_two_mul, cos_arctan, div_pow, bM, sq_sqrt hd.le]; field_simp [hd.ne']; ring
    have gs : sin (2 * arctan t) = (2 * t) / (1 + t ^ 2) := by
     rw [sin_two_mul, sin_arctan, cos_arctan, aR, ← mul_div_mul_comm,
      ← sqrt_mul hd.le, sqrt_mul_self hd.le]; ring
    have eF : cos (2 * arctan t) • u + sin (2 * arctan t) • v =
      (1 + t ^ 2)⁻¹ • ((1 - t ^ 2) • u + (2 * t) • v) := by
     ext i; simp [hg, gs, div_eq_inv_mul]; ring
    have bv : ∀ (c : ℝ) (x : Am d), eP p (c • x) = c ^ o * eP p x := fun c x => by
      simp only [eP, evalPoly, g7, dd, aw, bq, kg, Finset.prod_pow_eq_pow_sum, b1]
      refine aQ rfl fun m hm => ?_
      have dl : ∑ i, m i = o := by
       have h := hp (iR.mp hm)
       rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
       simpa using h
      rw [dl]; ring
    have bv := bv ((1 + t ^ 2)⁻¹) ((1 - t ^ 2) • u + (2 * t) • v)
    change eP p _ = _; rw [fp, eF, bv]; congr 1
    simp only [eP, evalPoly, Q, g7, MvPolynomial.eval₂_eq',
     Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
     Polynomial.eval_prod, Polynomial.eval_pow]
    refine aQ rfl fun m _ => congrArg _ (ic rfl fun i _ => ?_)
    simp [L]; ring
   let R : Polynomial ℝ := (1 + Polynomial.X ^ 2) * derivative Q -
    Polynomial.C (2 * (o : ℝ)) * Polynomial.X * Q
   have d1 : R.natDegree ≤ 2 * o + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · by_cases fc : derivative Q = 0
      · simp [fc]
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h12 : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
         (Polynomial.natDegree_add_le _ _).trans (by simp)
        by_cases hq : Q.natDegree = 0
        · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq
          exact False.elim (fc (by rw [← hc, Polynomial.derivative_C]))
        · have := Polynomial.natDegree_derivative_le (p := Q); omega
    · have gn : (Polynomial.C (2 * (o : ℝ)) * Polynomial.X).natDegree ≤ 1 :=
       (iQ _ _).trans (by simp)
      exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add gn eu)).trans (by omega)
   have cd : ∀ t : ℝ, r (2 * arctan t) * (2 / (1 + t ^ 2)) =
     (1 + t ^ 2)⁻¹ ^ (o + 1) * R.eval t := fun t => by
    have hd : 0 < 1 + t ^ 2 := by positivity
    have hL : Hd (fun s => z (2 * arctan s))
      (r (2 * arctan t) * (2 / (1 + t ^ 2))) t := by
     have h1 := de t (b0 (2 * arctan t)) ((ii t).const_mul 2)
     change Hd (fun s => z (2 * arctan s)) _ t at h1; exact h1.congr_deriv (by ring)
    have g1 : Hd (fun s : ℝ => (1 + s ^ 2)⁻¹ ^ o)
      (-(2 * (o : ℝ) * t) * (1 + t ^ 2)⁻¹ ^ (o + 1)) t := by
     have ha : Hd (fun s : ℝ => 1 + s ^ 2) (2 * t) t := ((iu 2 t).const_add 1).congr_deriv (by simp)
     rcases o with _ | k
     · simpa using jo t (1 : ℝ)
     · have hi : Hd (fun s : ℝ => (1 + s ^ 2)⁻¹)
        (-(2 * t) * (1 + t ^ 2)⁻¹ ^ 2) t :=
        (ha.inv hd.ne').congr_deriv (by field_simp [hd.ne'])
       refine (hi.pow (k + 1)).congr_deriv ?_
       rw [bN]; push_cast; ring
    have hR : Hd (fun s => (1 + s ^ 2)⁻¹ ^ o * Q.eval s)
      ((1 + t ^ 2)⁻¹ ^ (o + 1) * R.eval t) t :=
     (g1.mul (Q.hasDerivAt t)).congr_deriv (by
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
       Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [pow_succ]; field_simp [hd.ne']; ring)
    exact hL.unique (hR.congr_of_eventuallyEq (au d2))
   have gp : R ≠ 0 := fun h0 => c1 (by
    have h1 : ∀ w ∈ Ioo (-π) π, r w = 0 := fun w bt => by
     let t := tan (w / 2); have c0 : 2 * arctan t = w := by
      rw [arctan_tan (by linarith [bt.1]) (by linarith [bt.2])]; ring
     have hv := cd t; rw [c0, h0, Polynomial.eval_zero, bD] at hv
     exact (eR.mp hv).resolve_right (cj zero_lt_two (by positivity)).ne'
    have fk : Tendsto (fun n : ℕ => π - π / ((n : ℝ) + 2))
      atTop (𝓝 π) := by
     simpa using dR.sub (dR.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add dR))
    have hc : r π = 0 := hT (bd.continuousAt.tendsto.comp fk)
     (dR.congr fun n => (h1 _ (by
      have hlt : π / ((n : ℝ) + 2) < π := div_lt_self pi_pos (by linarith [cp (α := ℝ) n])
      have hgt : 0 < π / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩)).symm)
    exact by dsimp only [r, α] at hc; rwa [show π + (ae - π) = ae by ring] at hc)
   let S : Finset ℝ := R.roots.toFinset.image fun t => 2 * arctan t
   have hSc : S.card ≤ 2 * o + 1 := (Finset.card_image_le.trans
    (Multiset.toFinset_card_le _)).trans ((Polynomial.card_roots' R).trans d1)
   have g0 : ∀ s ∈ S, s ∈ Ioo (-π) π := fun s hs => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨by linarith [neg_pi_div_two_lt_arctan t], by linarith [arctan_lt_pi_div_two t]⟩
   have hj : ∀ w ∈ Ioo (-π) π, w ∉ S → r w ≠ 0 := fun w bt hk h0 => hk (by
    let t := tan (w / 2); have c0 : 2 * arctan t = w := by
     rw [arctan_tan (by linarith [bt.1]) (by linarith [bt.2])]; ring
    have hv := cd t; rw [c0, h0, ff] at hv
    have hr0 : R.eval t = 0 := (eR.mp hv.symm).resolve_left (by positivity)
    exact Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr
     ((Polynomial.mem_roots gp).mpr hr0), c0⟩)
   let F1 : ℝ → ℝ := fun w => if |z w| < ε then |r w| else 0
   have e0 : ∀ a b : ℝ, IntervalIntegrable F1 volume a b := fun a b => by
    have f2 : Ct z := fh.mpr fun x => (b0 x).continuousAt
    refine (bd.abs.intervalIntegrable a b).mono_fun'
     (cZ (ca (bl.comp f2) al).measurableSet bd.abs.measurable aK).aestronglyMeasurable
     (au fun x => by dsimp only [F1]; split_ifs <;> simp)
   have e1 : Function.Periodic (fun φ => if |g φ| < ε then |g' φ| else 0) (2 * π) :=
    fun φ => by simp only [g, g', cos_add_two_pi, sin_add_two_pi]
   have dt : (∫ φ in 0..(2 * π), if |g φ| < ε then |g' φ| else 0) = ∫ w in (-π)..Real.pi, F1 w := by
    have h1 := intervalIntegral.integral_comp_add_right
     (fun φ => if |g φ| < ε then |g' φ| else 0) α (a := -π) (b := π)
    dsimp only [F1, z, r]; rw [h1, show π + α = -π + α + 2 * π by ring]
    simpa [add_assoc] using e1.intervalIntegral_add_eq 0 (-π + α)
   change (∫ φ in 0..(2 * π), if |g φ| < ε then |g' φ| else 0) ≤ _; rw [dt]
   refine le_of_forall_pos_le_add fun δ hl => ?_
   let η : ℝ := δ / (4 * ((o : ℝ) + 1) * π); have ho : 0 < η := cj hl (by positivity)
   have eE := lG (by linarith [pi_pos] : -π ≤ π)
    (by positivity : 0 ≤ 2 * (ε + π * η)) e0 S g0 fun a b ha hr hb g2 =>
         l3 hr f4 ho b0 bd fun x hx => hj x ⟨b2 ha hx.1, bj hx.2 hb⟩ (g2 x hx)
   have fn : ((S.card + 1 : ℕ) : ℝ) ≤ 2 * ((o : ℝ) + 1) := by
    have : S.card + 1 ≤ 2 * (o + 1) := by omega
    exact_mod_cast this
   refine eE.trans ((dD fn (by positivity)).trans_eq ?_)
   dsimp only [η]; field_simp [pi_pos.ne']; ring
private lemma smoothed_le_deg {d w : ℕ} (hd : 3 ≤ d) (b0 : 1 ≤ w)
  (p : Poly d) (hp : p.IsHomogeneous w) {ε : ℝ} (bt : 0 < ε) :
  0 ≤ du (eP p) ε ∧ du (eP p) ε ≤ ((w : ℝ) + 1) * ad (d - 1) := by
 have o : ContDiff ℝ ⊤ (eP p) := by
  unfold eP evalPoly
  have bv : (fun x : Am d => MvPolynomial.eval (fun i => x i) p) = fun x : Am d => ∑ s ∈ p.support,
     p.coeff s * ∏ i : Fin (d + 1), (x i) ^ (s i) :=
   funext fun x => g7 _ _
  rw [bv]
  have z : ∀ (s : Fin (d + 1) →₀ ℕ) (t : Finset (Fin (d + 1))),
    ContDiff ℝ ⊤ (fun x : Am d => ∏ i ∈ t, (x i) ^ s i) := by
   intro s t; induction t using Finset.induction_on with
   | empty => simpa using (fK : ContDiff ℝ ⊤ fun _ : Am d => (1 : ℝ))
   | insert a u hau ih =>
    simp_rw [h7 hau]; exact ((dT a).pow (s a)).mul ih
  exact ContDiff.sum fun s _ => fK.mul (z s Finset.univ)
 refine ⟨aW (by positivity) (dx fun x => by split_ifs <;> positivity), ?_⟩
 have cd := trig_tube_le b0 p hp o bt; rw [smoothed_crofton hd (o.of_le le_top) bt]; have := d8 d
 have ae : Integrable (fun q : aa (d + 1) × aa (d + 1) => ∫ φ in 0..(2 * π),
    if |eP p (cos φ • q.1 + sin φ • q.2)| < ε then
     |fderiv ℝ (eP p) (cos φ • q.1 + sin φ • q.2) (-(sin φ) • q.1 + cos φ • q.2)|
    else 0) (aC d) := by
  have cs : Ms (fun r : ℝ × (aa (d + 1) × aa (d + 1)) =>
    if |eP p (cos r.1 • r.2.1 + sin r.1 • r.2.2)| < ε then
     |fderiv ℝ (eP p) (cos r.1 • r.2.1 + sin r.1 • r.2.2) (-(sin r.1) • r.2.1 + cos r.1 • r.2.2)|
    else 0) :=
   cZ (ca (bl.comp (o.continuous.comp
    (((bJ.comp aB).smul (aB.comp aU)).add ((bF.comp aB).smul (aU.comp aU))))) al).measurableSet
    (bl.comp (kr
     (((o.of_le le_top).continuous_fderiv a1).comp
      (((bJ.comp aB).smul (aB.comp aU)).add ((bF.comp aB).smul (aU.comp aU))))
     (((bF.neg.comp aB).smul (aB.comp aU)).add ((bJ.comp aB).smul (aU.comp aU))))).measurable
    aK
  simp_rw [cU (show (0 : ℝ) ≤ 2 * π by positivity)]
  refine e8 (aY (4 * ((w : ℝ) + 1) * ε))
   cs.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
   (au fun q => ?_)
  rw [ai, aJ (dx fun _ => by split_ifs <;> positivity), ← cU (show (0 : ℝ) ≤ 2 * π by positivity)]
  exact cd q
 calc ad (d - 1) / (4 * ε) * ∫ q, _ ∂aC d
       ≤ ad (d - 1) / (4 * ε) * ∫ _, (4 * ((w : ℝ) + 1) * ε) ∂aC d :=
        bP (integral_mono ae (aY _) cd) (bC (aI _).le (by positivity))
  _ = ((w : ℝ) + 1) * ad (d - 1) := by
   simp only [jx, jB, dr]
   field_simp [bt.ne']
/-! ### Section 2. Spherical harmonics, `O(d + 1)` addition kernel, Gegenbauer ODE, regularity -/
private lemma kj {x : ℝ} (hx : |x| < 1) :
  Hd arccos (-(1 / sqrt (1 - x ^ 2))) x := by
 have o := b5.mp hx; have hs : 0 < sin (arccos x) := by
  rw [sin_arccos]; exact bO.mpr (by nlinarith [o.1, o.2])
 exact (HasDerivAt.of_local_left_inverse fy.continuousAt (dg (arccos x)) (neg_ne_zero.mpr hs.ne')
  (Filter.eventually_of_mem (Ioo_mem_nhds o.1 o.2) fun _ hy =>
   cos_arccos hy.1.le hy.2.le)).congr_deriv (by rw [sin_arccos]; ring)
private lemma gI {d : ℕ} (p q : Poly d) (x : Am d) :
 eP (p + q) x = eP p x + eP q x := by simp [eP, evalPoly]
private lemma dz {d : ℕ} (p q : Poly d) (x : Am d) :
 eP (p * q) x = eP p x * eP q x := by simp [eP, evalPoly]
private lemma eS {d : ℕ} (c : ℝ) (x : Am d) :
 eP (MvPolynomial.C c : Poly d) x = c := by simp [eP, evalPoly]
private lemma jJ {d : ℕ} (i : Fin (d + 1)) (x : Am d) :
 eP (MvPolynomial.X i : Poly d) x = x i := by simp [eP, evalPoly]
private lemma dQ {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly d)
  (x : Am d) : eP (∑ i ∈ s, f i) x = ∑ i ∈ s, eP (f i) x := by
 simp [eP, evalPoly]
private lemma br {d : ℕ} {m : WithTop ℕ∞} (p : Poly d) :
  ContDiff ℝ m (eP p) := by
 rw [show eP p = fun x : Am d => ∑ s ∈ p.support, p.coeff s * ∏ i : Fin (d + 1), (x i) ^ (s i) from
   funext fun x => by simp [eP, evalPoly, MvPolynomial.eval_eq']]
 refine ContDiff.sum fun s _ => fK.mul ?_
 have o : ∀ T : Finset (Fin (d + 1)),
   ContDiff ℝ m (fun x : Am d => ∏ i ∈ T, (x i) ^ (s i)) := fun T => by
  refine Finset.induction_on T fK fun a T ha ih => ?_
  simp_rw [h7 ha]; exact ((dT a).pow (s a)).mul ih
 exact o Finset.univ
private lemma jW {d o : ℕ} {p : Poly d}
  (hp : p.IsHomogeneous o) (t : ℝ) (x : Am d) :
  eP p (t • x) = t ^ o * eP p x := by
 simp only [eP, evalPoly, g7, dd, aw, bq, kg, b1]
 refine aQ rfl fun s hs => ?_
 have r : (∑ i : Fin (d + 1), s i) = o := by
  have h := hp (iR.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
  simpa using h
 rw [Finset.prod_pow_eq_pow_sum, r]; ring
private lemma iX {d : ℕ} (p : Poly d) (x v : Am d) (t : ℝ) :
  Hd (fun s : ℝ => eP p (x + s • v))
   (∑ i : Fin (d + 1), v i * eP (pderiv i p) (x + t • v)) t := by
 induction p using kb with
 | C c =>
  have z : (∑ i : Fin (d + 1), v i *
    eP (pderiv i (MvPolynomial.C c : Poly d)) (x + t • v)) = 0 := by
   simp [eP, evalPoly]
  rw [z]; simp_rw [eS]; exact jo t c
 | add p q ihp ihq =>
  simp_rw [gI, dO, gI, f0, fq]; exact ihp.add ihq
 | mul_X p j ihp =>
  have w : Hd (fun s : ℝ => (x + s • v) j) (v j) t := by
   simpa using ((be t).smul_const (v j)).const_add (x j)
  simp_rw [dz, jJ]
  refine (ihp.mul w).congr_deriv ?_
  have o : ∀ i : Fin (d + 1), eP (pderiv i (p * MvPolynomial.X j)) (x + t • v) =
     eP (pderiv i p) (x + t • v) * (x + t • v) j +
      if i = j then eP p (x + t • v) else 0 := fun i => by
   rw [Derivation.leibniz, ko, aw, aw, gI, dz, dz, jJ]; by_cases r : i = j
   · subst r; simp [Pi.single_eq_same, eP, evalPoly]; ring
   · rw [Pi.single_eq_of_ne (Ne.symm r), if_neg r]; simp [eP, evalPoly]; ring
  simp_rw [o, f0, fq]; congr 1
  · rw [dX]; exact aQ rfl fun i _ => by ring
  · simp [mul_comm]
private lemma kk {d : ℕ} (p : Poly d) (x v : Am d) :
  fderiv ℝ (eP p) x v = ∑ i : Fin (d + 1), v i * eP (pderiv i p) x := by
 have hd := ((br (m := 1) p).differentiable a1 x).hasFDerivAt
 have r : Hd (fun s : ℝ => x + s • v) v 0 := by
  simpa using ((be (0 : ℝ)).smul_const v).const_add x
 have o : Hf (eP p) (fderiv ℝ (eP p) x) (x + (0 : ℝ) • v) := by
  simpa using hd
 have h1 : Hd (fun s : ℝ => eP p (x + s • v)) (fderiv ℝ (eP p) x v) 0 := j6 (0 : ℝ) (l := eP p) o r
 have h2 := iX p x v 0; simp only [d3, di] at h2; exact h1.unique h2
private lemma ld {d : ℕ} {p : Poly d}
  (hp : (∑ i, pderiv i (pderiv i p)) = 0)
  (x : Am d) {w : Fin (d + 1) → Am d} (hw : Orthonormal ℝ w) :
  (∑ k : Fin (d + 1), deriv (fun t : ℝ => deriv (fun s : ℝ => eP p (x + s • w k)) t) 0) = 0 := by
 let b : OrthonormalBasis (Fin (d + 1)) ℝ (Am d) := hO hw
 have o : ∀ i j : Fin (d + 1), (∑ k : Fin (d + 1), w k i * w k j) =
   if i = j then 1 else 0 := fun i j => by
  have h := b.repr.inner_map_map (ab i) (ab j); rw [dm] at h; rw [← h, ck]
  refine aQ rfl fun k _ => ?_
  have ae : b k = w k := by simp [b, hO]
  simp [b.repr_apply_apply, ae, eX, mul_comm]
 have r : ∀ k : Fin (d + 1), deriv (fun t : ℝ => deriv (fun s : ℝ => eP p (x + s • w k)) t) 0 =
    ∑ i, ∑ j, w k i * w k j * eP (pderiv j (pderiv i p)) x := fun k => by
  rw [show (fun t : ℝ => deriv (fun s : ℝ => eP p (x + s • w k)) t) =
   fun t => ∑ i, w k i * eP (pderiv i p) (x + t • w k) from funext fun t => (iX p x (w k) t).deriv]
  have z : ∀ i : Fin (d + 1), Hd
    (fun t : ℝ => w k i * eP (pderiv i p) (x + t • w k))
    (w k i * ∑ j, w k j * eP (pderiv j (pderiv i p)) x) 0 := fun i => by
   have h0 := (iX (pderiv i p) x (w k) 0).const_mul (w k i); simpa only [d3, di] using h0
  have hs := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => z i
  rw [(hs.congr_of_eventuallyEq (au fun t => by
   simp [Finset.sum_apply])).deriv]
  exact aQ rfl fun i _ => by
   rw [b1]; exact aQ rfl fun j _ => by ring
 simp_rw [r]; rw [e9]
 calc (∑ i, ∑ k, ∑ j, w k i * w k j *
       eP (pderiv j (pderiv i p)) x)
       = ∑ i, ∑ j, (∑ k, w k i * w k j) * eP (pderiv j (pderiv i p)) x := aQ rfl fun i _ => by
         rw [e9]; exact aQ rfl fun j _ => by rw [dX]
  _ = ∑ i, eP (pderiv i (pderiv i p)) x := by simp [o]
  _ = 0 := by rw [← dQ, hp]; simp [eP, evalPoly]
private noncomputable def az {d : ℕ} (Q : Am d ≃ₗᵢ[ℝ] Am d) (p : Poly d) :
  Poly d :=
 aeval (fun i : Fin (d + 1) => ∑ j : Fin (d + 1), MvPolynomial.C (Q (ab j) i) * MvPolynomial.X j) p
private lemma ib {d : ℕ} (Q : Am d ≃ₗᵢ[ℝ] Am d) (p : Poly d)
  (x : Am d) : eP (az Q p) x = eP p (Q x) := by
 have r : Q x = ∑ j : Fin (d + 1), x j • Q (ab j) := by
  have w : x = ∑ j : Fin (d + 1), x j • ab j := by ext i; simp [aD]
  conv_lhs => rw [w]
  simp [_root_.map_sum, map_smul]
 have o : ∀ i : Fin (d + 1), eP
   (∑ j : Fin (d + 1), MvPolynomial.C (Q (ab j) i) * MvPolynomial.X j) x = Q x i :=
  fun i => by rw [r]; simp [eP, evalPoly, mul_comm]
 induction p using kb with
 | C c => simp [az, eP, evalPoly]
 | add p q ihp ihq =>
  rw [show az Q (p + q) = az Q p + az Q q from dO _ _ _, gI, ihp, ihq, gI]
 | mul_X p i ihp =>
  rw [show az Q (p * MvPolynomial.X i) = az Q p * az Q (MvPolynomial.X i)
   from map_mul _ _ _, dz, ihp, dz, jJ, ← o i]
  simp [az]
private lemma kV {d : ℕ} (Q : Am d ≃ₗᵢ[ℝ] Am d) (j : Fin (d + 1))
  (p : Poly d) : pderiv j (az Q p) = ∑ r : Fin (d + 1), MvPolynomial.C (Q (ab j) r) *
    az Q (pderiv r p) := by
 induction p using kb with
 | C c => simp [az]
 | add p q ihp ihq =>
  rw [show az Q (p + q) = az Q p + az Q q from dO _ _ _, dO, ihp, ihq, ← fq]
  exact aQ rfl fun r _ => by
   dsimp only; unfold az; rw [← f0, ← dO, ← dO]
 | mul_X p i ihp =>
  have z : pderiv j (az Q (MvPolynomial.X i)) = MvPolynomial.C (Q (ab j) i) := by
   simp [az, _root_.map_sum, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [show az Q (p * MvPolynomial.X i) = az Q p * az Q (MvPolynomial.X i) from map_mul _ _ _]
  rw [Derivation.leibniz, ihp, z, aw, aw]
  have o : ∀ r : Fin (d + 1), az Q (pderiv r (p * MvPolynomial.X i)) =
    az Q (pderiv r p) * az Q (MvPolynomial.X i) + if r = i then az Q p else 0 := fun r => by
   rw [Derivation.leibniz, ko, aw, aw, show az Q _ = az Q _ + az Q _ from dO _ _ _,
    show az Q (p * _) = az Q p * az Q _ from map_mul _ _ _,
    show az Q (MvPolynomial.X i * _) = az Q (MvPolynomial.X i) * az Q _ from map_mul _ _ _]
   by_cases w : r = i
   · subst w; rw [Pi.single_eq_same, if_pos rfl, show az Q 1 = 1 from map_one _]; ring
   · rw [Pi.single_eq_of_ne (Ne.symm w), if_neg w, show az Q 0 = 0 from map_zero _]; ring
  simp_rw [o, f0, fq]
  have h1 : (∑ r, MvPolynomial.C (Q (ab j) r) * (az Q (pderiv r p) * az Q (MvPolynomial.X i))) =
    (∑ r, MvPolynomial.C (Q (ab j) r) * az Q (pderiv r p)) * az Q (MvPolynomial.X i) := by
   rw [dX]; exact aQ rfl fun r _ => by ring
  have h2 : (∑ r, MvPolynomial.C (Q (ab j) r) * if r = i then az Q p else 0) =
   az Q p * MvPolynomial.C (Q (ab j) i) := by simp [mul_comm]
  rw [h1, h2]; ring
private lemma j5 {d o : ℕ} (Q : Am d ≃ₗᵢ[ℝ] Am d)
  {p : Poly d} (hp : hD o p) : hD o (az Q p) := by
 refine ⟨?_, ?_⟩
 · have ae : ∀ i : Fin (d + 1), (az Q (MvPolynomial.X i)).IsHomogeneous 1 := fun i => by
    simp only [az, MvPolynomial.aeval_X]
    exact IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X (Q (ab j) i) j
   have bd : az Q p = ∑ s ∈ p.support, az Q (MvPolynomial.monomial s (p.coeff s)) := by
    conv_lhs => rw [p.as_sum]
    exact cD _ _ _
   rw [bd]
   refine IsHomogeneous.sum _ _ _ fun s hs => ?_
   have bt : (∑ i ∈ s.support, s i) = o := by
    have h := hp.1 (iR.mp hs); rw [Finsupp.weight_apply] at h; simpa [Finsupp.sum] using h
   rw [show az Q (MvPolynomial.monomial s (p.coeff s)) = MvPolynomial.C (p.coeff s) *
      ∏ i ∈ s.support, az Q (MvPolynomial.X i) ^ s i by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]; unfold az
    rw [map_mul, map_prod]; simp [MvPolynomial.algebraMap_eq]]
   have bv : ∀ T : Finset (Fin (d + 1)),
     (∏ i ∈ T, (az Q (MvPolynomial.X i)) ^ s i).IsHomogeneous (∑ i ∈ T, s i) := by
    intro T
    refine Finset.induction_on T (by simpa using MvPolynomial.isHomogeneous_one _ _) ?_
    intro a T ha ih; rw [h7 ha, e5 ha]
    have h1 : ((az Q (MvPolynomial.X a)) ^ s a).IsHomogeneous (s a) := by
     simpa using (ae a).pow (s a)
    exact h1.mul ih
   rw [← bt, ← dM (∑ i ∈ s.support, s i)]
   exact (MvPolynomial.isHomogeneous_C _ (p.coeff s)).mul (bv s.support)
 · have z : ∀ r s : Fin (d + 1), (∑ j : Fin (d + 1), Q (ab j) r * Q (ab j) s) =
     if r = s then 1 else 0 := fun r s => by
    have b0 : ∀ j (t : Fin (d + 1)), Q (ab j) t = Q.symm (ab t) j := fun j t => by
      rw [← bI t (Q _), ← eX (Q.symm _) j, ← Q.symm.inner_map_map, Q.symm_apply_apply, a5]
    simp_rw [b0]; have h := Q.symm.inner_map_map (ab r) (ab s); rw [dm] at h; rw [← h, ck]
    exact aQ rfl fun j _ => by simp [mul_comm]
   have w : ∀ j : Fin (d + 1), pderiv j (pderiv j (az Q p)) =
     ∑ r, ∑ s, MvPolynomial.C (Q (ab j) r * Q (ab j) s) *
      az Q (pderiv s (pderiv r p)) := fun j => by
    rw [kV, cD]
    refine aQ rfl fun r _ => ?_
    rw [MvPolynomial.pderiv_C_mul, kV, b1]; exact aQ rfl fun s _ => by rw [map_mul, aR]
   simp_rw [w]
   calc (∑ j, ∑ r, ∑ s, MvPolynomial.C (Q (ab j) r * Q (ab j) s) *
         az Q (pderiv s (pderiv r p)))
         = ∑ r, ∑ s, MvPolynomial.C (∑ j, Q (ab j) r * Q (ab j) s) *
           az Q (pderiv s (pderiv r p)) := by
          rw [e9]; refine aQ rfl fun r _ => ?_
          rw [e9]; refine aQ rfl fun s _ => ?_
          rw [cD, dX]
    _ = ∑ r, az Q (pderiv r (pderiv r p)) := by simp [z]
    _ = 0 := by simp [az, ← _root_.map_sum, hp.2]
private lemma lv {d : ℕ} (Q : Am d ≃ₗᵢ[ℝ] Am d) :
  Measure.map Q ((rH d).restrict (sD d)) = (rH d).restrict (sD d) := by
 ext E hEm
 rw [cW Q.continuous.measurable hEm, gX hEm, gX (Q.continuous.measurable hEm),
  show Q ⁻¹' E ∩ sD d = Q ⁻¹' (E ∩ sD d) by ext x; simp [sD, sphere],
  ← cW (μ := rH d) Q.continuous.measurable (hEm.inter (show Mz (sD d) from aq)),
  show Measure.map (⇑Q) (rH d) = rH d from j1 d Q.toIsometryEquiv]
private lemma ec {d : ℕ} (Q : Am d ≃ₗᵢ[ℝ] Am d)
  {f : Am d → ℝ}
  (hf : AEStronglyMeasurable f ((rH d).restrict (sD d))) :
  (∫ x in sD d, f (Q x) ∂rH d) = ∫ x in sD d, f x ∂rH d := by
 have o := lv Q
 have h1 := dL (μ := (rH d).restrict (sD d))
  (φ := Q) (f := f) Q.continuous.measurable.aemeasurable (by rwa [o])
 rw [o] at h1; exact h1.symm
private lemma ga {d : ℕ} (f : Am d → ℝ) :
  (∫ z in sD d, f z ∂hM (d : ℝ)) = ((cK d : ℝ))⁻¹ * ∫ z in sD d, f z ∂rH d := by
 have o : (hM (d : ℝ) : Measure (Am d)) = ((cK d : En))⁻¹ • rH d := by
  ext E _; exact iK d E
 rw [o, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal, aw]
private noncomputable def bz {d n : ℕ} (Y : Fin n → Poly d) (x y : Am d) : ℝ :=
 ∑ i : Fin n, eP (Y i) x * eP (Y i) y
private lemma kI {d cs n : ℕ} {Y : Fin n → Poly d} (hY : hB cs Y)
  (Q : Am d ≃ₗᵢ[ℝ] Am d) (x y : Am d) :
  bz Y (Q x) (Q y) = bz Y x y := by
 choose c hc using fun i : Fin n => hY.2.2 _ (j5 Q (hY.1 i))
 let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of c; have bt : M * M.transpose = 1 := by
  ext i j
  have o : (∫ z in sD d, eP (az Q (Y i)) z * eP (az Q (Y j)) z
    ∂(hM (d : ℝ))) = if i = j then 1 else 0 := by
   simp_rw [ib]
   rw [ga, ec Q (f := fun z => eP (Y i) z * eP (Y j) z)
    ((br (m := 0) (Y i)).continuous.mul (br (m := 0) (Y j)).continuous).aestronglyMeasurable,
    ← ga, hY.2.1]
  have bd : ∀ z : Am d, eP (az Q (Y i)) z * eP (az Q (Y j)) z =
    ∑ k : Fin n, ∑ l : Fin n, (c i k * c j l) * (eP (Y k) z * eP (Y l) z) :=
   fun z => by
    rw [← hc i, ← hc j, dQ, dQ, dX]
    refine aQ rfl fun k _ => ?_
    rw [b1]; refine aQ rfl fun l _ => ?_
    simp [dz, eS]; ring
  have bv : hM (d : ℝ) (sD d) < ⊤ := by
   by_cases cR : d = 0
   · subst cR
     have ae : sD 0 ⊆ ({ab 0} : Set (Am 0)) ∪ {-ab 0} := fun z hz => by
       have h1 : z 0 = 1 ∨ z 0 = -1 := by simpa [sD, sphere, EuclideanSpace.norm_eq] using hz
       rcases h1 with h | h
       · left; ext r; fin_cases r; simp [ab, h]
       · right; ext r; fin_cases r; simp [ab, h]
     refine b2 (measure_mono ae) ((measure_union_le _ _).trans_lt ?_)
     simp [Measure.hausdorffMeasure_zero_singleton]
   · exact (jP (by omega)).2
  have b0 : ∀ k l : Fin n, IntegrableOn (fun z => eP (Y k) z * eP (Y l) z)
    (sD d) (hM (d : ℝ)) := fun k l => by
   have w := (br (m := 0) (Y k)).continuous.mul (br (m := 0) (Y l)).continuous
   obtain ⟨B, hB⟩ := (dw (0 : Am d) 1).exists_bound_of_continuousOn w.continuousOn
   exact e8 (dS (C := B) (hs := bv.ne)) w.aestronglyMeasurable ((aE aq).mono fun z hz => hB z hz)
  simp_rw [bd] at o
  rw [eG _ fun k _ => integrable_finsetSum _ fun l _ => (b0 k l).const_mul _] at o
  simp_rw [eG _ fun l _ => (b0 _ l).const_mul _, aG, hY.2.1] at o
  simpa [M, Matrix.mul_apply, Matrix.one_apply] using o
 have cd : ∀ k l : Fin n, (∑ i : Fin n, c i k * c i l) = if k = l then 1 else 0 := fun k l => by
  have h := a4 (fun A : Matrix (Fin n) (Fin n) ℝ => A k l) (mul_eq_one_comm.mp bt)
  simpa [M, Matrix.mul_apply, Matrix.one_apply] using h
 simp only [bz, ← ib, ← hc, dQ, dz, eS]
 calc (∑ i, (∑ k, c i k * eP (Y k) x) * ∑ l, c i l * eP (Y l) y)
       = ∑ k, ∑ l, (∑ i, c i k * c i l) * (eP (Y k) x * eP (Y l) y) := by
        simp_rw [dX, b1]
        rw [e9]; refine aQ rfl fun k _ => ?_
        rw [e9]; refine aQ rfl fun l _ => ?_
        exact aQ rfl fun i _ => by ring
  _ = ∑ k, eP (Y k) x * eP (Y k) y := by simp [cd]
private noncomputable def c8 (d n : ℕ) : ℝ := (n : ℝ) * (cK d : ℝ) / ad d
private noncomputable def bL (d n : ℕ) : ℝ := sqrt (c8 d n)
private lemma dh {d n : ℕ} (hn : 0 < n) : 0 < c8 d n :=
 cj (bE (Nat.cast_pos.mpr hn) (NNReal.coe_pos.mpr (gk d))) (aI d)
private lemma jH {d n : ℕ} (hn : 0 < n) : 0 < bL d n := bO.mpr (dh hn)
private lemma fN {d ae n : ℕ} (hd : 1 ≤ d) {Y : Fin n → Poly d}
  (hY : hB ae Y) {x : Am d} (hx : ‖x‖ = 1) :
  bz Y x x = c8 d n := by
 have o : ∀ z : Am d, ‖z‖ = 1 → bz Y z z = bz Y (ab 0) (ab 0) := fun z hz => by
  obtain ⟨Q, hQ⟩ := cy (aS 0) hz; rw [← hQ, kI hY Q]
 have bv : (∫ z in sD d, bz Y z z ∂rH d) = (n : ℝ) * cK d := by
  have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA hd
  have hi : ∀ i : Fin n, IntegrableOn (fun z => eP (Y i) z * eP (Y i) z)
    (sD d) (rH d) := fun i => by
   have r := (br (m := 0) (Y i)).continuous.mul (br (m := 0) (Y i)).continuous
   obtain ⟨B, hB⟩ := (dw (0 : Am d) 1).exists_bound_of_continuousOn r.continuousOn
   exact e8 (aY B) r.aestronglyMeasurable ((aE aq).mono fun z hz => hB z hz)
  have w : ∀ i : Fin n, (∫ z in sD d, eP (Y i) z * eP (Y i) z ∂rH d) = cK d := fun i => by
   have h0 := hY.2.1 i i; have bt : (0 : ℝ) < (cK d : ℝ) := NNReal.coe_pos.mpr (gk d)
   rw [if_pos rfl, ga, inv_mul_eq_iff_eq_mul₀ bt.ne', aX] at h0; exact h0
  simp only [bz]; rw [eG _ fun i _ => hi i]; simp [w]
 have bd : (∫ z in sD d, bz Y z z ∂rH d) = ad d * bz Y (ab 0) (ab 0) := by
  rw [a0 (s := sD d) aq fun z hz => o z (by simpa [sD, sphere] using hz), cI, aw, Measure.real,
   sD, sphere, c9 hd]
 rw [o x hx, c8]; field_simp [(aI d).ne']; linarith
private noncomputable def dP (d : ℕ) : Am d := if h : 1 < d + 1 then ab ⟨1, h⟩ else 0
private lemma jK {d : ℕ} (hd : 1 ≤ d) :
 dP d = ab ⟨1, by omega⟩ := dif_pos (by omega)
private noncomputable def bp {d n : ℕ} (Y : Fin n → Poly d) (x y : Am d) : ℝ := bz Y x y / c8 d n
private noncomputable def af {d n : ℕ} (Y : Fin n → Poly d) (o : ℝ) : ℝ :=
 bp Y (ab 0) (cos o • ab 0 + sin o • dP d)
private noncomputable def ap (d o : ℕ) : ℝ := sqrt ((o : ℝ) * ((o : ℝ) + (d : ℝ) - 1))
private noncomputable def a9 (d o : ℕ) : ℝ := (o : ℝ) * ((o : ℝ) + (d : ℝ) - 1) / (d : ℝ)
private lemma el {d o : ℕ} (hd : 1 ≤ d) (r : 1 ≤ o) : 0 < ap d o := by
 unfold ap; apply bO.mpr
 have z : (1 : ℝ) ≤ d := by exact_mod_cast hd
 have w : (1 : ℝ) ≤ o := by exact_mod_cast r
 nlinarith
private lemma gL {d o : ℕ} (hd : 1 ≤ d) (r : 1 ≤ o) : 0 < a9 d o := by
 unfold a9; have z : (1 : ℝ) ≤ d := by exact_mod_cast hd
 have w : (1 : ℝ) ≤ o := by exact_mod_cast r
 exact cj (by nlinarith) (by positivity)
private lemma fP {d o : ℕ} (hd : 1 ≤ d) :
  ap d o ^ 2 = (o : ℝ) * ((o : ℝ) + (d : ℝ) - 1) := by
 unfold ap; have r : (1 : ℝ) ≤ d := by exact_mod_cast hd
 exact sq_sqrt (by nlinarith [cp (α := ℝ) o])
private lemma dJ {d b0 n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB b0 Y) :
  (∀ Q : Am d ≃ₗᵢ[ℝ] Am d, ∀ x y, bp Y (Q x) (Q y) = bp Y x y) ∧
  (∀ x y, bp Y x y = bp Y y x) ∧
  (∀ x : Am d, ‖x‖ = 1 → bp Y x x = 1) ∧
  (∀ {x y : Am d}, ‖x‖ = 1 → ‖y‖ = 1 → bp Y x y = af Y (arccos (inner ℝ x y))) ∧
  ContDiff ℝ ⊤ (af Y) ∧
  af Y 0 = 1 ∧
  (∀ o, af Y (-o) = af Y o) ∧
  deriv (af Y) 0 = 0 ∧
  (∀ o, af Y (π - o) = (-1 : ℝ) ^ b0 * af Y o) ∧
  (∀ o, |af Y o| ≤ 1) := by
 have r : inner ℝ (ab 0 : Am d) (dP d) = 0 := by
  rw [jK hd, dm]; exact if_neg (dv (by simp))
 have z : ‖dP d‖ = 1 := by rw [jK hd, aS]
 have w : ∀ o : ℝ, ‖cos o • (ab 0 : Am d) + sin o • dP d‖ = 1 := fun o => by
  have hsq : ‖cos o • (ab 0 : Am d) + sin o • dP d‖ ^ 2 = 1 := by
   rw [← am, bR, a7, a7]; have h10 : inner ℝ (dP d) (ab 0) = 0 := by rw [a5, r]
   simp only [aN, ar, bk, am, aS, z, r, h10, bM, aX, bD]
   linear_combination cX o
  nlinarith [aH (cos o • (ab 0 : Am d) + sin o • dP d)]
 have ae : ∀ Q : Am d ≃ₗᵢ[ℝ] Am d, ∀ x y, bp Y (Q x) (Q y) = bp Y x y :=
  fun Q x y => by simp [bp, kI hY Q]
 have bt : ∀ x : Am d, ‖x‖ = 1 → bp Y x x = 1 := fun x hx => by
  rw [bp, fN hd hY hx, div_self (dh hn).ne']
 have dt : ∀ {x y : Am d}, ‖x‖ = 1 → ‖y‖ = 1 →
   bp Y x y = af Y (arccos (inner ℝ x y)) := fun {x y} hx hy => by
  have c3 : |inner ℝ x y| ≤ 1 := by simpa [hx, hy] using cz x y
  have fc : inner ℝ (ab 0 : Am d)
    (cos (arccos (inner ℝ x y)) • ab 0 + sin (arccos (inner ℝ x y)) • dP d) = inner ℝ x y := by
   rw [a7, ar, ar, dm, if_pos rfl, r, aX, bD, di, cos_arccos (cx.mp c3).1 (cx.mp c3).2]
  obtain ⟨Q, bv, eF⟩ := lc (by omega) (aS 0) (w _) hx hy fc
  exact (by rw [bv, eF] : bp Y x y = bp Y (Q _) (Q _)).trans (ae Q _ _)
 have c1 : ContDiff ℝ ⊤ (af Y) := by
  unfold af bp bz
  exact (ContDiff.sum fun i _ => fK.mul ((br (Y i)).comp
   ((contDiff_cos.smul fK).add (contDiff_sin.smul fK)))).div_const _
 have bd : ∀ o, af Y (-o) = af Y o := fun o => by
  obtain ⟨Q, cd, bv⟩ := gc (aS 0) z r (aS 0) (by rw [norm_neg, z]) (by simp [r])
  simp only [af, cos_neg, sin_neg]
  conv_rhs => rw [← ae Q, cd, dO, bh, bh, cd, bv, smul_neg, ← neg_smul]
 have eE : deriv (af Y) 0 = 0 := by
  have c2 : Hd (af Y) (deriv (af Y) 0) 0 := (c1.differentiable (by simp) 0).hasDerivAt
  have d2 : Hd (fun o => af Y (-o)) (-(deriv (af Y) 0)) 0 :=
   ((show Hd (af Y) (deriv (af Y) 0) (-(0 : ℝ)) by
    simpa using c2).comp (0 : ℝ) (be (0 : ℝ)).neg).congr_deriv (by ring)
  simp_rw [bd] at d2; linarith [c2.unique d2]
 have e2 : ∀ o, af Y (π - o) = (-1 : ℝ) ^ b0 * af Y o := fun o => by
  obtain ⟨Q, cd, bv⟩ := gc (aS 0) z r
   (show ‖-(ab 0 : Am d)‖ = 1 by rw [norm_neg, aS]) z
   (by rw [inner_neg_left, r, neg_zero])
  have e1 : ∀ x y : Am d, bp Y ((-1 : ℝ) • x) y = (-1 : ℝ) ^ b0 * bp Y x y := fun x y => by
    simp only [bp, bz]; rw [← mul_div_assoc, b1]; congr 1; exact aQ rfl fun i _ => by
     rw [jW (hY.1 i).1, aR]
  simp only [af, cos_pi_sub, sin_pi_sub]
  rw [← ae Q, dO, bh, bh, cd, bv, show (-(cos o)) • (-(ab 0 : Am d)) = cos o • ab 0 by
    rw [smul_neg, neg_smul, neg_neg],
   show (-(ab 0 : Am d)) = (-1 : ℝ) • ab 0 by rw [neg_one_smul], e1]
 have dl : ∀ o, |af Y o| ≤ 1 := fun o => by
  let y := cos o • (ab 0 : Am d) + sin o • dP d; let vx : aa n := toLp 2 fun i => eP (Y i) (ab 0)
  let vy : aa n := toLp 2 fun i => eP (Y i) y; have d1 := cz vx vy
  have eu : ‖vx‖ ^ 2 = c8 d n := by
   rw [← am, ← fN hd hY (aS 0), ck]; simp [vx, bz, dotProduct]
  have fk : ‖vy‖ ^ 2 = c8 d n := by
   rw [← am, ← fN hd hY (w o), ck]; simp [vy, y, bz, dotProduct]
  have cR : ‖vx‖ * ‖vy‖ = c8 d n := by
   exact (eT (aW (aH vx) (aH vy)) (dh (d := d) hn).le).mp (by rw [bq, eu, fk, sq])
  have e0 : inner ℝ vx vy = bz Y (ab 0) y := by
   rw [ck]; simp [vx, vy, bz, dotProduct, mul_comm]
  rw [e0, cR] at d1; rw [af, bp, abs_div, ax (dh (d := d) hn)]; exact (iD (dh (d := d) hn)).mpr d1
 exact ⟨ae, fun x y => by simp [bp, bz, mul_comm], bt, @dt,
  c1, by simp [af, bt _ (aS 0)], bd, eE, e2, dl⟩
private lemma angCorr_ode {d z n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB z Y) {θ : ℝ} (hh : θ ∈ Ioo 0 π) :
  deriv (deriv (af Y)) θ + ((d : ℝ) - 1) * (cos θ / sin θ) * deriv (af Y) θ +
   ((z : ℝ) * ((z : ℝ) + (d : ℝ) - 1)) * af Y θ = 0 := by
 obtain ⟨_, _, _, hv, g0, _, _, _, _, _⟩ := dJ (by omega) hn hY; have hsp : 0 < sin θ := ce hh
 let e0 : Am d := ab 0; let e1 : Am d := ab ⟨1, by omega⟩
 have hu : dP d = e1 := jK (by omega); have d2 : inner ℝ e0 e1 = 0 := by
  rw [dm]; exact if_neg (dv (by simp))
 let o : Am d := cos θ • e0 + sin θ • e1; let bv : Am d := (-(sin θ)) • e0 + cos θ • e1
 let w : Fin (d + 1) → Am d := fun k => if k.1 = 0 then o else if k.1 = 1 then bv else ab k
 have he : Orthonormal ℝ w := by
  rw [eY]; intro a b; have gs : inner ℝ e1 e0 = 0 := by rw [a5, d2]
  have fc : inner ℝ e0 e0 = 1 := by simp [e0]
  have gp : inner ℝ e1 e1 = 1 := by simp [e1]
  have hP : inner ℝ o o = 1 := by
   simp only [o, bR, a7, aN, ar, bk, fc, gp, d2, gs]
   linear_combination cX θ
  have h6 : inner ℝ bv bv = 1 := by
   simp only [bv, bR, a7, aN, ar, bk, fc, gp, d2, gs]
   linear_combination cX θ
  have hz : inner ℝ o bv = 0 := by
   simp only [o, bv, bR, a7, aN, ar, bk, fc, gp, d2, gs]; ring
  have g2 : ∀ k : Fin (d + 1), k.1 ≠ 0 → k.1 ≠ 1 →
    inner ℝ e0 (ab k) = 0 ∧ inner ℝ e1 (ab k) = 0 := fun k h0 h1 =>
   ⟨by rw [dm]; exact if_neg (dv (Ne.symm h0)), by rw [dm]; exact if_neg (dv (Ne.symm h1))⟩
  have ae : ∀ k : Fin (d + 1),
    (k.1 = 0 → w k = o) ∧ (k.1 = 1 → w k = bv) ∧ (k.1 ≠ 0 → k.1 ≠ 1 → w k = ab k) :=
   fun k => ⟨fun h => if_pos h, fun h => by dsimp only [w]; rw [if_neg (by omega), if_pos h],
    fun h0 h1 => by dsimp only [w]; rw [if_neg h0, if_neg h1]⟩
  have fn : ∀ k : Fin (d + 1), k.1 ≠ 0 → k.1 ≠ 1 → inner ℝ o (ab k) = 0 :=
   fun k h0 h1 => by simp [o, inner_add_left, inner_smul_left, (g2 k h0 h1).1, (g2 k h0 h1).2]
  have f2 : ∀ k : Fin (d + 1), k.1 ≠ 0 → k.1 ≠ 1 → inner ℝ bv (ab k) = 0 :=
   fun k h0 h1 => by simp [bv, inner_add_left, inner_smul_left, (g2 k h0 h1).1, (g2 k h0 h1).2]
  by_cases dt : a.1 = 0 <;> by_cases c3 : b.1 = 0
  · rw [(ae a).1 dt, (ae b).1 c3, if_pos (Fin.ext (dt.trans c3.symm)), hP]
  · rw [(ae a).1 dt, if_neg (dv (by omega))]; by_cases c1 : b.1 = 1
    · rw [(ae b).2.1 c1, hz]
    · rw [(ae b).2.2 c3 c1, fn b c3 c1]
  · rw [(ae b).1 c3, if_neg (dv (by omega)), a5]; by_cases c2 : a.1 = 1
    · rw [(ae a).2.1 c2, hz]
    · rw [(ae a).2.2 dt c2, fn a dt c2]
  · by_cases c2 : a.1 = 1 <;> by_cases c1 : b.1 = 1
    · rw [(ae a).2.1 c2, (ae b).2.1 c1, if_pos (Fin.ext (c2.trans c1.symm)), h6]
    · rw [(ae a).2.1 c2, (ae b).2.2 c3 c1, if_neg (dv (by omega)), f2 b c3 c1]
    · rw [(ae a).2.2 dt c2, (ae b).2.1 c1, if_neg (dv (by omega)), a5, f2 a dt c2]
    · rw [(ae a).2.2 dt c2, (ae b).2.2 c3 c1, dm]
 let bt : Poly d := ∑ i : Fin n, MvPolynomial.C (eP (Y i) e0 / c8 d n) * Y i
 have cs : ∀ y, eP bt y = bp Y e0 y := fun y => by
  simp only [bt, bp, bz, dQ, dz, eS, ei]
  exact aQ rfl fun i _ => by ring
 have dl : (∑ i, pderiv i (pderiv i bt)) = 0 := by
  rw [show (∑ i, pderiv i (pderiv i bt)) = ∑ r : Fin n, MvPolynomial.C (eP (Y r) e0 / c8 d n) *
    ∑ i, pderiv i (pderiv i (Y r)) by
   simp only [bt, cD, MvPolynomial.pderiv_C_mul, b1]
   exact e9]
  simp [(hY.1 _).2]
 have cR : ∀ (r : ℝ) (y : Am d), eP bt (r • y) = r ^ z * eP bt y := fun r y => by
   simp only [bt, dQ, dz, eS, b1]
   exact aQ rfl fun i _ => by
    rw [jW (hY.1 i).1]; ring
 have hf : ∀ y : Am d, y ≠ 0 → eP bt y = (‖y‖ ^ 2) ^ ((z : ℝ) / 2) * af Y (arccos (y 0 / ‖y‖)) :=
  fun y hy => by
   have hp : 0 < ‖y‖ := cO.mpr hy
   have hU : ‖‖y‖⁻¹ • y‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hp.ne']
   conv_lhs => rw [show y = ‖y‖ • (‖y‖⁻¹ • y) by simp [smul_smul, mul_inv_cancel₀ hp.ne']]
   rw [cR ‖y‖, cs, hv (aS 0) hU]; congr 1
   · rw [← bw ‖y‖ z, ← bw ‖y‖ 2, ← dn hp.le]; congr 1; ring
   · simp [div_eq_inv_mul]
 have hb := ld dl o he; let ρ := af Y
 have gn : ∀ t, Hd ρ (deriv ρ t) t := fun t => (g0.differentiable (by simp) t).hasDerivAt
 have f3 : ContDiff ℝ 1 (deriv ρ) := (cc.mp (g0.of_le (show (2 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2
 have hl : Hd (deriv ρ) (deriv (deriv ρ) θ) θ := (f3.differentiable a1 θ).hasDerivAt
 have ha : ‖o‖ = 1 := by simpa [w] using he.1 (0 : Fin (d + 1))
 have eu : ∀ t : ℝ, Hd (fun s : ℝ => (1 + s ^ 2) ^ ((z : ℝ) / 2))
   ((z : ℝ) * t * (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1)) t := fun t =>
  ((by simpa using ((be t).pow 2).const_add 1 : Hd (fun s : ℝ => 1 + s ^ 2) (2 * t) t).rpow_const
        (inl (by positivity))).congr_deriv (by ring)
 have b0 : ∀ {G : ℝ → ℝ}, ContinuousAt G 0 → Hd (fun t : ℝ => t * G t) (G 0) 0 := fun {G} hg => by
  rw [Hd, iM]
  exact (hg.tendsto.mono_left gr).congr' (by
   filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
   simp [smul_eq_mul, inv_mul_cancel_left₀ ht])
 have h8 : deriv (fun t : ℝ => deriv (fun s : ℝ => eP bt (o + s • w 0)) t) 0 =
   (z : ℝ) * ((z : ℝ) - 1) * ρ θ := by
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s : ℝ => eP bt (o + s • o)) t =
    (z : ℝ) * (1 + t) ^ ((z : ℝ) - 1) * ρ θ := by
   filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
   have hd : Hd (fun s : ℝ => (1 + s) ^ (z : ℝ) * ρ θ)
     ((z : ℝ) * (1 + t) ^ ((z : ℝ) - 1) * ρ θ) t :=
    ((((be t).const_add (1 : ℝ)).rpow_const
     (inl (show (1 : ℝ) + id t ≠ 0 by simp; linarith))).mul_const
     (ρ θ)).congr_deriv (by dsimp only [id]; ring)
   refine (hd.congr_of_eventuallyEq ?_).deriv
   filter_upwards [lt_mem_nhds ht] with s hs
   have hN : 0 < 1 + s := by linarith
   rw [show o + s • o = (1 + s) • o by rw [add_smul, dr], cR, ← bw (1 + s) z, cs]
   have _ := hN; dsimp only [ρ, e0, o]; unfold af; rw [hu]
  have hd2 : Hd (fun t : ℝ => (z : ℝ) * (1 + t) ^ ((z : ℝ) - 1) * ρ θ)
    ((z : ℝ) * ((z : ℝ) - 1) * ρ θ) 0 := by
   simpa [mul_assoc] using ((((be (0 : ℝ)).const_add 1).rpow_const
    (inl (by norm_num))).const_mul (z : ℝ)).mul_const (ρ θ)
  rw [show w 0 = o by simp [w]]; exact (hd2.congr_of_eventuallyEq e2).deriv
 have hC : deriv (fun t : ℝ => deriv (fun s : ℝ => eP bt (o + s • w ⟨1, by omega⟩)) t) 0 =
   (z : ℝ) * ρ θ + deriv (deriv ρ) θ := by
  have hi : ∀ s : ℝ, eP bt (o + s • bv) =
    (1 + s ^ 2) ^ ((z : ℝ) / 2) * ρ (θ + arctan s) := fun s => by
   let r := sqrt (1 + s ^ 2); have hr : 0 < r := bO.mpr (by positivity)
   have hx : o + s • bv = r • (cos (θ + arctan s) • e0 + sin (θ + arctan s) • e1) := by
    rw [cos_add, sin_add, cos_arctan, sin_arctan]; ext i; simp only [o, bv, r, jw, dd, aw]
    field_simp [hr.ne']; ring
   rw [hx, cR, ← bw r z, show r = (1 + s ^ 2) ^ ((1 : ℝ) / 2) from fV _,
    ← dn (by positivity), show (1 : ℝ) / 2 * (z : ℝ) = (z : ℝ) / 2 by ring,
    cs, ← hu]; rfl
  have e2 : ∀ t : ℝ, deriv (fun s : ℝ => eP bt (o + s • bv)) t =
    t * ((z : ℝ) * (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * ρ (θ + arctan t)) +
     (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * deriv ρ (θ + arctan t) := fun t => by
   simp_rw [hi]
   refine (((eu t).mul ((gn _).comp t ((ii t).const_add θ))).congr_deriv ?_).deriv
   have c0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
   have eF : (1 + t ^ 2) ^ ((z : ℝ) / 2) * (1 / (1 + t ^ 2)) =
    (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) := by rw [mul_one_div, ← e6 c0.ne']
   calc (z : ℝ) * t * (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * ρ (θ + arctan t) +
         (1 + t ^ 2) ^ ((z : ℝ) / 2) * (deriv ρ (θ + arctan t) * (1 / (1 + t ^ 2)))
         = t * ((z : ℝ) * (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * ρ (θ + arctan t)) +
          ((1 + t ^ 2) ^ ((z : ℝ) / 2) * (1 / (1 + t ^ 2))) * deriv ρ (θ + arctan t) := by ring
    _ = _ := by rw [eF]
  have j0 := b0 (G := fun t => (z : ℝ) * (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * ρ (θ + arctan t))
   ((ia.mul (ContinuousAt.rpow_const (by fun_prop)
    (inl (by norm_num)))).mul (g0.continuous.continuousAt.comp
    (ia.add (ii 0).continuousAt)))
  have hZ : Hd (fun t : ℝ => (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1)) 0 0 := by
   simpa using ((by simpa using ((be (0 : ℝ)).pow 2).const_add 1 :
                     Hd (fun t : ℝ => 1 + t ^ 2) 0 0)).rpow_const (inl (by norm_num))
  have l7 : Hd (fun t : ℝ => (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * deriv ρ (θ + arctan t))
    (deriv (deriv ρ) θ) 0 := by
   have g1 : Hd (deriv ρ) (deriv (deriv ρ) θ) (θ + arctan 0) := by
    simpa using hl
   have hr : Hd (fun t : ℝ => deriv ρ (θ + arctan t)) (deriv (deriv ρ) θ) 0 :=
    (de (0 : ℝ) (h₂ := deriv ρ) g1 ((ii 0).const_add θ)).congr_deriv (by simp)
   exact (hZ.mul hr).congr_deriv (by simp)
  rw [show w ⟨1, by omega⟩ = bv by simp [w]]; simp_rw [e2]
  exact (j0.add l7).deriv.trans (by simp)
 have hR : ∀ k : Fin (d + 1), 2 ≤ k.1 →
   deriv (fun t : ℝ => deriv (fun s : ℝ => eP bt (o + s • w k)) t) 0 =
    (z : ℝ) * ρ θ + (cos θ / sin θ) * deriv ρ θ := fun k hk => by
  have f2 : w k = ab k := by
   dsimp only [w]; rw [if_neg (by omega), if_neg (by omega)]
  have hi : ∀ s : ℝ, eP bt (o + s • ab k) = (1 + s ^ 2) ^ ((z : ℝ) / 2) *
     ρ (arccos (cos θ / sqrt (1 + s ^ 2))) := fun s => by
   have hq : (0 : Fin (d + 1)) ≠ k := dv (by simp; omega); have fn : inner ℝ o (ab k) = 0 := by
    have h0 : inner ℝ (w 0) (w k) = 0 := he.2 hq; rwa [show w 0 = o by simp [w], f2] at h0
   have hS : inner ℝ (ab k) o = 0 := by rw [a5, fn]
   have eE : ‖o + s • ab k‖ ^ 2 = 1 + s ^ 2 := by
    have ih : inner ℝ o o = 1 := by rw [am, ha, bM]
    have hQ : inner ℝ (ab k) (ab k) = 1 := by simp
    rw [← am, bR, a7 o, a7 (s • ab k), ih, ar, fn, aN, hS, aN, ar, bk, hQ]; ring
   have hA : o + s • ab k ≠ 0 := fun h => by
    rw [h, dA] at eE; nlinarith [aj s]
   have hF : (o + s • ab k) 0 = cos θ := by
    let _ := hq; have h10 : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := dv (by simp)
    simp [o, e0, e1, aD, hq, h10]
   rw [hf _ hA, eE, hF, ← eE, cF (aH _)]
  have f4 : ∀ t : ℝ, Hd
    (fun s : ℝ => arccos (cos θ / sqrt (1 + s ^ 2)))
    (t * cos θ / ((1 + t ^ 2) * sqrt (sin θ ^ 2 + t ^ 2))) t := fun t => by
   have c0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
   have hE : 1 ≤ sqrt (1 + t ^ 2) := by
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [aj t]
    simpa using sqrt_le_sqrt h1
   have hw : |cos θ / sqrt (1 + t ^ 2)| < 1 := by
    rw [abs_div, ax (bO.mpr c0)]
    refine (div_le_self (ay _) hE).trans_lt ?_
    have h4 : |cos θ| ^ 2 < 1 ^ 2 := by
     rw [aT]; nlinarith [eK θ, sq_pos_of_pos hsp]
    exact g3 2 ci h4
   have hsd : Hd (fun s : ℝ => sqrt (1 + s ^ 2))
     (t / sqrt (1 + t ^ 2)) t :=
    ((jt c0.ne').comp t (by simpa using ((be t).pow 2).const_add 1)).congr_deriv (by ring)
   have hK : Hd (fun s : ℝ => cos θ / sqrt (1 + s ^ 2))
     (-(t * cos θ) / ((1 + t ^ 2) * sqrt (1 + t ^ 2))) t :=
    ((jo t (cos θ)).div hsd (bO.mpr c0).ne').congr_deriv (by
     have hsq := sq_sqrt c0.le
     field_simp [(bO.mpr c0).ne', c0.ne']; rw [hsq]; ring)
   refine ((kj hw).comp t hK).congr_deriv ?_
   have hden : 1 - (cos θ / sqrt (1 + t ^ 2)) ^ 2 = (sin θ ^ 2 + t ^ 2) / (1 + t ^ 2) := by
    rw [div_pow, sq_sqrt c0.le]; field_simp [c0.ne']; linear_combination -(eK θ)
   rw [hden, sqrt_div (by positivity)]
   have hj : 0 < sqrt (sin θ ^ 2 + t ^ 2) := bO.mpr (by positivity)
   field_simp [c0.ne', (bO.mpr c0).ne', hj.ne']
  let G : ℝ → ℝ := fun t => (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) *
   ((z : ℝ) * ρ (arccos (cos θ / sqrt (1 + t ^ 2))) + (cos θ / sqrt (sin θ ^ 2 + t ^ 2)) *
     deriv ρ (arccos (cos θ / sqrt (1 + t ^ 2))))
  have e2 : ∀ t : ℝ, deriv (fun s : ℝ => eP bt (o + s • ab k)) t = t * G t := fun t => by
   simp_rw [hi]; have c0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
   refine (((eu t).mul (de t (h₂ := ρ) (gn _) (f4 t))).congr_deriv ?_).deriv
   have eF : (1 + t ^ 2) ^ ((z : ℝ) / 2) = (1 + t ^ 2) ^ ((z : ℝ) / 2 - 1) * (1 + t ^ 2) := by
    rw [← ji c0.ne']; congr 1; ring
   have hj : sqrt (sin θ ^ 2 + t ^ 2) ≠ 0 := (bO.mpr (by positivity)).ne'
   dsimp only [G, Function.comp_apply]; rw [eF]; field_simp [c0.ne', hj]
  have hg : ContinuousAt G 0 := (ContinuousAt.rpow_const (by fun_prop) (inl (by norm_num))).mul
    ((ia.mul (g0.continuous.continuousAt.comp (f4 0).continuousAt)).add
     ((ia.div (ContinuousAt.sqrt (by fun_prop)) (by simpa [sqrt_sq hsp.le] using hsp.ne')).mul
      (f3.continuous.continuousAt.comp (f4 0).continuousAt)))
  rw [f2]; simp_rw [e2]; rw [(b0 hg).deriv]; simp [G, arccos_cos hh.1.le hh.2.le, sqrt_sq hsp.le]
 let S2 : Finset (Fin (d + 1)) := Finset.univ.filter fun k => 2 ≤ k.1
 have hm : S2.card = d - 1 := by
  rw [show S2 = Finset.univ \ ({0, ⟨1, by omega⟩} : Finset (Fin (d + 1))) by
   ext k; simp only [S2, kP, fB, true_and, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega,
   Finset.card_sdiff_of_subset (kF _), gx, eL,
   Finset.card_pair (dv (by simp))]; have _ := hd; omega
 have ho : (Finset.univ : Finset (Fin (d + 1))) = insert 0 (insert ⟨1, by omega⟩ S2) := by
  ext ⟨kv, _⟩; simp only [S2, fB, Finset.mem_insert, kP, true_and, Fin.ext_iff]
  exact ⟨fun _ => show kv = 0 ∨ kv = 1 ∨ 2 ≤ kv by omega, fun _ => trivial⟩
 rw [ho, e5 (by simp [S2, Fin.ext_iff]), e5 (by simp [S2]),
  h8, hC, aQ rfl fun k hk => hR k (kP.mp hk).2,
  Finset.sum_const, nsmul_eq_mul, hm, dK (by omega : 1 ≤ d), fQ] at hb
 dsimp only [ρ] at hb; linarith
private lemma lw {d r n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB r Y) :
  deriv (deriv (af Y)) 0 = -a9 d r := by
 obtain ⟨_, _, _, _, ae, h0, _, c1, _, _⟩ := dJ (by omega) hn hY
 have bd : ContDiff ℝ 1 (deriv (af Y)) :=
  (cc.mp (ae.of_le (show ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2
 have bt : ContDiff ℝ ((1 : ℕ∞) + 1) (deriv (af Y)) :=
  (cc.mp (ae.of_le (show ((2 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2
 have cR : Ct (deriv (deriv (af Y))) := (cc.mp bt).2.2.continuous
 have w : Tendsto (fun o : ℝ => deriv (af Y) o / o) (𝓝[>] 0)
   (𝓝 (deriv (deriv (af Y)) 0)) := by
  exact ((iM.mp (bd.differentiable a1 0).hasDerivAt).mono_left
   (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')).congr fun o => by
    simp [c1, smul_eq_mul, div_eq_inv_mul]
 have cd : Tendsto (fun o : ℝ => sin o / o) (𝓝[>] 0) (𝓝 1) := by
  have h0 := (iM.mp (cg 0)).mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
  rw [cos_zero] at h0; exact h0.congr fun o => by simp [smul_eq_mul, div_eq_inv_mul]
 have cs : Tendsto (fun o : ℝ => (cos o / sin o) * deriv (af Y) o) (𝓝[>] 0)
   (𝓝 (deriv (deriv (af Y)) 0)) := by
  have h1 := ((bJ.continuousAt.tendsto.mono_left gr).div cd a1).mul w
  rw [cos_zero, div_one, b4] at h1
  exact h1.congr' (by
   filter_upwards [Ioo_mem_nhdsGT pi_pos] with o z
   change (cos o / (sin o / o)) * (deriv (af Y) o / o) = (cos o / sin o) * deriv (af Y) o
   have b0 := (ce z).ne'
   field_simp [z.1.ne', b0])
 have c2 : Tendsto (af Y) (𝓝[>] 0) (𝓝 1) := h0 ▸ ae.continuous.continuousAt.tendsto.mono_left gr
 have hlim := (((cR.continuousAt.tendsto.mono_left gr).add (cs.const_mul ((d : ℝ) - 1))).add
  (c2.const_mul ((r : ℝ) * ((r : ℝ) + (d : ℝ) - 1))))
 have bv : Tendsto (fun o : ℝ => deriv (deriv (af Y)) o +
   ((d : ℝ) - 1) * ((cos o / sin o) * deriv (af Y) o) +
   ((r : ℝ) * ((r : ℝ) + (d : ℝ) - 1)) * af Y o) (𝓝[>] 0) (𝓝 0) :=
  dR.congr' (by
   filter_upwards [Ioo_mem_nhdsGT pi_pos] with o z
   linarith [angCorr_ode hd hn hY z])
 have heq := hT hlim bv; unfold a9; field_simp [(by positivity : (d : ℝ) ≠ 0)]; linarith
private noncomputable def ao {d n : ℕ} (Y : Fin n → Poly d) (u : Am d) : aa n :=
 toLp 2 fun i => eP (Y i) u / bL d n
private noncomputable def av {d n : ℕ} (Y : Fin n → Poly d) (o : ℕ) (u v : Am d) :
  aa n :=
 toLp 2 fun i => fderiv ℝ (eP (Y i)) u v / (bL d n * sqrt (a9 d o))
private noncomputable def ct {d : ℕ} (u : Am d) : Am d := (-(sin (arccos (u 0)))) • ab 0 +
  (cos (arccos (u 0)) / sin (arccos (u 0))) • (u - (u 0) • ab 0)
private lemma i7 {d o n : ℕ} (hd : 2 ≤ d) (e1 : 1 ≤ o) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB o Y) :
  (∀ u : Am d, ‖u‖ = 1 → ‖ao Y u‖ = 1) ∧
  (∀ {u v : Am d}, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ (ao Y u) (ao Y v) = af Y (arccos (inner ℝ u v))) ∧
  (∀ p ∈ a3 d, ‖av Y o p.1 p.2‖ = 1 ∧ inner ℝ (ao Y p.1) (av Y o p.1 p.2) = 0) ∧
  (∀ u : Am d, ‖u‖ = 1 → |u 0| < 1 → ‖ct u‖ = 1 ∧ inner ℝ u (ct u) = 0 ∧
   ∀ v : Am d, inner ℝ u v = 0 → inner ℝ (av Y o u v) (ao Y (ab 0)) = inner ℝ (ct u) v *
      (deriv (af Y) (arccos (u 0)) / sqrt (a9 d o))) := by
 obtain ⟨_, _, fc, c2, cs, _, cR, ho, _, _⟩ := dJ (by omega) hn hY; have g1 : 0 < bL d n := jH hn
 have eF : bL d n ^ 2 = c8 d n := sq_sqrt (dh hn).le; have e2 : 0 < a9 d o := gL (by omega) e1
 have c1 : 0 < sqrt (a9 d o) := bO.mpr e2
 have cd : ∀ x y : Am d, inner ℝ (ao Y x) (ao Y y) = bp Y x y := fun x y => by
   simp only [ao, bp, bz, ck, eO, ei]
   exact aQ rfl fun i _ => by rw [io, ← sq, eF, aO]
 have c0 : ∀ u : Am d, ‖u‖ = 1 → ‖ao Y u‖ = 1 := fun u hu => by
  have : ‖ao Y u‖ ^ 2 = 1 := by rw [← am, cd, fc u hu]
  nlinarith [aH (ao Y u)]
 have bv : ∀ {u v : Am d}, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → ∀ r : ℝ,
   ‖cos r • u + sin r • v‖ = 1 := fun {u v} hu hv bd r => by
  have hsq : ‖cos r • u + sin r • v‖ ^ 2 = 1 := by
   have fn : inner ℝ v u = 0 := by rw [a5, bd]
   rw [← am, bR, a7, a7]; simp only [aN, ar, bk, am, hu, hv, bd, fn]
   linear_combination cX r
  nlinarith [aH (cos r • u + sin r • v)]
 have bt : ∀ {u v : Am d}, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → ∀ t s : ℝ, |t - s| ≤ π →
    bp Y (cos t • u + sin t • v) (cos s • u + sin s • v) =
     af Y (t - s) := fun {u v} hu hv bd t s he => by
  have hy : inner ℝ (cos t • u + sin t • v) (cos s • u + sin s • v) = cos (t - s) := by
   have fn : inner ℝ v u = 0 := by rw [a5, bd]
   rw [cos_sub, bR, a7, a7]; simp only [aN, ar, bk, am, hu, hv, bd, fn]; ring
  rw [c2 (bv hu hv bd t) (bv hu hv bd s), hy]; rcases le_total 0 (t - s) with hnn | hnp
  · rw [iE hnn ((aJ hnn) ▸ he)]
  · rw [← cos_neg, iE (by linarith) (by linarith [(cx.mp he).1]), cR]
 have z : ∀ u v x : Am d, Hd (fun t : ℝ => bp Y (cos t • u + sin t • v) x)
    (sqrt (a9 d o) * inner ℝ (av Y o u v) (ao Y x)) 0 := fun u v x => by
  have hc : Hd (fun t : ℝ => cos t • u + sin t • v) v 0 := (((dg 0).smul_const u).add
    ((cg 0).smul_const v)).congr_deriv (by simp)
  have c3 : cos (0 : ℝ) • u + sin (0 : ℝ) • v = u := by simp
  unfold bp bz
  have hs := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => ((j6 (0 : ℝ) (l := eP (Y i))
    (c3.symm ▸ ((br (m := 1) (Y i)).differentiable a1 u).hasFDerivAt)
    hc).mul_const (eP (Y i) x))).div_const (c8 d n)
  refine (hs.congr_of_eventuallyEq (au fun t => by
   simp [Finset.sum_apply])).congr_deriv ?_
  rw [ck, eO, dotProduct, b1, ei]
  refine aQ rfl fun i _ => ?_
  simp only [av, ao]; rw [c3]; field_simp [g1.ne', c1.ne', (dh hn).ne']; rw [eF]
 have hf : ∀ p ∈ a3 d, ‖av Y o p.1 p.2‖ = 1 ∧ inner ℝ (ao Y p.1) (av Y o p.1 p.2) = 0 := by
  rintro ⟨u, v⟩ ⟨hu, hv, bd⟩
  have b0 : sqrt (a9 d o) * inner ℝ (av Y o u v) (ao Y u) = deriv (af Y) 0 :=
   (z u v u).unique (((cs.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq
    (by filter_upwards [fs (0 : ℝ) pi_pos] with t ht
        have dt : |t| < π := by simpa [Real.dist_eq] using ht
        simpa using bt hu hv bd t 0 (by simpa using dt.le)))
  have fk : inner ℝ (ao Y u) (av Y o u v) = 0 := by
   rw [a5]; rw [ho] at b0; exact (eR.mp b0).resolve_left c1.ne'
  have d1 : ∀ s : ℝ, |s| < π / 2 → sqrt (a9 d o) * inner ℝ (av Y o u v)
     (ao Y (cos s • u + sin s • v)) = -(deriv (af Y) s) := fun s hs => by
   have hz : (0 : ℝ) - s = -s := gM s
   have h2 : Hd (fun t : ℝ => af Y (t - s)) (deriv (af Y) (-s)) 0 := (de (0 : ℝ) (h₂ := af Y)
     (hz.symm ▸ (cs.differentiable (by simp) (-s)).hasDerivAt)
     ((be (0 : ℝ)).sub_const s)).congr_deriv (aX _)
   have hw : (fun t : ℝ => af Y (t - s)) =ᶠ[𝓝 0] fun t =>
     bp Y (cos t • u + sin t • v) (cos s • u + sin s • v) := by
    filter_upwards [fs (0 : ℝ) (cQ pi_pos)] with t ht
    have dt : |t| < π / 2 := by simpa [Real.dist_eq] using ht
    exact (bt hu hv bd t s (cx.mpr
     ⟨by linarith [(b5.mp dt).1, (b5.mp hs).2], by linarith [(b5.mp dt).2, (b5.mp hs).1]⟩)).symm
   have g0 : deriv (af Y) (-s) = -(deriv (af Y) s) := by
    have ha := (cs.differentiable (by simp) s).hasDerivAt
    have hb : Hd (fun r => af Y (-r)) (-(deriv (af Y) (-s))) s := (de s (h₂ := af Y)
      ((cs.differentiable (by simp) (-s)).hasDerivAt)
      (be s).neg).congr_deriv (by ring)
    simp_rw [cR] at hb; linarith [ha.unique hb]
   rw [← g0]; exact (z u v _).unique (h2.congr_of_eventuallyEq hw.symm)
  have hc : Hd (fun s : ℝ => cos s • u + sin s • v) v 0 := (((dg 0).smul_const u).add
    ((cg 0).smul_const v)).congr_deriv (by simp)
  have c3 : cos (0 : ℝ) • u + sin (0 : ℝ) • v = u := by simp
  have hl : Hd (fun s : ℝ => sqrt (a9 d o) * inner ℝ (av Y o u v) (ao Y (cos s • u + sin s • v)))
    (a9 d o * inner ℝ (av Y o u v) (av Y o u v)) 0 := by
   have hs := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => (((j6 (0 : ℝ) (l := eP (Y i))
     (c3.symm ▸ ((br (m := 1) (Y i)).differentiable a1 u).hasFDerivAt)
     hc).div_const (bL d n)).const_mul (av Y o u v i))).const_mul
    (sqrt (a9 d o))
   refine (hs.congr_of_eventuallyEq (au fun s => by
    simp [ao, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm])).congr_deriv ?_
   rw [b1, ck, eO, dotProduct, b1]
   refine aQ rfl fun i _ => ?_
   simp only [av]; rw [c3]; field_simp [g1.ne', c1.ne']; rw [sq_sqrt e2.le]; ring
  have hr : Hd (fun s : ℝ => -(deriv (af Y) s))
    (-(deriv (deriv (af Y)) 0)) 0 :=
   ((cc.mp (cs.of_le (show ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2.differentiable
    a1 0).hasDerivAt.neg
  have d2 := hl.unique (hr.congr_of_eventuallyEq (by
   filter_upwards [fs (0 : ℝ) (cQ pi_pos)] with s hs
   exact d1 s (by simpa [Real.dist_eq] using hs)))
  rw [lw hd hn hY, neg_neg, am] at d2; have hE : ‖av Y o u v‖ ^ 2 = 1 := jn e2.ne' (by linarith)
  exact ⟨by nlinarith [aH (av Y o u v)], fk⟩
 refine ⟨c0, fun hu hv => (cd _ _).trans (c2 hu hv), hf, fun u hu f4 => ?_⟩
 let θ := arccos (u 0); have eu := b5.mp f4; have eE : cos θ = u 0 := cos_arccos eu.1.le eu.2.le
 have dl : sin θ = sqrt (1 - u 0 ^ 2) := sin_arccos (u 0)
 have hsp : 0 < sin θ := by rw [dl]; exact bO.mpr (by nlinarith [aT (u 0)])
 have gn : inner ℝ (u - (u 0) • ab 0) (u - (u 0) • ab 0) = sin θ ^ 2 := by
  rw [ej, bU, bU, aN, ar, aN, ar, bk, am u, hu, bI, eX, dm, if_pos rfl, dl,
   sq_sqrt (by nlinarith)]; ring
 have e0 : inner ℝ (ab 0 : Am d) (u - (u 0) • ab 0) = 0 := by
  rw [bU, ar, bI, dm, if_pos rfl]; ring
 have hk : ‖ct u‖ = 1 := by
  have hsq : ‖ct u‖ ^ 2 = 1 := by
   have gs : inner ℝ (u - (u 0) • ab 0) (ab 0) = 0 := by
    rw [a5, e0]
   rw [← am, ct, bR, a7, a7, aN, ar, aN, ar, aN, ar, aN, ar, bk, dm, if_pos rfl, e0, gs, gn]
   simp only [bk]
   have hh : sin (arccos (u 0)) = sin θ ∧ cos (arccos (u 0)) = cos θ := ⟨rfl, rfl⟩
   rw [hh.1, hh.2]; field_simp [hsp.ne']; linear_combination eK θ
  nlinarith [aH (ct u)]
 have hA : inner ℝ u (ct u) = 0 := by
  rw [ct, a7, ar, ar, bU, ar, eX, am, hu]
  change -(sin θ) * u 0 + (cos θ / sin θ) * (1 ^ 2 - u 0 * u 0) = 0; rw [← eE]; field_simp [hsp.ne']
  linear_combination cos θ * (eK θ).symm
 refine ⟨hk, hA, fun v bd => ?_⟩
 by_cases hv0 : v = 0
 · subst hv0; rw [show av Y o u 0 = 0 by ext i; simp [av]]; simp
 · have hr : 0 < ‖v‖ := cO.mpr hv0; let w := ‖v‖⁻¹ • v
   have hx : ‖w‖ = 1 := by
    rw [aV, ai, ax (eU.mpr hr), bV hr.ne']
   have f2 : inner ℝ u w = 0 := by simp [w, inner_smul_right, bd]
   have ha : Hd (fun t : ℝ => cos t * u 0 + sin t * w 0) (w 0) 0 := (((dg 0).mul_const (u 0)).add
     ((cg 0).mul_const (w 0))).congr_deriv (by simp)
   have hp : cos (0 : ℝ) * u 0 + sin (0 : ℝ) * w 0 = u 0 := by simp
   have hm : Hd (fun t : ℝ => arccos (cos t * u 0 + sin t * w 0))
     (-(w 0) / sin θ) 0 :=
    (de (0 : ℝ) (h₂ := arccos) (hp.symm ▸ kj f4) ha).congr_deriv (by simp [← dl]; ring)
   have f3 : arccos (cos (0 : ℝ) * u 0 + sin (0 : ℝ) * w 0) = θ := by simp [θ]
   have h2 : Hd
     (fun t : ℝ => af Y (arccos (cos t * u 0 + sin t * w 0)))
     (deriv (af Y) θ * (-(w 0) / sin θ)) 0 :=
    de (0 : ℝ) (h₂ := af Y) (f3.symm ▸ (cs.differentiable (by simp) θ).hasDerivAt) hm
   have heq := (z u w (ab 0)).unique (h2.congr_of_eventuallyEq
    (au fun t => by
     dsimp only
     rw [c2 (bv hu hx f2 t) (aS 0), eX]; simp))
   have hq : inner ℝ (ct u) w = -(w 0) / sin θ := by
    rw [ct, bR, aN, aN, ej, aN, bk, bI, f2]
    change -(sin θ) * w 0 + (cos θ / sin θ) * (0 - u 0 * w 0) = -(w 0) / sin θ
    rw [← eE]; field_simp [hsp.ne']; linear_combination -(w 0) * eK θ
   have hsc : av Y o u v = ‖v‖ • av Y o u w := by
    ext i; simp only [av, w, bh, dd, aw]; field_simp [hr.ne']
   have hi : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hr.ne']
   have hg : inner ℝ (ct u) v = ‖v‖ * inner ℝ (ct u) w := by
    conv_lhs => rw [hi]; rw [ar]
   have gp : 0 < sqrt (a9 d o) := bO.mpr (gL (by omega) e1)
   have g2 : inner ℝ (av Y o u w) (ao Y (ab 0)) =
     deriv (af Y) θ * (-(w 0) / sin θ) / sqrt (a9 d o) :=
    (iB gp.ne').mpr (by linarith)
   rw [hsc, aN, bk, g2, hg, hq]; dsimp only [θ]; ring
private lemma lV {d w n : ℕ} (hd : 2 ≤ d) (bt : 1 ≤ w) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB w Y) {u r o : Am d}
  (hu : ‖u‖ = 1) (bd : inner ℝ u r = 0) (ae : inner ℝ u o = 0) :
  inner ℝ (av Y w u r) (av Y w u o) = inner ℝ r o := by
 have b0 := (i7 hd bt hn hY).2.2.1
 have z : ∀ v : Am d, inner ℝ u v = 0 → ‖av Y w u v‖ ^ 2 = ‖v‖ ^ 2 := fun v hv => by
  by_cases h0 : v = 0
  · subst h0; rw [show av Y w u 0 = 0 by ext i; simp [av]]; simp
  · have hr : 0 < ‖v‖ := cO.mpr h0
    have hsc : av Y w u v = ‖v‖ • av Y w u (‖v‖⁻¹ • v) := by
     ext i; simp only [av, bh, dd, aw]; field_simp [hr.ne']
    have bv : ‖‖v‖⁻¹ • v‖ = 1 := by
     rw [aV, ai, ax (eU.mpr hr), bV hr.ne']
    have cd : inner ℝ u (‖v‖⁻¹ • v) = 0 := by rw [ar, hv, bD]
    rw [hsc, aV, (b0 (u, ‖v‖⁻¹ • v) ⟨hu, bv, cd⟩).1, aX, ai, aT]
 have h1 := z r bd; have h2 := z o ae; have cR := z (r + o) (by rw [a7, bd, ae, di])
 rw [show av Y w u (r + o) = av Y w u r + av Y w u o by
   ext i; simp [av, map_add, add_div],
  ← am, ← am (r + o),
  bR, a7, a7, bR, a7,
  a7, a5 (av Y w u o), a5 o r] at cR
 have ha1 : inner ℝ (av Y w u r) (av Y w u r) = ‖r‖ ^ 2 := by
  rw [am, h1]
 have ha2 : inner ℝ (av Y w u o) (av Y w u o) = ‖o‖ ^ 2 := by
  rw [am, h2]
 have hc1 : inner ℝ (av Y w u o) (av Y w u r) = inner ℝ (av Y w u r) (av Y w u o) := a5 _ _
 have hc2 : inner ℝ o r = inner ℝ r o := a5 _ _; have hb1 : inner ℝ r r = ‖r‖ ^ 2 := am r
 have hb2 : inner ℝ o o = ‖o‖ ^ 2 := am o; linarith
private lemma lf {k n : ℕ} {A : Fin k → Fin n → ℝ}
  (cd : LinearIndependent ℝ A) :
  ∃ ι : Fin k → Fin n, (Matrix.of fun r s : Fin k => A r (ι s)).det ≠ 0 := by
 let o : Fin n → aa k := fun j => toLp 2 fun r => A r j; have hsp : span ℝ (range o) = ⊤ := by
  by_contra hne
  obtain ⟨w, cs, c0⟩ : ∃ w ∈ (span ℝ (range o))ᗮ, w ≠ 0 := by
   by_contra hall
   refine hne (Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun w hw => ?_))
   exact not_not.mp fun h0 => hall ⟨w, hw, h0⟩
  have hc : ∑ r : Fin k, w r • A r = 0 := funext fun j => by
   have h0 : inner ℝ (o j) w = 0 := by
    rw [a5]; exact (Submodule.mem_orthogonal' _ w).mp cs _ (Submodule.subset_span ⟨j, rfl⟩)
   simpa [o, PiLp.inner_apply, mul_comm] using h0
  exact c0 (by ext r; exact gP.mp cd _ hc r)
 obtain ⟨t, bv, z, ae⟩ := exists_linearIndependent ℝ (range o); rw [hsp] at z
 have _ : Finite t := (Set.toFinite (range o)).subset bv; let _ : Fintype t := Fintype.ofFinite t
 let bt : Module.Basis t ℝ (aa k) := Module.Basis.mk ae
  (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, z])
 let e : Fin k ≃ t := (Fintype.equivOfCardEq (by
  simpa [finrank_euclideanSpace] using (Module.finrank_eq_card_basis bt).symm)).symm
 choose ι cR using fun s : Fin k => bv (e s).2
 refine ⟨ι, fun h0 => ?_⟩
 obtain ⟨c, hc0, b0⟩ := la.mpr h0; have hs : ∑ s : Fin k, c s • (e s : aa k) = 0 := by
  ext r; have := dq b0 r; simp only [mulVec, dotProduct, ip, jy] at this
  simpa [← cR, o, mul_comm] using this
 have c1 : LinearIndependent ℝ (fun s : Fin k => (e s : aa k)) := ae.comp (fun s => e s) e.injective
 exact hc0 (funext fun s => gP.mp c1 c hs s)
private lemma ll {d n : ℕ}
  {M : aa d → Fin (d + 1) → Fin n → ℝ}
  (c0 : ∀ r i, ContDiffOn ℝ 1 (fun z => M z r i) (mB 0 1))
  (eu : ∀ z ∈ mB (0 : aa d) 1, LinearIndependent ℝ (fun r => M z r)) :
  gC n {a : Fin n → ℝ | ∃ z ∈ mB (0 : aa d) 1,
   ∀ r : Fin (d + 1), (∑ i, M z r i * a i) = 0} = 0 := by
 let B : Set (aa d) := mB 0 1; have hdn : d + 1 ≤ n := by
  simpa using (eu 0 (hG one_pos)).fintype_card_le_finrank
 let o (ι : Fin (d + 1) → Fin n) (z : aa d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r s => M z r (ι s)
 have cR : ∀ ι : Fin (d + 1) → Fin n, ∃ N : Set (aa n), Mz N ∧ aZ n N = 0 ∧
   {a : aa n | ∃ z ∈ B, (o ι z).det ≠ 0 ∧ ∀ r, (∑ i, M z r i * a i) = 0} ⊆ N :=
  fun ι => by
   by_cases c1 : Injective ι
   · let bd : Finset (Fin n) := Finset.univ \ Finset.univ.image ι
     have gs : bd.card = n - (d + 1) := by
      rw [Finset.card_sdiff_of_subset (kF _), gx, Finset.card_image_of_injective _ c1, gx, eL, eL]
     let w : Fin (n - (d + 1)) ≃ bd := (Fintype.equivFinOfCardEq (by simpa using gs)).symm
     let bt : aa (n - 1) → aa d := fun p => toLp 2 fun j : Fin d => p ⟨j.1, by omega⟩
     let dt : aa (n - 1) → Fin (n - (d + 1)) → ℝ := fun p t => p ⟨d + t.1, by omega⟩
     have ae : ContDiff ℝ 1 bt := (PiLp.continuousLinearEquiv 2 ℝ _).symm.contDiff.comp
       (contDiff_pi.mpr fun j : Fin d => dT ⟨j.1, by omega⟩)
     have cd : ContDiffOn ℝ 1 (fun z => (o ι z).det) B := by
      simp only [eH]
      refine fE fun σ _ => cC.mul ?_
      have e1 : ∀ T : Finset (Fin (d + 1)),
        ContDiffOn ℝ 1 (fun z => ∏ r ∈ T, M z (σ r) (ι r)) B := fun T => by
       refine Finset.induction_on T cC fun a T ha ih => ?_
       simp_rw [h7 ha]; exact (c0 (σ a) (ι a)).mul ih
      exact (e1 Finset.univ).congr fun _ _ => ic rfl fun _ _ => rfl
     let U : Set (aa (n - 1)) := {p | bt p ∈ B ∧ (o ι (bt p)).det ≠ 0}
     have g2 : IsOpen U := kJ.mpr fun p ⟨f3, hb⟩ => ky.mp (gy
       ((bo.preimage ae.continuous).mem_nhds f3)
       (((cd.continuousOn.continuousAt (bo.mem_nhds f3)).comp
        ae.continuous.continuousAt).eventually_ne hb))
     let c3 : aa (n - 1) → Fin (d + 1) → ℝ := fun p s =>
      -((o ι (bt p)).det)⁻¹ * ∑ r : Fin (d + 1), (o ι (bt p)).adjugate s r *
       ∑ t : Fin (n - (d + 1)), M (bt p) r (w t).1 * dt p t
     classical
     let G : aa (n - 1) → aa n := fun p => toLp 2 fun i : Fin n =>
      if h : ∃ s, ι s = i then c3 p h.choose
      else if hr : i ∈ bd then dt p (w.symm ⟨i, hr⟩) else 0
     have f2 : ContDiffOn ℝ 1 G U := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn
       (contDiffOn_pi.mpr fun i => ?_)
      by_cases h : ∃ s, ι s = i
      · simp only [dif_pos h, c3]
        refine (((cd.comp ae.contDiffOn fun p hp => hp.1).inv
         fun p hp => hp.2).neg).mul (fE fun r _ => ?_)
        have cs : ContDiffOn ℝ 1 (fun p => (o ι (bt p)).adjugate h.choose r) U := by
         simp only [Matrix.adjugate_apply, eH, ki]
         refine fE fun σ _ => cC.mul ?_
         have e1 : ∀ T : Finset (Fin (d + 1)), ContDiffOn ℝ 1
           (fun p => ∏ k ∈ T, (if σ k = r then (Pi.single h.choose (1 : ℝ) k)
            else M (bt p) (σ k) (ι k))) U := fun T => by
          refine Finset.induction_on T cC fun k T hk ih => ?_
          simp_rw [h7 hk]; refine ContDiffOn.mul ?_ ih
          by_cases dl : σ k = r
          · simp_rw [if_pos dl]; exact cC
          · simp_rw [if_neg dl]; exact (c0 (σ k) (ι k)).comp ae.contDiffOn fun p hp => hp.1
         exact (e1 Finset.univ).congr fun _ _ => ic rfl fun k _ => by
          by_cases dl : σ k = r <;> simp [o, dl]
        exact cs.mul (fE fun t _ => ((c0 r (w t).1).comp ae.contDiffOn fun p hp => hp.1).mul
          (dT ⟨d + t.1, by omega⟩).contDiffOn)
      · have hr : i ∈ bd := by simp [bd, h]
        simp only [dif_neg h, dif_pos hr]
        exact (dT ⟨d + (w.symm ⟨i, hr⟩).1, by omega⟩).contDiffOn
     obtain ⟨N, e0, fc, eF⟩ := exists_measurable_superset_of_null (lj (by omega : n - 1 < n) g2 f2)
     refine ⟨N, fc, fg eF, fun a ⟨z, hz, c2, eE⟩ => e0 ?_⟩
     let p : aa (n - 1) := toLp 2 fun k : Fin (n - 1) =>
      if hk : k.1 < d then z ⟨k.1, hk⟩ else a (w ⟨k.1 - d, by omega⟩).1
     have fk : bt p = z := by ext j; simp [bt, p, j.2]
     have fp : ∀ t : Fin (n - (d + 1)), dt p t = a (w t).1 := fun t => by
      simp [dt, p, show ¬(d + t.1 < d) by omega]
     refine ⟨p, ⟨by rwa [fk], by rwa [fk]⟩, ?_⟩
     have fn : (o ι z).mulVec (fun s => a (ι s)) =
       -(fun r => ∑ t : Fin (n - (d + 1)), M z r (w t).1 * a (w t).1) := by
      ext r; have hr0 := eE r
      rw [show (Finset.univ : Finset (Fin n)) = Finset.univ.image ι ∪ bd by
        ext i; simp [bd],
       Finset.sum_union Finset.disjoint_sdiff,
       Finset.sum_image fun _ _ _ _ h => c1 h,
       show (∑ i ∈ bd, M z r i * a i) = ∑ t : Fin (n - (d + 1)), M z r (w t).1 * a (w t).1 by
        rw [← Finset.sum_attach bd]
        exact Fintype.sum_equiv w.symm _ _ fun _ => by simp] at hr0
      simp only [mulVec, dotProduct, o, ip, Pi.neg_apply]; linarith
     have cs := a4 (o ι z).adjugate.mulVec fn; rw [kq, kA, kE, kN, Matrix.mulVec_neg] at cs; ext i
     by_cases h : ∃ s, ι s = i
     · have f4 := dq cs h.choose
       simp only [Pi.smul_apply, aw, Pi.neg_apply, mulVec, dotProduct] at f4
       have g0 : G p i = c3 p h.choose := by simp only [G, dif_pos h]
       rw [g0]; dsimp only [c3]; rw [fk]; simp_rw [fp]
       conv_rhs => rw [← h.choose_spec]
       field_simp [c2]; linarith
     · have hr : i ∈ bd := by simp [bd, h]
       simp [G, dif_neg h, dif_pos hr, fp]
   · refine ⟨∅, MeasurableSet.empty, measure_empty, fun a ⟨z, _, c2, _⟩ => c2 ?_⟩
     obtain ⟨b0, bv, eE, gn⟩ : ∃ b0 bv, ι b0 = ι bv ∧ b0 ≠ bv := by
      by_contra hall
      exact c1 fun b0 bv h => Classical.not_not.mp fun gp => hall ⟨b0, bv, h, gp⟩
     exact Matrix.det_zero_of_column_eq gn fun r => by simp [o, eE]
 choose N fc eF e2 using cR
 refine gu (t := (bG n) ⁻¹' (⋃ ι, N ι)) (fun a ⟨z, hz, hr⟩ => ?_) ?_
 · obtain ⟨ι, g1⟩ := lf (eu z hz); exact fD.mpr ⟨ι, e2 ι ⟨z, hz, g1, hr⟩⟩
 · rw [← cW (bG n).measurable (MeasurableSet.iUnion fc)]; exact measure_iUnion_null eF
private lemma ae_regular_harm {d bt n : ℕ} (hd : 3 ≤ d) (c0 : 1 ≤ bt) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB bt Y) :
  ∀ᵐ a ∂gC n, ∀ x ∈ sD d, (∑ i, a i * eP (Y i) x) = 0 →
   aL (fun y => ∑ i, a i * eP (Y i) y) x ≠ 0 := by
 obtain ⟨cR, _, g0, _⟩ := i7 (by omega) c0 hn hY; have d2 : 0 < bL d n := jH hn
 have c2 : 0 < sqrt (a9 d bt) := bO.mpr (gL (by omega) c0)
 have cd : ∀ Q : Am d ≃ₗᵢ[ℝ] Am d, gC n {a : Fin n → ℝ | ∃ z ∈ mB (0 : aa d) 1,
    (∑ i, a i * eP (Y i) (Q (bg 1 z))) = 0 ∧
    aL (fun y => ∑ i, a i * eP (Y i) y) (Q (bg 1 z)) = 0} = 0 := fun Q => by
  let B : Set (aa d) := mB 0 1; let Ψ : aa d → Am d := fun z => Q (bg 1 z)
  obtain ⟨_, _, o, _, c1, _⟩ := kw Q; have bd : ContDiffOn ℝ 2 Ψ B := by
   refine Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (dI (cC.mul fun u hu => ?_) eN)
   have gp : ‖u‖ < 1 := by simpa [B] using hu
   have hsq : (fun w : aa d => 1 - ‖w‖ ^ 2) = fun w => 1 - ∑ i : Fin d, (w i) ^ 2 := by
    ext w; simp [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
   rw [show (fun w : aa d => sqrt (1 - ‖w‖ ^ 2)) = fun w => sqrt (1 - ∑ i : Fin d, (w i) ^ 2) from
     funext fun w => by rw [dq hsq w]]
   exact (contDiffAt_sqrt (by rw [← dq hsq u]; nlinarith [aH u])).comp_contDiffWithinAt u
    ((cC.sub (fE fun i _ => ((dT i).pow 2).contDiffOn)) u hu)
  have bv : ∀ z ∈ B, ∀ j : Fin d, inner ℝ (Ψ z) (fderiv ℝ Ψ z (ab j)) = 0 := fun z hz j => by
    have eF := ((bd.of_le iG).differentiableOn a1).differentiableAt (bo.mem_nhds hz)
    have h1 := (i0 eF.hasFDerivAt).fderiv
    have hc : fderiv ℝ (fun w => inner ℝ (Ψ w) (Ψ w)) z = 0 :=
     ((ie (1 : ℝ) z).congr_of_eventuallyEq (by
      filter_upwards [bo.mem_nhds hz] with w hw
      rw [am, o w hw, bM])).fderiv
    have h0 := a4 (fun L : aa d →L[ℝ] ℝ => L (ab j)) (h1.symm.trans hc)
    change (2 : ℝ) * inner ℝ (Ψ z) (fderiv ℝ Ψ z (ab j)) = 0 at h0; linarith
  let M : aa d → Fin (d + 1) → Fin n → ℝ := fun z r i =>
   cases (eP (Y i) (Ψ z)) (fun j => fderiv ℝ (eP (Y i)) (Ψ z) (fderiv ℝ Ψ z (ab j))) r
  have e0 : ∀ r i, ContDiffOn ℝ 1 (fun z => M z r i) B := fun r i =>
   cases ((br (m := 1) (Y i)).comp_contDiffOn (bd.of_le iG))
    (fun j => by
     have d1 : ContDiffOn ℝ 1 (fun z => fderiv ℝ Ψ z (ab j)) B :=
      (ContinuousLinearMap.apply ℝ _ (ab j)).contDiff.comp_contDiffOn
       (bd.fderiv_of_isOpen bo le_rfl)
     change ContDiffOn ℝ 1 (fun z => fderiv ℝ (eP (Y i)) (Ψ z) (fderiv ℝ Ψ z (ab j))) B
     simp_rw [kk]
     exact fE fun k _ => ((dT k).comp_contDiffOn d1).mul
      ((br (m := 1) _).comp_contDiffOn (bd.of_le iG))) r
  have fk : ∀ z ∈ B, LinearIndependent ℝ (fun r => M z r) := fun z hz => by
   refine gP.mpr fun c hc => ?_
   let v : Am d := ∑ j : Fin d, c j.succ • fderiv ℝ Ψ z (ab j)
   have eu : inner ℝ (Ψ z) v = 0 := by simp [v, inner_sum, inner_smul_right, bv z hz]
   have cs : (c 0 * bL d n) • ao Y (Ψ z) + (bL d n * sqrt (a9 d bt)) • av Y bt (Ψ z) v = 0 := by
    ext i; have hi := dq hc i
    simp only [gz, Pi.smul_apply, aw, jy, kL, M, Fin.cases_zero, Fin.cases_succ] at hi
    simp only [jw, dd, aw, PiLp.zero_apply, ao, av, v, cD, bh]
    field_simp [d2.ne', c2.ne']; linarith
   have hb : inner ℝ (ao Y (Ψ z)) (av Y bt (Ψ z) v) = 0 := by
    by_cases hv0 : v = 0
    · rw [hv0, show av Y bt (Ψ z) 0 = 0 by ext i; simp [av], inner_zero_right]
    · have hr : 0 < ‖v‖ := cO.mpr hv0
      have he : ‖‖v‖⁻¹ • v‖ = 1 := by
       rw [aV, ai, ax (eU.mpr hr), bV hr.ne']
      rw [show av Y bt (Ψ z) v = ‖v‖ • av Y bt (Ψ z) (‖v‖⁻¹ • v) by
        ext i; simp only [av, bh, dd, aw]
        field_simp [hr.ne'],
       ar, (g0 (Ψ z, ‖v‖⁻¹ • v) ⟨o z hz, he, by rw [ar, eu, bD]⟩).2, bD]
   have hc0 : c 0 = 0 := by
    have h0 := a4 (inner ℝ (ao Y (Ψ z))) cs
    rw [a7, ar, ar, am, cR _ (o z hz), hb, inner_zero_right] at h0
    exact (eR.mp (by linarith : c 0 * bL d n = 0)).resolve_right d2.ne'
   have hv0 : v = 0 := by
    rw [hc0, ff, d3, dM] at cs; have h0 := lV (by omega) c0 hn hY (o z hz) eu eu
    rw [(smul_eq_zero.mp cs).resolve_left (bE d2 c2).ne', js, am] at h0
    exact gJ.mp (by nlinarith [aH v])
   exact fun r => cases hc0 (fun j => by
    have eE : fderiv ℝ Ψ z (∑ k : Fin d, c k.succ • ab k) = fderiv ℝ Ψ z 0 := by
     simpa [v, _root_.map_sum, map_smul] using hv0
    simpa [aD] using a4 (fun w : aa d => w j) (c1 z hz eE)) r
  refine gu (fun a ⟨z, hz, ha, hg⟩ => show ∃ z ∈ B, ∀ r : Fin (d + 1), (∑ i, M z r i * a i) = 0 from
    ⟨z, hz, fun r => cases (by simpa [M, mul_comm] using ha) (fun j => by
                               have dt := gW (fun y => ∑ i, a i * eP (Y i) y) (bv z hz j)
                               rw [hg, js] at dt
                               have hd := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
                                (((br (m := 1) (Y i)).differentiable a1
                                 (Ψ z)).hasFDerivAt.const_mul (a i))
                               rw [(hd.congr_of_eventuallyEq (au fun y => by
                                simp [Finset.sum_apply])).fderiv] at dt
                               simpa [M, _root_.sum_apply, mul_comm] using dt.symm) r⟩)
   (ll e0 fk)
 choose Qpos c3 using fun k : Fin (d + 1) => cy (aS 0) (aS (k := d + 1) k)
 choose Qneg dl using fun k : Fin (d + 1) => cy (aS 0)
  (show ‖-(ab k : Am d)‖ = 1 by rw [norm_neg, aS])
 have fn : ∀ k : Fin (d + 1), ∀ᵐ a ∂gC n, ¬∃ z ∈ mB (0 : aa d) 1,
    (∑ i, a i * eP (Y i) (Qpos k (bg 1 z))) = 0 ∧
    aL (fun y => ∑ i, a i * eP (Y i) y) (Qpos k (bg 1 z)) = 0 :=
  fun k => er.mpr (by simpa only [Classical.not_not] using cd (Qpos k))
 have fc : ∀ k : Fin (d + 1), ∀ᵐ a ∂gC n, ¬∃ z ∈ mB (0 : aa d) 1,
    (∑ i, a i * eP (Y i) (Qneg k (bg 1 z))) = 0 ∧
    aL (fun y => ∑ i, a i * eP (Y i) y) (Qneg k (bg 1 z)) = 0 :=
  fun k => er.mpr (by simpa only [Classical.not_not] using cd (Qneg k))
 filter_upwards [eventually_all.mpr fn, eventually_all.mpr fc] with a gn hf
 intro x hx f2 f3; have f4 : ‖x‖ = 1 := by simpa [sD, sphere] using hx
 obtain ⟨k, g1⟩ : ∃ k : Fin (d + 1), x k ≠ 0 := by
  by_contra hall
  have gs : x = 0 := by ext k; exact Classical.not_not.mp fun h => hall ⟨k, h⟩
  simp [gs] at f4
 have b0 : ∀ Q : Am d ≃ₗᵢ[ℝ] Am d, 0 < inner ℝ (Q (ab 0)) x →
   ∃ z ∈ mB (0 : aa d) 1, Q (bg 1 z) = x := fun Q fp => by
  let y := Q.symm x; have e2 : 0 < y 0 := by
   rw [← bI 0 y, ← Q.inner_map_map, Q.apply_symm_apply]; exact fp
  have hsq := co (y 0) (as y); rw [b8, Q.symm.norm_map, f4, bM] at hsq
  refine ⟨as y, by
   simpa using g3 2 ci (by nlinarith [sq_pos_of_pos e2] : ‖as y‖ ^ 2 < 1 ^ 2), ?_⟩
  rw [show bg 1 (as y) = y by
   rw [bg, b4, show 1 - ‖as y‖ ^ 2 = y 0 ^ 2 by linarith, cF e2.le, b8], Q.apply_symm_apply]
 rcases lt_or_gt_of_ne g1 with gp | hgt
 · obtain ⟨z, hz, rfl⟩ := b0 (Qneg k)
    (by rw [dl k, inner_neg_left, bI]; linarith)
   exact hf k ⟨z, hz, f2, f3⟩
 · obtain ⟨z, hz, rfl⟩ := b0 (Qpos k) (by rw [c3 k, bI]; exact hgt); exact gn k ⟨z, hz, f2, f3⟩
/-! ### Section 3. Gaussian projections, sample trispectrum, and exact Kac-Rice covariance -/
private lemma lp {n k : ℕ} (o : k ≤ n) :
  Measure.map (fun x : Fin n → ℝ => fun j : Fin k => x ⟨j.1, bj j.2 o⟩)
   (gC n) = gC k := by
 let z : Measure ℝ := gR 0 1; have h1 : z univ = 1 := iy
 refine (Measure.pi_eq fun t ht => ?_).symm
 let t' : Fin n → Set ℝ := fun i => if h : i.1 < k then t ⟨i.1, h⟩ else univ
 have w : (fun x : Fin n → ℝ => fun j : Fin k => x ⟨j.1, bj j.2 o⟩) ⁻¹'
   Set.univ.pi t = Set.univ.pi t' := Set.ext fun x => by
  simp only [il, Set.mem_univ_pi, t']
  exact ⟨fun h i => by split_ifs with hi; exacts [h ⟨i.1, hi⟩, trivial],
   fun h j => by simpa [dif_pos j.2] using h ⟨j.1, bj j.2 o⟩⟩
 have r : Ms (fun x : Fin n → ℝ => fun j : Fin k => x ⟨j.1, bj j.2 o⟩) :=
  measurable_of_coordinates fun j : Fin k => bT (⟨j.1, bj j.2 o⟩ : Fin n)
 rw [cW r (kn ht), w, gC, gaussianCoefficients, Measure.pi_pi]
 let bt : Fin k ↪ Fin n := ⟨fun j => ⟨j.1, bj j.2 o⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
 rw [← Finset.prod_subset (kF (Finset.univ.map bt)) (fun i _ hi => by
  have bd : ¬ i.1 < k := fun hk => hi (Finset.mem_map.mpr ⟨⟨i.1, hk⟩, fB _, rfl⟩)
  change z (t' i) = 1; simp [t', dif_neg bd, h1]), Finset.prod_map]
 refine ic rfl fun j _ => ?_
 change z (if h : j.1 < k then t ⟨j.1, h⟩ else univ) = z (t j); rw [dif_pos j.2]
private lemma lg {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (aa n)) :
  Measure.map (fun a : Fin n → ℝ => fun r : Fin n => ∑ i : Fin n, a i * b r i)
   (gC n) = gC n := by
 have ae : (fun a : Fin n → ℝ => fun r : Fin n => ∑ i : Fin n, a i * b r i) =
   (bG n).symm ∘ b.repr ∘ bG n := funext fun a => funext fun r => by
  change (∑ i, a i * b r i) = (b.repr (bG n a)) r; rw [b.repr_apply_apply, ck]
  exact aQ rfl fun i _ => by simp [bG]
 have o : Ms (bG n) := (bG n).measurable
 have w : Ms (b.repr : aa n → aa n) := b.repr.continuous.measurable
 have z : Ms (bG n).symm := (bG n).symm.measurable
 rw [ae, ← cY z (w.comp o), ← cY w o, show Measure.map (bG n) (gC n) = aZ n from rfl, gd b.repr,
  show aZ n = Measure.map (bG n) (gC n) from rfl,
  cY z o,
  show ((bG n).symm : aa n → Fin n → ℝ) ∘ bG n = id from
   funext fun a => (bG n).symm_apply_apply a, Measure.map_id]
private lemma lO {n k : ℕ} {q : Fin k → aa n} (hq : Orthonormal ℝ q) :
  ∃ (z : k ≤ n) (b : OrthonormalBasis (Fin n) ℝ (aa n)), ∀ j : Fin k, b ⟨j.1, bj j.2 z⟩ = q j := by
 have z : k ≤ n := by
  simpa [finrank_euclideanSpace] using hq.linearIndependent.fintype_card_le_finrank
 let s : Set (Fin n) := {i | i.1 < k}
 let v : Fin n → aa n := fun i => if h : i.1 < k then q ⟨i.1, h⟩ else 0
 have hv : Orthonormal ℝ (fun x : s => v x.1) := eY.mpr fun ⟨r, w⟩ ⟨o, h₂⟩ => by
   have h := eY.mp hq ⟨r.1, w⟩ ⟨o.1, h₂⟩; have h1 : v r = q ⟨r.1, w⟩ := dif_pos w
   have h2 : v o = q ⟨o.1, h₂⟩ := dif_pos h₂; change inner ℝ (v r) (v o) = _
   rw [h1, h2, h]; by_cases he : r.1 = o.1 <;> simp [Subtype.ext_iff, Fin.ext_iff, he]
 obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
  (𝕜 := ℝ) (E := aa n) (ι := Fin n) (v := v) (s := s)
  (gZ (𝕜 := ℝ) (ι := Fin n)) hv
 exact ⟨z, b, fun j => (hb ⟨j.1, bj j.2 z⟩ j.2).trans (dif_pos j.2)⟩
private lemma f6 {n k : ℕ} {q : Fin k → aa n}
  (hq : Orthonormal ℝ q) :
  Measure.map (fun a : Fin n → ℝ => fun j : Fin k => ∑ i : Fin n, a i * q j i)
   (gC n) = gC k := by
 obtain ⟨o, b, z⟩ := lO hq
 have h1 : Ms (fun x : Fin n → ℝ => fun j : Fin k => x ⟨j.1, bj j.2 o⟩) :=
  measurable_of_coordinates fun j : Fin k => bT (⟨j.1, bj j.2 o⟩ : Fin n)
 have h2 : Ms (fun a : Fin n → ℝ => fun r : Fin n => ∑ i : Fin n, a i * b r i) :=
  measurable_of_coordinates fun _ => cV _ fun i _ => (bT i).mul_const _
 have w : (fun a : Fin n → ℝ => fun j : Fin k => ∑ i : Fin n, a i * q j i) =
   (fun x : Fin n → ℝ => fun j : Fin k => x ⟨j.1, bj j.2 o⟩) ∘
    (fun a : Fin n → ℝ => fun r : Fin n => ∑ i : Fin n, a i * b r i) :=
  funext fun a => funext fun j => by dsimp only [Function.comp_apply]; rw [z j]
 rw [w, ← cY h1 h2, lg b, lp o]
private noncomputable def ag (z : ℝ) : ℝ := z ^ 4 - 6 * z ^ 2 + 3
private lemma jb (f : ℝ → ℝ) :
  (∫ z, f z ∂gR 0 1) = (sqrt (2 * π))⁻¹ * ∫ z : ℝ, exp (-(z ^ 2 / 2)) * f z := by
 rw [gR, iS 0 a1, integral_withDensity_eq_integral_toReal_smul (i2 0 1) (au fun _ => b7)]
 rw [← aG]; refine a4 (integral volume) (funext fun z => ?_)
 rw [gaussianPDF, eg (gaussianPDFReal_nonneg 0 1 z), gaussianPDFReal_def]
 simp only [NNReal.coe_one, aX, cv, aw]; ring
private lemma gA (m : ℕ) :
  Integrable (fun z : ℝ => |z| ^ m) (gR 0 1) ∧ (∫ z, |z| ^ m ∂gR 0 1) =
    (2 : ℝ) ^ ((m : ℝ) / 2) * Gamma (((m : ℝ) + 1) / 2) / sqrt π := by
 have o : (0 : ℝ) < sqrt 2 := bO.mpr cb
 have r : (∫⁻ z in Ioi (0 : ℝ), ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m)) =
   ofReal ((2 : ℝ) ^ (((m : ℝ) - 1) / 2) * Gamma (((m : ℝ) + 1) / 2)) := by
  have ae : (fun u : ℝ => sqrt 2 * u) '' Ioi 0 = Ioi 0 := by
   ext z; simp only [mem_image, mem_Ioi]
   exact ⟨fun ⟨u, hu, he⟩ => he ▸ bE o hu, fun hz => ⟨z / sqrt 2, cj hz o, ir _ o.ne'⟩⟩
  rw [← ae, lintegral_image_eq_lintegral_abs_deriv_mul a6 (f := fun u : ℝ => sqrt 2 * u)
   (fun u _ => (((be u).const_mul (sqrt 2)).congr_deriv
    (aX _)).hasDerivWithinAt) (mul_right_injective₀ o.ne').injOn,
   bn a6 fun u (hu : 0 < u) => show
    ofReal |sqrt 2| * ofReal (exp (-((sqrt 2 * u) ^ 2 / 2)) * |sqrt 2 * u| ^ m) =
    ofReal (sqrt 2 ^ (m + 1)) * ofReal (u ^ (m : ℝ) * exp (-(u ^ 2))) by
    rw [ax o, ax (bE o hu), bq, sq_sqrt ep, ft _ fY, bq, ← a8 o.le,
     ← a8 (by positivity), bw, fZ]; congr 1; ring,
   dG _ (by fun_prop),
   gV (by linarith [cp (α := ℝ) m]),
   ← a8 (by positivity), fV, ← bw,
   ← dn ep]
  congr 1; push_cast
  rw [show (2 : ℝ) ^ ((1 : ℝ) / 2 * ((m : ℝ) + 1)) * (Gamma (((m : ℝ) + 1) / 2) / 2) =
   ((2 : ℝ) ^ (((m : ℝ) + 1) / 2) * (2 : ℝ) ^ (-(1 : ℝ))) * Gamma (((m : ℝ) + 1) / 2) by
    rw [dY ep, jz, show (1 : ℝ) / 2 * ((m : ℝ) + 1) = ((m : ℝ) + 1) / 2 by ring]; ring, ← cM cb]
  congr 2; ring
 have w : (∫⁻ z : ℝ, ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m)) =
   ofReal ((2 : ℝ) ^ (((m : ℝ) + 1) / 2) * Gamma (((m : ℝ) + 1) / 2)) := by
  have bt : (∫⁻ z in (Ioi (0 : ℝ))ᶜ, ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m)) =
    ∫⁻ z in Ioi (0 : ℝ), ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m) := by
   have h1 : (∫⁻ z in (Ioi (0 : ℝ))ᶜ, ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m)) =
     ∫⁻ z in Iio (0 : ℝ), ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m) := by
    rw [Set.compl_Ioi]; exact kG Iio_ae_eq_Iic.symm
   rw [h1, ← bZ measurableSet_Iio,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
     (kp (by fun_prop) measurableSet_Iio),
    ← bZ a6]
   exact df fun z => by
    by_cases hz : 0 < z
    · rw [bQ (show -z ∈ Iio (0 : ℝ) from neg_lt_zero.mpr hz),
       bQ (show z ∈ Ioi (0 : ℝ) from hz), neg_sq, abs_neg]
    · rw [b6 (show -z ∉ Iio (0 : ℝ) by simp; linarith), b6 (show z ∉ Ioi (0 : ℝ) from hz)]
  have hp : 0 ≤ (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * Gamma (((m : ℝ) + 1) / 2) :=
   aW (by positivity) (cJ (by positivity)).le
  rw [← lintegral_add_compl _ a6, bt, r, ← ENNReal.ofReal_add hp hp,
   ← two_mul, ← aR, show (2 : ℝ) * (2 : ℝ) ^ (((m : ℝ) - 1) / 2) =
    (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((m : ℝ) - 1) / 2) by simp, ← cM cb]
  congr 3; ring
 have bd : (∫⁻ z, ofReal (|z| ^ m) ∂gR 0 1) =
   ofReal ((2 : ℝ) ^ ((m : ℝ) / 2) * Gamma (((m : ℝ) + 1) / 2) / sqrt π) := by
  rw [gR, iS 0 a1, jN _ (i2 0 1) (by fun_prop)]; dsimp only [Pi.mul_apply]
  rw [show (fun z : ℝ => gaussianPDF 0 1 z * ofReal (|z| ^ m)) = fun z =>
    ofReal ((sqrt (2 * π))⁻¹) * ofReal (exp (-(z ^ 2 / 2)) * |z| ^ m) from funext fun z => by
    rw [gaussianPDF_def, gaussianPDFReal_def]; simp only [NNReal.coe_one, aX, cv]
    rw [a8 (by positivity), aR, ← a8 (by positivity)]; congr 2; ring,
   dG _ (by fun_prop), w, ← a8 (by positivity)]
  congr 1; rw [sqrt_mul ep, mul_inv,
   show (2 : ℝ) ^ (((m : ℝ) + 1) / 2) = (2 : ℝ) ^ ((m : ℝ) / 2) * sqrt 2 by
    rw [fV, ← cM cb]; congr 1; ring]
  field_simp [o.ne', (bO.mpr pi_pos).ne']
 refine ⟨⟨(bl.pow m).aestronglyMeasurable, (ea _).mpr
  (lt_of_eq_of_lt (df fun z => by
   simp [Real.norm_eq_abs]) (bd.trans_lt b7))⟩, ?_⟩
 rw [cH (au fun z : ℝ => bc (ay z) m)
  (by fun_prop), bd, eg (bC (aW (by positivity) (cJ (by positivity)).le) (fX _))]
private lemma bY (m : ℕ) :
  Integrable (fun z : ℝ => z ^ m) (gR 0 1) :=
 (gA m).1.mono' (bm.pow m).aestronglyMeasurable
  (au fun z => by simp)
private lemma da :
  Integrable (fun z : ℝ => ag z ^ 2) (gR 0 1) := by
 rw [show (fun z : ℝ => ag z ^ 2) = fun z =>
  ((z ^ 8 - 12 * z ^ 6) + (42 * z ^ 4 - 36 * z ^ 2)) + 9 from funext fun z => by unfold ag; ring]
 exact (((bY 8).sub ((bY 6).const_mul 12)).add
  (((bY 4).const_mul 42).sub ((bY 2).const_mul 36))).add (aY 9)
private lemma gB :
  (∀ k : ℕ, (∫ z : ℝ, z ^ (2 * k + 1) ∂gR 0 1) = 0) ∧
  (∫ z : ℝ, z ^ 2 ∂gR 0 1) = 1 ∧
  (∫ z : ℝ, z ^ 4 ∂gR 0 1) = 3 ∧
  (∫ z : ℝ, z ^ 6 ∂gR 0 1) = 15 ∧
  (∫ z : ℝ, z ^ 8 ∂gR 0 1) = 105 ∧
  (∫ z : ℝ, |z| ∂gR 0 1) = sqrt (2 / π) ∧
  (∫ z : ℝ, |z| * z ^ 2 ∂gR 0 1) = 2 * sqrt (2 / π) ∧
  (∫ z : ℝ, |z| * z ^ 4 ∂gR 0 1) = 8 * sqrt (2 / π) := by
 have bt := fun m => (gA m).2
 have b0 : ∀ k : ℕ, (∫ z : ℝ, z ^ (2 * k + 1) ∂gR 0 1) = 0 := fun k => by
  rw [jb]; have hn := kt (fun z : ℝ => exp (-(z ^ 2 / 2)) * z ^ (2 * k + 1)) volume
  have bd : ∀ z : ℝ, exp (-((-z) ^ 2 / 2)) * (-z) ^ (2 * k + 1) =
    -(exp (-(z ^ 2 / 2)) * z ^ (2 * k + 1)) := fun z => by
   rw [neg_sq, Odd.neg_pow ⟨k, rfl⟩, mul_neg]
  simp_rw [bd, gK] at hn
  rw [show (∫ z : ℝ, exp (-(z ^ 2 / 2)) * z ^ (2 * k + 1)) = 0 by linarith, bD]
 have hsp : (sqrt π) ≠ 0 := (bO.mpr pi_pos).ne'
 have hg32 : Gamma (3 / 2 : ℝ) = 1 / 2 * sqrt π := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, dp (by norm_num), Gamma_one_half_eq]
 have w : Gamma (5 / 2 : ℝ) = 3 / 4 * sqrt π := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, dp (by norm_num), hg32]; ring
 have ae : Gamma (7 / 2 : ℝ) = 15 / 8 * sqrt π := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, dp (by norm_num), w]; ring
 have bv : Gamma (9 / 2 : ℝ) = 105 / 16 * sqrt π := by
  rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, dp (by norm_num), ae]; ring
 have r : ∀ k : ℕ, (∫ z : ℝ, z ^ (2 * k) ∂gR 0 1) =
   (2 : ℝ) ^ k * Gamma (((2 * k : ℕ) + 1 : ℝ) / 2) / sqrt π := fun k => by
  rw [show (fun z : ℝ => z ^ (2 * k)) = fun z => |z| ^ (2 * k) from
   funext fun z => by rw [cw, cw, aT], bt (2 * k), ← bw 2 k]
  congr 3; push_cast; ring
 have o : ∀ k : ℕ, (∫ z : ℝ, |z| * z ^ (2 * k) ∂gR 0 1) =
   (2 : ℝ) ^ k * Gamma ((k : ℝ) + 1) * sqrt (2 / π) := fun k => by
  rw [show (fun z : ℝ => |z| * z ^ (2 * k)) = fun z => |z| ^ (2 * k + 1) from
   funext fun z => by rw [fZ, cw, cw, aT], bt (2 * k + 1),
   sqrt_div cb.le, fV (2 : ℝ), ← bw 2 k]
  rw [show (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 by push_cast; ring,
   show ((((2 * k + 1 : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 by push_cast; ring,
   cM cb]; ring
 refine ⟨b0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · rw [r 1]; norm_num [hg32]; field_simp [hsp]
 · rw [r 2]; norm_num [w]; field_simp [hsp]
 · rw [r 3]; norm_num [ae]; field_simp [hsp]
 · rw [r 4]; norm_num [bv]; field_simp [hsp]
 · simpa [Gamma_one] using o 0
 · simpa [show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two] using o 1
 · rw [o 2]; push_cast; rw [dp cb.ne', Gamma_two]; ring
private lemma es {n : ℕ} {v : aa n} (hv : ‖v‖ = 1) :
  Measure.map (fun a : Fin n → ℝ => ∑ i, a i * v i) (gC n) = gR 0 1 := by
 have r := f6 (k := 1) (q := fun _ => v)
  (eY.mpr fun i j => by
   fin_cases i; fin_cases j; simp [hv])
 have o := (measurePreserving_eval (fun _ : Fin 1 => gR 0 1) 0).map_eq
 change Measure.map _ (gC 1) = _ at o; rw [← o, ← r, cY (bT 0) (by fun_prop)]; rfl
private lemma i1 (μ o : ℝ) :
  (∫ w : ℝ, ag (μ + o * w) ∂gR 0 1) = μ ^ 4 - 6 * (1 - o ^ 2) * μ ^ 2 + 3 * (1 - o ^ 2) ^ 2 := by
 obtain ⟨r, h2, h4, _, _, _, _, _⟩ := gB; have bv : Integrable (fun w : ℝ => w) (gR 0 1) := by
  simpa using bY 1
 have z : (fun w : ℝ => ag (μ + o * w)) = fun w =>
  ((μ ^ 4 - 6 * μ ^ 2 + 3) + (4 * μ ^ 3 * o - 12 * μ * o) * w) +
   ((6 * μ ^ 2 * o ^ 2 - 6 * o ^ 2) * w ^ 2 + 4 * μ * o ^ 3 * w ^ 3) +
   o ^ 4 * w ^ 4 := funext fun w => by unfold ag; ring
 have ae := (aY (μ ^ 4 - 6 * μ ^ 2 + 3)).add (bv.const_mul (4 * μ ^ 3 * o - 12 * μ * o))
 have bd := ((bY 2).const_mul (6 * μ ^ 2 * o ^ 2 - 6 * o ^ 2)).add
  ((bY 3).const_mul (4 * μ * o ^ 3))
 have bt := b9 (f := fun w => (μ ^ 4 - 6 * μ ^ 2 + 3) + (4 * μ ^ 3 * o - 12 * μ * o) * w)
  (g := fun w => (6 * μ ^ 2 * o ^ 2 - 6 * o ^ 2) * w ^ 2 + 4 * μ * o ^ 3 * w ^ 3) ae bd
 have cd := b9 (f := fun _ : ℝ => μ ^ 4 - 6 * μ ^ 2 + 3)
  (g := fun w => (4 * μ ^ 3 * o - 12 * μ * o) * w)
  (aY (μ ^ 4 - 6 * μ ^ 2 + 3)) (bv.const_mul (4 * μ ^ 3 * o - 12 * μ * o))
 have cs := b9 (f := fun w => (6 * μ ^ 2 * o ^ 2 - 6 * o ^ 2) * w ^ 2)
  (g := fun w => 4 * μ * o ^ 3 * w ^ 3)
  ((bY 2).const_mul (6 * μ ^ 2 * o ^ 2 - 6 * o ^ 2))
  ((bY 3).const_mul (4 * μ * o ^ 3))
 rw [z, b9 (f := fun w => ((μ ^ 4 - 6 * μ ^ 2 + 3) +
  (4 * μ ^ 3 * o - 12 * μ * o) * w) + ((6 * μ ^ 2 * o ^ 2 - 6 * o ^ 2) * w ^ 2 +
  4 * μ * o ^ 3 * w ^ 3)) (g := fun w => o ^ 4 * w ^ 4)
  (ae.add bd) ((bY 4).const_mul _), bt, cd, cs]
 have b0 : (∫ w : ℝ, w ∂gR 0 1) = 0 := by
  simpa only [bD, dM, pow_one] using r 0
 have cR : (∫ w : ℝ, w ^ 3 ∂gR 0 1) = 0 := by simp [r 1]
 rw [jx, jB, dr, aG, b0, aG, h2, aG, cR, aG, h4]; ring
private lemma fW (x y : ℝ) : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
 have h1 : 0 ≤ (|x| - |y|) ^ 2 := aj _
 have h2 : (|x| - |y|) ^ 2 = x ^ 2 + y ^ 2 - 2 * (|x| * |y|) := by
  calc (|x| - |y|) ^ 2 = |x| ^ 2 + |y| ^ 2 - 2 * (|x| * |y|) := by ring
   _ = x ^ 2 + y ^ 2 - 2 * (|x| * |y|) := by rw [aT, aT]
 linarith
private lemma fj {n : ℕ} {v : aa n} (hv : ‖v‖ = 1) {g : ℝ → ℝ}
  (hg : Integrable g (gR 0 1)) :
  Integrable (fun a : Fin n → ℝ => g (∑ i, a i * v i)) (gC n) ∧
  (∫ a : Fin n → ℝ, g (∑ i, a i * v i) ∂gC n) = ∫ z, g z ∂gR 0 1 := by
 have o := es hv
 have r : AEMeasurable (fun a : Fin n → ℝ => ∑ i, a i * v i) (gC n) :=
  (cV _ fun i _ => (bT i).mul_const _).aemeasurable
 exact ⟨(g5 (f := fun a : Fin n → ℝ => ∑ i, a i * v i) (g := g)
   (o ▸ hg.aestronglyMeasurable) r).mp (o ▸ hg),
  (dL r (o ▸ hg.aestronglyMeasurable)).symm.trans (by rw [o])⟩
private lemma e7 :
  (∫ z : ℝ, ag z ∂gR 0 1) = 0 ∧
  (∫ z : ℝ, ag z ^ 2 ∂gR 0 1) = 24 ∧
  (∀ {n : ℕ} {o r : aa n}, ‖o‖ = 1 → ‖r‖ = 1 →
   (∫ a : Fin n → ℝ, ag (∑ i, a i * o i) * ag (∑ i, a i * r i) ∂gC n) = 24 * inner ℝ o r ^ 4) := by
 obtain ⟨_, h2, h4, h6, h8, _, _, _⟩ := gB; have e0 : (∫ z : ℝ, ag z ∂gR 0 1) = 0 := by
  simpa using i1 0 1
 have dl : (∫ z : ℝ, ag z ^ 2 ∂gR 0 1) = 24 := by
  have ha := (bY 8).sub ((bY 6).const_mul 12)
  have hb := ((bY 4).const_mul 42).sub ((bY 2).const_mul 36)
  have hc : (∫ z : ℝ, ((z ^ 8 - 12 * z ^ 6) + (42 * z ^ 4 - 36 * z ^ 2)) ∂gR 0 1) =
   (∫ z : ℝ, (z ^ 8 - 12 * z ^ 6) ∂gR 0 1) + ∫ z : ℝ, (42 * z ^ 4 - 36 * z ^ 2) ∂gR 0 1 := b9 ha hb
  rw [show (fun z : ℝ => ag z ^ 2) = fun z =>
    ((z ^ 8 - 12 * z ^ 6) + (42 * z ^ 4 - 36 * z ^ 2)) + 9 from funext fun z => by unfold ag; ring,
   b9 (f := fun z => (z ^ 8 - 12 * z ^ 6) + (42 * z ^ 4 - 36 * z ^ 2))
    (g := fun _ => (9 : ℝ)) (ha.add hb) (aY 9), hc,
   bW (f := fun z => z ^ 8) (g := fun z => 12 * z ^ 6) (bY 8) ((bY 6).const_mul 12),
   bW (f := fun z => 42 * z ^ 4) (g := fun z => 36 * z ^ 2)
    ((bY 4).const_mul 42) ((bY 2).const_mul 36)]
  simp only [aG, jx, jB, dr, h2, h4, h6, h8]
  norm_num
 refine ⟨e0, dl, fun {n o r} bd dt => ?_⟩
 let ρ := inner ℝ o r; let u := r - ρ • o; have bv : ‖u‖ ^ 2 = 1 - ρ ^ 2 := by
  rw [← am, ej, bU, bU, aN, ar, aN, ar, bk, am, dt, am, bd, show inner ℝ r o = ρ by rw [a5]]
  dsimp only [ρ]; ring
 by_cases c1 : u = 0
 · have c3 : r = ρ • o := eQ.mp c1; have c0 : ρ ^ 2 = 1 := by rw [c1, dA] at bv; linarith
   have fp : ∀ a : Fin n → ℝ, ag (∑ i, a i * r i) = ag (∑ i, a i * o i) := fun a => by
     rw [show (∑ i, a i * r i) = ρ * ∑ i, a i * o i by
      simp [c3, Finset.mul_sum, mul_left_comm]]
     unfold ag; rw [bq, bq, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, c0]; ring
   simp_rw [fp, ← sq]
   rw [← dL (φ := fun a : Fin n → ℝ => ∑ i, a i * o i) (f := fun z => ag z ^ 2)
     (cV _ fun i _ => (bT i).mul_const _).aemeasurable
     (by rw [es bd]
         exact da.aestronglyMeasurable),
    es bd, dl, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, c0]; norm_num
 · have cs : 0 < ‖u‖ := cO.mpr c1; let τ := sqrt (1 - ρ ^ 2)
   have c2 : ‖u‖ = τ := by rw [← cF cs.le, bv]
   let q : Fin 2 → aa n := ![o, ‖u‖⁻¹ • u]; have fn : Orthonormal ℝ q := eY.mpr fun i j => by
    have eu : inner ℝ o (‖u‖⁻¹ • u) = 0 := by
     rw [ar, bU, ar, am, bd]; change ‖u‖⁻¹ * (ρ - ρ * 1 ^ 2) = 0; ring
    have e1 : inner ℝ (‖u‖⁻¹ • u) o = 0 := by rw [a5, eu]
    have e2 : ‖‖u‖⁻¹ • u‖ = 1 := by
     rw [aV, ai, ax (eU.mpr cs), bV cs.ne']
    fin_cases i <;> fin_cases j <;>
     simp [q, bd, e2, eu, e1]
   have b0 : Measure.map (fun z : Fin 2 → ℝ => (z 0, z 1)) (gC 2) = (gR 0 1).prod (gR 0 1) :=
    (measurePreserving_piFinTwo fun _ => gR 0 1).map_eq
   have cd : Measure.map (fun a : Fin n → ℝ => (∑ i, a i * q 0 i, ∑ i, a i * q 1 i))
     (gC n) = (gR 0 1).prod (gR 0 1) := by
    rw [← b0, ← f6 fn, cY (by fun_prop) (by fun_prop)]; rfl
   have c3 : ∀ a : Fin n → ℝ, (∑ i, a i * r i) =
     ρ * (∑ i, a i * q 0 i) + τ * (∑ i, a i * q 1 i) := fun a => by
    have : r = ρ • q 0 + τ • q 1 := by simp [q, ← c2, smul_smul, mul_inv_cancel₀ cs.ne', u]
    simp [this, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
   have d1 : Measure.map (fun p : ℝ × ℝ => ρ * p.1 + τ * p.2)
     ((gR 0 1).prod (gR 0 1)) = gR 0 1 := by
    have fk := es (n := 2) (v := toLp 2 ![ρ, τ]) (by
     have hsq : ‖(toLp 2 ![ρ, τ] : aa 2)‖ ^ 2 = 1 := by
      have eF : τ ^ 2 = 1 - ρ ^ 2 := by rw [← c2, bv]
      rw [← am, ck]
      simp only [eO, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq, eF]; ring
     nlinarith [aH (toLp 2 ![ρ, τ] : aa 2)])
    rw [← b0, cY (by fun_prop) (by fun_prop), ← fk]
    congr 1; ext z; simp [Fin.sum_univ_two, mul_comm]
   have eE : Ct (fun p : ℝ × ℝ => ag p.1 * ag (ρ * p.1 + τ * p.2)) := by
    unfold ag; fun_prop
   have f2 : Integrable (fun p : ℝ × ℝ => ag p.1 * ag (ρ * p.1 + τ * p.2))
     ((gR 0 1).prod (gR 0 1)) := by
    have fc : Integrable (fun p : ℝ × ℝ => ag (ρ * p.1 + τ * p.2) ^ 2)
      ((gR 0 1).prod (gR 0 1)) :=
     (g5 (f := fun p : ℝ × ℝ => ρ * p.1 + τ * p.2) (g := fun z => ag z ^ 2)
      (by rw [d1]; exact da.aestronglyMeasurable)
      (by fun_prop)).mp (by rw [d1]; exact da)
    exact (((da.comp_fst _).add fc).div_const 2).mono'
     eE.aestronglyMeasurable (au fun p => by
      rw [ai, aF]
      exact fW (ag p.1) (ag (ρ * p.1 + τ * p.2)))
   simp_rw [c3]
   rw [show (∫ a, ag (∑ i, a i * o i) * ag (ρ * ∑ i, a i * q 0 i + τ * ∑ i, a i * q 1 i) ∂gC n) =
     ∫ p : ℝ × ℝ, ag p.1 * ag (ρ * p.1 + τ * p.2)
      ∂(gR 0 1).prod (gR 0 1) by
     rw [← cd, dL (by fun_prop) (by rw [cd]; exact eE.aestronglyMeasurable)]
     rfl,
    jC _ f2]
   have d2 : 1 - τ ^ 2 = ρ ^ 2 := by linarith [show τ ^ 2 = 1 - ρ ^ 2 by rw [← c2, bv]]
   have cR : ∀ z : ℝ, (∫ w : ℝ, ag z * ag (ρ * z + τ * w) ∂gR 0 1) = ρ ^ 4 * ag z ^ 2 := fun z => by
    rw [aG, i1, d2]; unfold ag; ring
   simp_rw [cR]; rw [aG, dl, aO]
private lemma lW {α w z r o : ℝ} (cd : 0 < z) (hz : |r| < z)
  (cR : α ^ 2 + w ^ 2 ≤ 1) :
  |o| * |(α * r + w * o) ^ 4 - 6 * (α ^ 2 + w ^ 2) * (α * r + w * o) ^ 2 +
   3 * (α ^ 2 + w ^ 2) ^ 2| ≤
   (16 * (z ^ 4 + 1) + 12 * (z ^ 2 + 1) + 3) * (|o| + |o| ^ 5) := by
 have ha : |α| ≤ 1 := by nlinarith [aT α, aj w]
 have hb : |w| ≤ 1 := by nlinarith [aT w, aj α]
 have hs : |α * r + w * o| ≤ z + |o| := (abs_add_le _ _).trans (fd
  (by rw [aF]; exact (gh (ay _) ha).trans hz.le)
  (by rw [aF]; exact gh (ay _) hb))
 have bt : (z + |o|) ^ 2 ≤ 2 * z ^ 2 + 2 * |o| ^ 2 := by nlinarith [aj (z - |o|)]
 have h2 : (α * r + w * o) ^ 2 ≤ 2 * z ^ 2 + 2 * |o| ^ 2 := by
  rw [← aT]; exact (cf (ay _) hs 2).trans bt
 have h4 : (α * r + w * o) ^ 4 ≤ 8 * z ^ 4 + 8 * |o| ^ 4 := by
  have hp : |α * r + w * o| ^ 4 = (α * r + w * o) ^ 4 := by
   rw [show 4 = 2 * 2 by rfl, cw, aT, ← cw]
  rw [← hp]; refine (cf (ay _) hs 4).trans ?_
  have := cf (aj _) bt 2; nlinarith [aj (z ^ 2 - |o| ^ 2)]
 have bv : 0 ≤ α ^ 2 + w ^ 2 := by positivity
 have c1 : (α ^ 2 + w ^ 2) ^ 2 ≤ 1 := by nlinarith
 have c2 : |o| ^ 2 ≤ 1 + |o| ^ 4 := by nlinarith [aj (|o| ^ 2 - 1)]
 have ae : |(α * r + w * o) ^ 4 - 6 * (α ^ 2 + w ^ 2) * (α * r + w * o) ^ 2 +
   3 * (α ^ 2 + w ^ 2) ^ 2| ≤ (16 * (z ^ 4 + 1) + 12 * (z ^ 2 + 1) + 3) * (1 + |o| ^ 4) := by
  have hm : (α ^ 2 + w ^ 2) * (α * r + w * o) ^ 2 ≤ 2 * z ^ 2 + 2 * |o| ^ 2 :=
   (gh (aj _) cR).trans h2
  have hnn := aW bv (aj (α * r + w * o)); have cs : 0 ≤ z ^ 2 := aj z
  have b0 : 0 ≤ z ^ 4 := bc cd.le 4; have bd : 0 ≤ |o| ^ 4 := bc (ay o) 4
  have h1 : 0 ≤ z ^ 4 * |o| ^ 4 := aW b0 bd; have h3 : 0 ≤ z ^ 2 * |o| ^ 4 := aW cs bd
  have hq4 : 0 ≤ (α * r + w * o) ^ 4 := by
   rw [show (4 : ℕ) = 2 * 2 by rfl, cw]; exact aj _
  have c0 : 0 ≤ (α ^ 2 + w ^ 2) ^ 2 := aj _; exact cx.mpr ⟨by linarith, by linarith⟩
 exact (bP ae (ay o)).trans_eq (by ring)
private lemma lS {g : ℝ → ℝ} (bv : Ct g) :
  Tendsto (fun ε : ℝ => (1 / (2 * ε)) * ∫ z in (-ε)..ε, g z) (𝓝[>] 0) (𝓝 (g 0)) := by
 refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ b0 => ?_
 obtain ⟨r, cs, hr⟩ := kf.mp bv.continuousAt (δ / 2) (cQ b0)
 refine ⟨r, cs, fun ε (ae : 0 < ε) o => ?_⟩
 rw [c4, cv, ax ae] at o; have w : 0 < 2 * ε := bE cb ae
 have bd : (1 / (2 * ε)) * (∫ z in (-ε)..ε, g z) - g 0 =
   (1 / (2 * ε)) * ∫ z in (-ε)..ε, (g z - g 0) := by
  rw [gO (bv.intervalIntegrable _ _) ke, jV, aw]; field_simp [w.ne']; ring
 rw [c4, bd, aF, ax (one_div_pos.mpr w)]
 have hbd : |∫ z in (-ε)..ε, (g z - g 0)| ≤ δ / 2 * (2 * ε) := by
  simpa [show ε - (-ε) = 2 * ε by ring, abs_of_pos w] using
   (jL (a := -ε) (b := ε)
    (f := fun z => g z - g 0) (C := δ / 2) fun z hz => by
     have bt : -ε < z ∧ z ≤ ε := by
      rwa [Set.uIoc_of_le (show -ε ≤ ε by linarith)] at hz
     exact (hr (by
      rw [c4, cv, b5]
      exact ⟨by linarith [bt.1, o], by linarith [bt.2, o]⟩)).le)
 have h1 : 1 / (2 * ε) * |∫ z in (-ε)..ε, (g z - g 0)| ≤ δ / 2 := by
  rw [one_div, inv_mul_le_iff₀ w, aO]; exact hbd
 exact b2 h1 (fS b0)
private lemma kacRice3_limit {n : ℕ} {bd ae bt : aa n}
  (cR : ‖bd‖ = 1) (cd : ‖ae‖ = 1) (dt : inner ℝ bd ae = 0) (fc : ‖bt‖ = 1) :
  let α := inner ℝ bd bt; let w := inner ℝ ae bt
  let Φ : ℝ → ℝ := fun ε => (1 / (2 * ε)) * ∫ a : Fin n → ℝ,
   (if |∑ i, a i * bd i| < ε then |∑ i, a i * ae i| * ag (∑ i, a i * bt i) else 0) ∂gC n
  (∀ ε : ℝ, 0 < ε → |Φ ε| ≤ 200) ∧
   Tendsto Φ (𝓝[>] 0) (𝓝 ((1 / π) * (3 * α ^ 4 - 6 * α ^ 2 * w ^ 2 - w ^ 4))) := by
 intro α w Φ; let u := bt - α • bd - w • ae; have fn : ‖u‖ ^ 2 = 1 - α ^ 2 - w ^ 2 := by
  have eE : inner ℝ ae bd = 0 := by rw [a5, dt]
  have ml : inner ℝ bt bd = α := by rw [a5]
  have mm : inner ℝ bt ae = w := by rw [a5]
  rw [← am]; simp only [u, ej, bU, aN, ar, bk, am, cR, cd, fc, dt, eE, ml, mm]
  dsimp only [α, w]; ring
 have gn : α ^ 2 + w ^ 2 ≤ 1 := by nlinarith [aj ‖u‖]
 let τ := sqrt (1 - α ^ 2 - w ^ 2); have hU : 1 - τ ^ 2 = α ^ 2 + w ^ 2 := by
  linarith [sq_sqrt (by linarith : 0 ≤ 1 - α ^ 2 - w ^ 2)]
 let P : ℝ → ℝ := fun o => ∫ r : ℝ, |r| *
  ((α * o + w * r) ^ 4 - 6 * (α ^ 2 + w ^ 2) * (α * o + w * r) ^ 2 +
   3 * (α ^ 2 + w ^ 2) ^ 2) ∂gR 0 1
 obtain ⟨_, _, _, _, _, mi, e1, hA⟩ := gB
 have b0 : ∀ o : ℝ, P o = sqrt (2 / π) *
   ((α ^ 4 * o ^ 4 - 6 * (α ^ 2 + w ^ 2) * α ^ 2 * o ^ 2 + 3 * (α ^ 2 + w ^ 2) ^ 2) +
    2 * (6 * α ^ 2 * w ^ 2 * o ^ 2 - 6 * (α ^ 2 + w ^ 2) * w ^ 2) + 8 * w ^ 4) :=
  fun o => by
   have eu : ∀ k : ℕ, (∫ z : ℝ, |z| * z ^ (2 * k + 1) ∂gR 0 1) = 0 := fun k => by
    rw [jb]; have hn := kt (fun z : ℝ => exp (-(z ^ 2 / 2)) * (|z| * z ^ (2 * k + 1))) volume
    simp_rw [neg_sq, abs_neg, Odd.neg_pow ⟨k, rfl⟩, mul_neg, gK] at hn
    rw [show (∫ z : ℝ, exp (-(z ^ 2 / 2)) * (|z| * z ^ (2 * k + 1))) = 0 by linarith, bD]
   have hi : ∀ m : ℕ, Integrable (fun z : ℝ => |z| * z ^ m) (gR 0 1) := fun m =>
    (gA (m + 1)).1.mono'
     (bl.mul (bm.pow m)).aestronglyMeasurable
     (au fun z => by simp [pow_succ'])
   let c0 := α ^ 4 * o ^ 4 - 6 * (α ^ 2 + w ^ 2) * α ^ 2 * o ^ 2 + 3 * (α ^ 2 + w ^ 2) ^ 2
   let c1 := 4 * α ^ 3 * w * o ^ 3 - 12 * (α ^ 2 + w ^ 2) * α * w * o
   let c2 := 6 * α ^ 2 * w ^ 2 * o ^ 2 - 6 * (α ^ 2 + w ^ 2) * w ^ 2; let c3 := 4 * α * w ^ 3 * o
   have hw : Integrable (fun z : ℝ => |z|) (gR 0 1) := by simpa using hi 0
   have ht : Integrable (fun z : ℝ => |z| * z) (gR 0 1) := by simpa using hi 1
   dsimp only [P]
   rw [show (fun r : ℝ => |r| * ((α * o + w * r) ^ 4 -
     6 * (α ^ 2 + w ^ 2) * (α * o + w * r) ^ 2 + 3 * (α ^ 2 + w ^ 2) ^ 2)) = fun r =>
     ((c0 * |r| + c1 * (|r| * r)) + (c2 * (|r| * r ^ 2) + c3 * (|r| * r ^ 3))) +
      w ^ 4 * (|r| * r ^ 4) from funext fun r => by dsimp only [c0, c1, c2, c3]; ring,
    b9 (f := fun r => (c0 * |r| + c1 * (|r| * r)) + (c2 * (|r| * r ^ 2) + c3 * (|r| * r ^ 3)))
     (g := fun r => w ^ 4 * (|r| * r ^ 4))
     (((hw.const_mul c0).add (ht.const_mul c1)).add
      (((hi 2).const_mul c2).add ((hi 3).const_mul c3))) ((hi 4).const_mul _),
    b9 (f := fun r => c0 * |r| + c1 * (|r| * r))
     (g := fun r => c2 * (|r| * r ^ 2) + c3 * (|r| * r ^ 3))
     ((hw.const_mul c0).add (ht.const_mul c1))
     (((hi 2).const_mul c2).add ((hi 3).const_mul c3)),
    b9 (f := fun r => c0 * |r|) (g := fun r => c1 * (|r| * r)) (hw.const_mul c0) (ht.const_mul c1),
    b9 (f := fun r => c2 * (|r| * r ^ 2)) (g := fun r => c3 * (|r| * r ^ 3))
     ((hi 2).const_mul c2) ((hi 3).const_mul c3)]
   simp only [aG, mi, e1, hA, show (∫ z : ℝ, |z| * z ∂gR 0 1) = 0 by simpa using eu 0,
    show (∫ z : ℝ, |z| * z ^ 3 ∂gR 0 1) = 0 by simpa using eu 1]
   dsimp only [c0, c2]; ring
 have g0 : ∀ ε : ℝ, 0 < ε → Φ ε = (1 / (2 * ε)) * (sqrt (2 * π))⁻¹ *
   ∫ o in (-ε)..ε, exp (-(o ^ 2 / 2)) * P o := fun ε cs => by
  have e0 : (∫ p : ℝ × ℝ, (if |p.1| < ε then |p.2| *
    ((α * p.1 + w * p.2) ^ 4 - 6 * (α ^ 2 + w ^ 2) * (α * p.1 + w * p.2) ^ 2 +
     3 * (α ^ 2 + w ^ 2) ^ 2) else 0) ∂(gR 0 1).prod (gR 0 1)) =
    ∫ o : ℝ, (if |o| < ε then P o else 0) ∂gR 0 1 := by
   let K2 : ℝ × ℝ → ℝ := fun p => if |p.1| < ε then |p.2| *
    ((α * p.1 + w * p.2) ^ 4 - 6 * (α ^ 2 + w ^ 2) * (α * p.1 + w * p.2) ^ 2 +
     3 * (α ^ 2 + w ^ 2) ^ 2) else 0
   have h6 : Ms K2 := cZ
    (ca (bl.comp aB) al).measurableSet
    (by fun_prop) aK
   let B : ℝ := 16 * (ε ^ 4 + 1) + 12 * (ε ^ 2 + 1) + 3
   have hR : Integrable (fun p : ℝ × ℝ => B * (|p.2| + |p.2| ^ 5))
     ((gR 0 1).prod (gR 0 1)) :=
    Integrable.comp_snd ((((by simpa using (gA 1).1 :
                                Integrable (fun z : ℝ => |z|) _).add (gA 5).1)).const_mul B) _
   have hQ : Integrable K2 ((gR 0 1).prod (gR 0 1)) :=
    hR.mono' h6.aestronglyMeasurable (au fun ⟨o, r⟩ => by
     simp only [K2]; split_ifs with hz
     · rw [ai, aF, abs_abs]; exact lW cs hz gn
     · rw [dA]; dsimp only [B]; positivity)
   rw [jC K2 hQ]; congr 1; ext o; dsimp only [K2]; split_ifs <;> simp [P]
  have ih : (∫ a : Fin n → ℝ, (if |∑ i, a i * bd i| < ε then
    |∑ i, a i * ae i| * ag (∑ i, a i * bt i) else 0) ∂gC n) =
    ∫ o : ℝ, (if |o| < ε then P o else 0) ∂gR 0 1 := by
   rw [← e0]; by_cases hv : u = 0
   · have hq : bt = α • bd + w • ae := by rw [← eQ.mp hv]; abel
     have h3 : α ^ 2 + w ^ 2 = 1 := by rw [hv, dA] at fn; linarith
     have kv : Orthonormal ℝ (![bd, ae] : Fin 2 → aa n) := eY.mpr fun i j => by
       have eE : inner ℝ ae bd = 0 := by rw [a5, dt]
       fin_cases i <;> fin_cases j <;> simp [cR, cd, dt, eE]
     have gp : Measure.map (fun a : Fin n → ℝ => (∑ i, a i * bd i, ∑ i, a i * ae i))
       (gC n) = (gR 0 1).prod (gR 0 1) := by
      have hZ := (measurePreserving_piFinTwo fun _ => gR 0 1).map_eq
      change Measure.map _ (gC 2) = _ at hZ; rw [← hZ, ← f6 kv, cY (by fun_prop) (by fun_prop)]; rfl
     let f2 : ℝ × ℝ → ℝ := fun p => if |p.1| < ε then |p.2| * ag (α * p.1 + w * p.2) else 0
     have hN : Ms f2 := cZ
      (ca (bl.comp aB) al).measurableSet
      (by unfold ag; fun_prop) aK
     simp_rw [show ∀ a : Fin n → ℝ, (∑ i, a i * bt i) =
      α * (∑ i, a i * bd i) + w * (∑ i, a i * ae i) from fun a => by
      simp [hq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]]
     change (∫ a, f2 (∑ i, a i * bd i, ∑ i, a i * ae i) ∂gC n) = _
     rw [← dL (by fun_prop) (by rw [gp]; exact hN.aestronglyMeasurable), gp]; simp [f2, h3, ag]
   · have gs : 0 < ‖u‖ := cO.mpr hv; have hC : ‖u‖ = τ := by rw [← cF gs.le, fn]
     let q : Fin 3 → aa n := ![bd, ae, ‖u‖⁻¹ • u]; have hE : Orthonormal ℝ q := eY.mpr fun i j => by
      have eE : inner ℝ ae bd = 0 := by rw [a5, dt]
      have hP : inner ℝ bd (‖u‖⁻¹ • u) = 0 := by
       rw [ar, bU, bU, ar, ar, am, cR, dt]; dsimp only [α]; ring
      have j0 : inner ℝ ae (‖u‖⁻¹ • u) = 0 := by
       rw [ar, bU, bU, ar, ar, am, cd, eE]; dsimp only [w]; ring
      have mb : inner ℝ (‖u‖⁻¹ • u) bd = 0 := by rw [a5, hP]
      have mc : inner ℝ (‖u‖⁻¹ • u) ae = 0 := by rw [a5, j0]
      have mn : ‖‖u‖⁻¹ • u‖ = 1 := by
       rw [aV, ai, ax (eU.mpr gs), bV gs.ne']
      fin_cases i <;> fin_cases j <;> simp [q, cR, cd, mn, dt, eE, hP, j0, mb, mc]
     let f3 : (ℝ × ℝ) × ℝ → ℝ := fun t =>
      if |t.1.1| < ε then |t.1.2| * ag (α * t.1.1 + w * t.1.2 + τ * t.2) else 0
     have hp : Ms f3 := cZ (ca (bl.comp (aB.comp aB)) al).measurableSet (by unfold ag; fun_prop) aK
     have d2 : MeasurePreserving (fun z : Fin 3 → ℝ => ((z 0, z 1), z 2))
       (gC 3)
       (((gR 0 1).prod (gR 0 1)).prod (gR 0 1)) :=
      (Measure.measurePreserving_swap).comp
       (((MeasurePreserving.id (gR 0 1)).prod (measurePreserving_piFinTwo fun _ => gR 0 1)).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gR 0 1) (last 2)))
     have d1 : Measure.map (fun a : Fin n → ℝ =>
       ((∑ i, a i * q 0 i, ∑ i, a i * q 1 i), ∑ i, a i * q 2 i)) (gC n) =
       ((gR 0 1).prod (gR 0 1)).prod (gR 0 1) := by
      rw [← d2.map_eq, ← f6 hE, cY d2.measurable (by fun_prop)]; rfl
     have dl : Measure.map (fun t : (ℝ × ℝ) × ℝ => α * t.1.1 + w * t.1.2 + τ * t.2)
       (((gR 0 1).prod (gR 0 1)).prod (gR 0 1)) =
       gR 0 1 := by
      have mo := es (n := 3) (v := toLp 2 ![α, w, τ]) (by
       have hsq : ‖(toLp 2 ![α, w, τ] : aa 3)‖ ^ 2 = 1 := by
        have hS : τ ^ 2 = 1 - α ^ 2 - w ^ 2 := by rw [← hC, fn]
        rw [← am, ck]
        simp only [eO, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val, ← sq, hS]; ring
       nlinarith [aH (toLp 2 ![α, w, τ] : aa 3)])
      rw [← d2.map_eq, cY (by fun_prop) d2.measurable, ← mo]
      congr 1; ext z; simp [Fin.sum_univ_three, mul_comm]
     have l9 : Integrable (fun t : (ℝ × ℝ) × ℝ => ag (α * t.1.1 + w * t.1.2 + τ * t.2) ^ 2)
       (((gR 0 1).prod (gR 0 1)).prod (gR 0 1)) :=
      (g5 (f := fun t : (ℝ × ℝ) × ℝ => α * t.1.1 + w * t.1.2 + τ * t.2) (g := fun z => ag z ^ 2)
       (by rw [dl]; exact da.aestronglyMeasurable)
       (by fun_prop)).mp (by rw [dl]; exact da)
     have h8 : Integrable f3
       (((gR 0 1).prod (gR 0 1)).prod (gR 0 1)) :=
      (((((bY 2).comp_snd _).comp_fst _).add l9).div_const 2).mono'
       hp.aestronglyMeasurable (au fun t => by
        simp only [f3]; split_ifs
        · rw [ai, aF, abs_abs]; exact fW t.1.2 (ag (α * t.1.1 + w * t.1.2 + τ * t.2))
        · rw [dA]; exact bC (iH (aj _) (aj _))
           ep)
     have fk : ∀ a : Fin n → ℝ, (∑ i, a i * bt i) =
       α * (∑ i, a i * q 0 i) + w * (∑ i, a i * q 1 i) + τ * (∑ i, a i * q 2 i) := fun a => by
      have hq : bt = α • q 0 + w • q 1 + τ • q 2 := by
       simp [q, ← hC, smul_smul, mul_inv_cancel₀ gs.ne', u]
      simp [hq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
     have hf : ∀ a : Fin n → ℝ,
       (if |∑ i, a i * bd i| < ε then |∑ i, a i * ae i| * ag (∑ i, a i * bt i) else 0) =
       f3 ((∑ i, a i * q 0 i, ∑ i, a i * q 1 i), ∑ i, a i * q 2 i) := fun a => by
      rw [fk a]; rfl
     simp_rw [hf]
     change (∫ a, f3 ((∑ i, a i * q 0 i, ∑ i, a i * q 1 i), ∑ i, a i * q 2 i) ∂gC n) = _
     rw [← dL (by fun_prop) (by rw [d1]; exact hp.aestronglyMeasurable), d1, jC f3 h8]
     exact cm (au fun p => by
      dsimp only [f3]; split_ifs
      · rw [aG, i1, hU]
      · simp)
  dsimp only [Φ]; rw [ih, jb, ← aR]; congr 1; rw [cU (by linarith : -ε ≤ ε), ← fx cn]
  have hu : ∀ᵐ z : ℝ, z ≠ ε := er.mpr (by simp)
  refine cm (hu.mono fun z h2 => ?_)
  dsimp only
  by_cases hz : |z| < ε
  · have hm : z ∈ Ioc (-ε) ε := ⟨(b5.mp hz).1, (b5.mp hz).2.le⟩; rw [if_pos hz, bQ hm]
  · have hm : z ∉ Ioc (-ε) ε := fun h => hz (b5.mpr ⟨h.1, lt_of_le_of_ne h.2 h2⟩)
    rw [if_neg hz, b6 hm, bD]
 let g : ℝ → ℝ := fun o => (sqrt (2 * π))⁻¹ * (exp (-(o ^ 2 / 2)) * P o)
 have ma : Ct g := by simp only [g, b0]; fun_prop
 have ho : (sqrt (2 * π))⁻¹ * sqrt (2 / π) = 1 / π := by
  rw [sqrt_mul cb.le, sqrt_div cb.le]; field_simp [(bO.mpr cb).ne', (bO.mpr pi_pos).ne']
  rw [sq_sqrt pi_pos.le]
 have hr : ∀ o : ℝ, |o| ≤ 1 → |g o| ≤ 200 := fun o bv => by
  let Qp : ℝ := (α ^ 4 * o ^ 4 - 6 * (α ^ 2 + w ^ 2) * α ^ 2 * o ^ 2 + 3 * (α ^ 2 + w ^ 2) ^ 2) +
   2 * (6 * α ^ 2 * w ^ 2 * o ^ 2 - 6 * (α ^ 2 + w ^ 2) * w ^ 2) + 8 * w ^ 4
  rw [show g o = (1 / π) * exp (-(o ^ 2 / 2)) * Qp by
   simp only [g, b0, ← ho, Qp]; ring]
  have h01 : (1 : ℝ) / π * exp (-(o ^ 2 / 2)) ≤ 1 := bH (jj (by linarith [d4]) pi_pos.le)
    (exp_nonneg _) (exp_le_one_iff.mpr (by nlinarith [aj o]))
  have g1 : o ^ 2 ≤ 1 := by simpa [sq] using bH bv (ay o) bv
  have l7 : o ^ 4 ≤ 1 := by
   rw [show o ^ 4 = o ^ 2 * o ^ 2 by ring]; exact bH g1 (aj _) g1
  have e1 : α ^ 2 ≤ 1 := by linarith [aj w]
  have ha : w ^ 2 ≤ 1 := by linarith [aj α]
  have hA : α ^ 4 ≤ 1 := by
   rw [show α ^ 4 = α ^ 2 * α ^ 2 by ring]; exact bH e1 (aj _) e1
  have mg : w ^ 4 ≤ 1 := by
   rw [show w ^ 4 = w ^ 2 * w ^ 2 by ring]; exact bH ha (aj _) ha
  have hF : (α ^ 2 + w ^ 2) ^ 2 ≤ 1 := by
   rw [sq]; exact bH gn (iH (aj α) (aj w)) gn
  have hQp : |Qp| ≤ 50 := by
   have t1 : 0 ≤ α ^ 4 * o ^ 4 ∧ α ^ 4 * o ^ 4 ≤ 1 := ⟨by positivity, bH hA (by positivity) l7⟩
   have t2 : 0 ≤ (α ^ 2 + w ^ 2) * α ^ 2 * o ^ 2 ∧ (α ^ 2 + w ^ 2) * α ^ 2 * o ^ 2 ≤ 1 :=
    ⟨by positivity, bH (bH gn (aj _) e1) (aj _) g1⟩
   have t3 : 0 ≤ (α ^ 2 + w ^ 2) ^ 2 ∧ (α ^ 2 + w ^ 2) ^ 2 ≤ 1 := ⟨by positivity, hF⟩
   have t4 : 0 ≤ α ^ 2 * w ^ 2 * o ^ 2 ∧ α ^ 2 * w ^ 2 * o ^ 2 ≤ 1 :=
    ⟨by positivity, bH (bH e1 (aj _) ha) (aj _) g1⟩
   have t5 : 0 ≤ (α ^ 2 + w ^ 2) * w ^ 2 ∧ (α ^ 2 + w ^ 2) * w ^ 2 ≤ 1 :=
    ⟨by positivity, bH gn (aj _) ha⟩
   have t6 : 0 ≤ w ^ 4 ∧ w ^ 4 ≤ 1 := ⟨by positivity, mg⟩
   dsimp only [Qp]; exact cx.mpr ⟨by linarith, by linarith⟩
  rw [aF, ax (by positivity)]; nlinarith [ay Qp]
 have l8 : g 0 = (1 / π) * (3 * α ^ 4 - 6 * α ^ 2 * w ^ 2 - w ^ 4) := by
  simp only [g, b0, ← ho]; norm_num; ring
 have hj : ∀ ε : ℝ, 0 < ε → Φ ε = (1 / (2 * ε)) * ∫ o in (-ε)..ε, g o := fun ε cs => by
  rw [g0 ε cs, aR, ← f7]
 refine ⟨fun ε cs => ?_, ?_⟩
 · by_cases mr : ε ≤ 1
   · rw [hj ε cs, aF, ax (by positivity : 0 < 1 / (2 * ε))]
     have hbd : |∫ o in (-ε)..ε, g o| ≤ 200 * |ε - (-ε)| := by
      rw [← ai]
      refine jL fun o bv => ?_
      rw [Set.uIoc_of_le (by linarith)] at bv; rw [ai]
      exact hr o (cx.mpr ⟨by linarith [bv.1], by linarith [bv.2]⟩)
     rw [show ε - (-ε) = 2 * ε by ring, ax (by linarith : 0 < 2 * ε)] at hbd
     exact (bP hbd (by positivity)).trans_eq (by field_simp [cs.ne'])
   · obtain ⟨fp, h0⟩ := fj cd (bY 2); obtain ⟨f4, hK⟩ := fj fc da
     have mh : (∫ a : Fin n → ℝ, ((∑ i, a i * ae i) ^ 2 +
       ag (∑ i, a i * bt i) ^ 2) / 2 ∂gC n) = 25 / 2 := by
      rw [jG, b9 fp f4, h0, gB.2.1, hK, e7.2.1]; norm_num
     have h4 : ∀ a : Fin n → ℝ, ‖if |∑ i, a i * bd i| < ε then
       |∑ i, a i * ae i| * ag (∑ i, a i * bt i) else 0‖ ≤
       ((∑ i, a i * ae i) ^ 2 + ag (∑ i, a i * bt i) ^ 2) / 2 := fun a => by
      split_ifs
      · rw [ai, aF, abs_abs]; exact fW (∑ i, a i * ae i) (ag (∑ i, a i * bt i))
      · rw [dA]; exact bC (iH (aj _) (aj _)) ep
     have md : AEStronglyMeasurable (fun a : Fin n → ℝ => if |∑ i, a i * bd i| < ε then
       |∑ i, a i * ae i| * ag (∑ i, a i * bt i) else 0) (gC n) := by
      have hl : ∀ v : aa n, Ms (fun a : Fin n → ℝ => ∑ i, a i * v i) := fun v =>
       cV _ fun i _ => (bT i).mul_const _
      have mj : Ms ag := (by unfold ag; fun_prop : Ct _).measurable
      exact (cZ (jp (bl.measurable.comp (hl bd))
       aK) ((bl.measurable.comp (hl ae)).mul (mj.comp (hl bt)))
       aK).aestronglyMeasurable
     have e2 : |∫ a : Fin n → ℝ, (if |∑ i, a i * bd i| < ε then
       |∑ i, a i * ae i| * ag (∑ i, a i * bt i) else 0) ∂gC n| ≤
       25 / 2 := by
      rw [← ai, ← mh]
      exact (jX _).trans
       (integral_mono (((fp.add f4).div_const 2).mono' md (au h4)).norm
        ((fp.add f4).div_const 2) h4)
     have hg : 0 ≤ 1 / (2 * ε) ∧ 1 / (2 * ε) ≤ 1 / 2 := ⟨(one_div_pos.mpr (bE cb cs)).le,
       one_div_le_one_div_of_le cb (by linarith)⟩
     dsimp only [Φ]; rw [aF, aJ hg.1]; exact (c6 hg.2 e2 (ay _) (by norm_num)).trans (by norm_num)
 · exact (l8 ▸ lS ma).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε (cs : 0 < ε) => (hj
   ε cs).symm)
private noncomputable def ak {d n : ℕ} (Y : Fin n → Poly d) (a : Fin n → ℝ)
  (x : Am d) : ℝ :=
 ∑ i : Fin n, a i * ao Y x i
private noncomputable def a2 {d n : ℕ} (Y : Fin n → Poly d) (a : Fin n → ℝ) : ℝ :=
 ∫ x in sD d, ag (ak Y a x) ∂rH d
private lemma lT {ρ : ℝ → ℝ} (d : ℕ) (hc : Ct ρ) (h0 : ρ 0 = 1) :
  0 < ∫ θ in (0 : ℝ)..Real.pi, ρ θ ^ 4 * sin θ ^ (d - 1) := by
 obtain ⟨δ, z, bt⟩ := kf.mp hc.continuousAt (1 / 2) (by norm_num); let r := min δ (π / 2)
 have o : 0 < r := lt_min z (cQ pi_pos); have hrl : r ≤ π / 2 := iw _ _
 have ha : 1 / 2 < ρ (r / 2) := by
  have h := bt (show dist (r / 2) 0 < δ by
   rw [c4, cv, ax (cQ o)]
   exact (fS o).trans_le (min_le_left _ _))
  rw [h0, c4] at h; linarith [(b5.mp h).1]
 exact intervalIntegral.integral_pos pi_pos
  (((hc.pow 4).mul (bF.pow _)).continuousOn)
  (fun θ w => aW (by positivity) (bc (ez ⟨w.1.le, w.2⟩) _))
  ⟨r / 2, ⟨(cQ o).le, by linarith⟩, bE (dj (by linarith) 4)
    (dj (ce ⟨cQ o, by linarith⟩) _)⟩
private lemma kY {d : ℕ} (hd : 3 ≤ d) :
  ∀ᵐ q : Am d × Am d ∂((rH d).restrict (sD d)).prod
    ((rH d).restrict (sD d)),
   q.1 ∈ sD d ∧ q.2 ∈ sD d := by
 have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA (show 1 ≤ d by omega)
 have o : Mz {q : Am d × Am d | q.1 ∈ sD d ∧ q.2 ∈ sD d} := aq.prod aq
 exact (iV o).mpr ((aE aq).mono fun _ hx => (aE aq).mono fun _ hy => ⟨hx, hy⟩)
private lemma lm {d bt n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB bt Y) {x y : Am d}
  (hx : x ∈ sD d) (hy : y ∈ sD d) :
  (∫⁻ a, ofReal ‖ag (ak Y a x) * ag (ak Y a y)‖ ∂gC n) ≤ ofReal 24 := by
 have o : ∀ z ∈ sD d, ‖ao Y z‖ = 1 := fun z hz => by
  have bv : ‖z‖ = 1 := by simpa [sD, sphere] using hz
  refine (eT (aH _) ci).mp ?_
  rw [bM, ← am, ck]; have w : (∑ i, ao Y z i * ao Y z i) = bz Y z z / c8 d n := by
   simp only [ao, bz, ei]
   exact aQ rfl fun i _ => by
    rw [io, bL, ← sq (sqrt _), sq_sqrt (dh hn).le]
  simpa [dotProduct, w, fN (by omega) hY bv] using div_self (dh (d := d) hn).ne'
 obtain ⟨ae, cd⟩ := fj (o x hx) da; obtain ⟨bd, b0⟩ := fj (o y hy) da
 refine (fI fun a => dk
  (show ‖ag (ak Y a x) * ag (ak Y a y)‖ ≤ (ag (ak Y a x) ^ 2 + ag (ak Y a y) ^ 2) / 2 by
   rw [ai, aF]
   nlinarith [aj (|ag (ak Y a x)| - |ag (ak Y a y)|),
    aT (ag (ak Y a x)), aT (ag (ak Y a y))])).trans_eq ?_
 have r : Integrable (fun a => (ag (ak Y a x) ^ 2 + ag (ak Y a y) ^ 2) / 2)
  (gC n) := (ae.add bd).div_const 2
 rw [← dB r (au fun _ => by positivity), jG]; dsimp only [ak]
 rw [b9 ae bd, cd, b0, e7.2.1]; norm_num
private theorem sfiniteOfFinite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : SFinite μ := by
  have : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  infer_instance

private lemma ln {d w n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB w Y) :
  Integrable (fun p : (Fin n → ℝ) × (Am d × Am d) => ag (ak Y p.1 p.2.1) * ag (ak Y p.1 p.2.2))
   ((gC n).prod (((rH d).restrict (sD d)).prod ((rH d).restrict (sD d)))) := by
 have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA (show 1 ≤ d by omega)
 have : IsFiniteMeasure (((rH d).restrict (sD d)).prod ((rH d).restrict (sD d))) :=
  Measure.prod.instIsFiniteMeasure _ _
 have : SFinite (((rH d).restrict (sD d)).prod ((rH d).restrict (sD d))) :=
  sfiniteOfFinite _
 have := f5 n; have o : Ct ag := by unfold ag; fun_prop
 have ae : Ct (fun p : (Fin n → ℝ) × (Am d × Am d) => ak Y p.1 p.2.1) :=
  eA _ fun i _ => ((fA i).comp aB).mul
   (((br (m := ⊤) (Y i)).continuous.div_const _).comp (aB.comp aU))
 have z : Ct (fun p : (Fin n → ℝ) × (Am d × Am d) => ak Y p.1 p.2.2) :=
  eA _ fun i _ => ((fA i).comp aB).mul
   (((br (m := ⊤) (Y i)).continuous.div_const _).comp (aU.comp aU))
 have r : Ct (fun p : (Fin n → ℝ) × (Am d × Am d) => ag (ak Y p.1 p.2.1) * ag (ak Y p.1 p.2.2)) :=
  (o.comp ae).mul (o.comp z)
 have h1 : ∀ᵐ q ∂((rH d).restrict (sD d)).prod
   ((rH d).restrict (sD d)),
   (∫⁻ a, ‖ag (ak Y a q.1) * ag (ak Y a q.2)‖ₑ ∂gC n) ≤ ofReal 24 :=
  (kY hd).mono fun ⟨_, _⟩ ⟨hx, hy⟩ => by
   simp_rw [← ofReal_norm]; exact lm hd hn hY hx hy
 refine ⟨r.aestronglyMeasurable, ?_⟩
 rw [hasFiniteIntegral_def, lintegral_prod_symm (μ := gC n)
  (ν := ((rH d).restrict (sD d)).prod ((rH d).restrict (sD d))) _ r.aestronglyMeasurable.enorm]
 exact b2 (kU h1) (by rw [dV]; exact eh b7 (measure_lt_top _ _))
private lemma lq {d c2 n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB c2 Y) :
  Integrable (fun a => a2 Y a ^ 2) (gC n) ∧
  (∫ a, a2 Y a ^ 2 ∂gC n) = 24 * ad d * ad (d - 1) *
    (∫ o in (0 : ℝ)..Real.pi, af Y o ^ 4 * sin o ^ (d - 1)) ∧
  0 < ∫ a, a2 Y a ^ 2 ∂gC n := by
 have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA (by omega); have := f5 n
 obtain ⟨_, _, _, c1, bv, h0, _, _, _, c0⟩ := dJ (by omega) hn hY
 let r : Measure (Am d) := (rH d).restrict (sD d)
 have : IsFiniteMeasure (r.prod r) := Measure.prod.instIsFiniteMeasure
  ((rH d).restrict (sD d)) ((rH d).restrict (sD d))
 have : SFinite (r.prod r) := sfiniteOfFinite _
 have ae := ln hd hn hY
 have w : ∀ x ∈ sD d, ‖ao Y x‖ = 1 := fun x hx => by
  have c3 : ‖x‖ = 1 := by simpa [sD, sphere] using hx
  refine (eT (aH _) ci).mp ?_
  rw [bM, ← am, ck]; have cR : (∑ i, ao Y x i * ao Y x i) = bz Y x x / c8 d n := by
   simp only [ao, bz, ei]
   exact aQ rfl fun i _ => by
    rw [io, bL, ← sq (sqrt _), sq_sqrt (dh hn).le]
  simpa [dotProduct, cR, fN (by omega) hY c3] using div_self (dh (d := d) hn).ne'
 have z : ∀ a : Fin n → ℝ, a2 Y a ^ 2 = ∫ q : Am d × Am d,
    ag (ak Y a q.1) * ag (ak Y a q.2) ∂r.prod r := fun a => by
  rw [integral_prod_mul (f := fun x => ag (ak Y a x)) (g := fun y => ag (ak Y a y)), sq]; rfl
 have cd : Integrable (fun a => a2 Y a ^ 2) (gC n) := by
  simp_rw [z]; exact Integrable.integral_prod_left (ν := r.prod r) ae
 have bt : ∀ o, af Y o ^ 4 ≤ 1 := fun o => by
  have h2 : |af Y o| ^ 2 ≤ 1 := by nlinarith [c0 o, ay (af Y o)]
  rw [show af Y o ^ 4 = (|af Y o| ^ 2) ^ 2 by rw [aT]; ring]
  nlinarith [aj (af Y o)]
 have hvar : (∫ a, a2 Y a ^ 2 ∂gC n) = 24 * ad d * ad (d - 1) *
    ∫ o in (0 : ℝ)..Real.pi, af Y o ^ 4 * sin o ^ (d - 1) := by
  simp_rw [z]; rw [fr ae]
  have cs : ∀ᵐ q : Am d × Am d ∂r.prod r, (∫ a, ag (ak Y a q.1) * ag (ak Y a q.2)
     ∂gC n) = 24 * af Y (arccos (inner ℝ q.1 q.2)) ^ 4 := by
   refine (kY hd).mono fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
   dsimp only [ak]
   rw [e7.2.2 (w x hx) (w y hy),
    ← c1 (by simpa [sD, sphere] using hx) (by simpa [sD, sphere] using hy)]
   congr 2; rw [ck, eO, dotProduct, bp, bz, ei]
   refine aQ rfl fun i _ => ?_
   simp only [ao, bL]
   rw [aO, io, ← sq (sqrt _), sq_sqrt (dh hn).le]
  have dl : Integrable (fun q : Am d × Am d =>
    24 * af Y (arccos (inner ℝ q.1 q.2)) ^ 4) (r.prod r) :=
   (aY (24 : ℝ)).mono' ((al.mul ((bv.continuous.comp
    (fy.comp (aB.inner aU))).pow
     4)).aestronglyMeasurable) (au fun q => by
    rw [ai, aJ (by positivity)]
    linarith [bt (arccos (inner ℝ q.1 q.2))])
  have bd : ∀ x ∈ sD d, (∫ y, 24 * af Y (arccos (inner ℝ x y)) ^ 4 ∂r) = 24 * (ad (d - 1) *
      ∫ o in (0 : ℝ)..Real.pi, af Y o ^ 4 * sin o ^ (d - 1)) := fun x hx => by
   rw [aG]; congr 1
   have hz := ey (m := d) (by omega) (by simpa [sD, sphere] using hx)
    (g := fun t => af Y (arccos t) ^ 4)
    (((bv.continuous.comp fy).pow 4).measurable)
    ⟨1, fun t _ => by rw [aJ (by positivity)]; exact bt _⟩
   refine hz.trans (a4 (ad (d - 1) * ·) ?_)
   exact d9 fun o b0 => by
    rw [dW pi_pos.le] at b0; rw [iE b0.1 b0.2]
  rw [cm cs, jC _ dl]
  change (∫ x in mS (0 : Am d) 1, (∫ y, 24 * af Y (arccos (inner ℝ x y)) ^ 4 ∂r) ∂rH d) = _
  rw [a0 aq bd, cI, aw, Measure.real, c9 (by omega)]; ring
 refine ⟨cd, hvar, ?_⟩
 rw [hvar]
 refine bE (bE (bE (by norm_num) (aI d)) (aI (d - 1))) ?_
 exact lT d bv.continuous h0
private lemma trispectrum_props {d d1 n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB d1 Y) :
  Ct (a2 Y) ∧
  Integrable (a2 Y) (gC n) ∧
  Integrable (fun a => a2 Y a ^ 2) (gC n) ∧
  (∫ a, a2 Y a ∂gC n) = 0 ∧
  (∫ a, a2 Y a ^ 2 ∂gC n) = 24 * ad d * ad (d - 1) *
    (∫ θ in (0 : ℝ)..Real.pi, af Y θ ^ 4 * sin θ ^ (d - 1)) ∧
  0 < ∫ a, a2 Y a ^ 2 ∂gC n := by
 have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA (show 1 ≤ d by omega)
 have := f5 n; obtain ⟨_, _, _, e1, hcd, h0, _, _, _, e0⟩ := dJ (by omega) hn hY
 let bv := (rH d).restrict (sD d); have o : ∀ x ∈ sD d, ‖ao Y x‖ = 1 := fun x hx => by
  have eE : ‖x‖ = 1 := by simpa [sD, sphere] using hx
  have hsq : ‖ao Y x‖ ^ 2 = 1 := by
   rw [← am, ck]; have cR : (∑ i, ao Y x i * ao Y x i) = bz Y x x / c8 d n := by
    simp only [ao, bz, ei]
    refine aQ rfl fun i _ => ?_
    rw [io, bL, ← sq (sqrt _), sq_sqrt (dh hn).le]
   simpa [dotProduct, cR, fN (by omega) hY eE] using div_self (dh hn).ne'
  nlinarith [aH (ao Y x)]
 have r : Ct (fun p : (Fin n → ℝ) × Am d => ag (ak Y p.1 p.2)) := by
  unfold ag ak ao; have : ∀ i, Ct (eP (Y i)) := fun i => (br (m := 0) (Y i)).continuous
  fun_prop
 obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ sD d, ∀ i : Fin n, |ao Y x i| ≤ M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose B hB using fun i : Fin n => (dw (0 : Am d) 1).exists_bound_of_continuousOn
    (((br (m := 0) (Y i)).continuous).div_const (bL d n)).continuousOn
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i => max (B i) 0, (bK (B ⟨0, hn⟩) 0).trans
    (Finset.le_sup' (fun i => max (B i) 0) (fB _)),
   fun x hx i => (show |ao Y x i| ≤ B i by
    simpa [ao, sD, sphere, ← abs_div] using hB i x hx).trans
    ((bB _ _).trans (Finset.le_sup' (fun j => max (B j) 0) (fB i)))⟩
 have cd : Ct (a2 Y) := by
  rw [Ct, fh]; intro w; let R := (∑ i : Fin n, (|w i| + 1)) * M
  refine continuousAt_of_dominated (bound := fun _ => R ^ 4 + 6 * R ^ 2 + 3)
   (au fun _ => (r.comp (al.prodMk bm)).aestronglyMeasurable)
   ?_ (aY _) (au fun _ => (r.comp (bm.prodMk al)).continuousAt)
  filter_upwards [fs w one_pos] with a ha
  filter_upwards [aE aq] with x hx
  have bd : |ak Y a x| ≤ R := by
   rw [ak]; dsimp only [R]; rw [dX]
   refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
   rw [aF]; have cs : |a i - w i| < 1 := by
    simpa [Real.dist_eq] using (dist_le_pi_dist a w i).trans_lt ha
   exact c6 (by linarith [(b5.mp cs).1, (b5.mp cs).2,
                 abs_sub_abs_le_abs_sub (a i) (w i)]) (hM.2 x hx i) (ay _) (by positivity)
  rw [ai]; unfold ag
  refine ((abs_add_le _ _).trans (fd (abs_sub _ _) (by norm_num : |(3 : ℝ)| ≤ 3))).trans ?_
  rw [cG, aF, ax (by norm_num : (0 : ℝ) < 6), cG]; linarith [cf (ay _) bd 4, cf (ay _) bd 2]
 have b0 : ∀ x ∈ sD d, Integrable (fun a => ag (ak Y a x) ^ 2)
   (gC n) ∧
   (∫ a, ag (ak Y a x) ^ 2 ∂gC n) = 24 := fun x hx =>
  have h1 := es (o x hx); have dt : Ms (fun a => ak Y a x) := cV _ fun i _ => (bT i).mul_const _
  ⟨(g5 (f := fun a => ak Y a x) (g := fun z => ag z ^ 2)
    (by change AEStronglyMeasurable _ (Measure.map (fun a : Fin n → ℝ => ∑ i, a i * ao Y x i) _)
        rw [h1]; exact da.aestronglyMeasurable)
    dt.aemeasurable).mp
    (by change Integrable _ (Measure.map (fun a : Fin n → ℝ => ∑ i, a i * ao Y x i) _)
        rw [h1]; exact da),
   by simpa [ak, sq, real_inner_self_eq_norm_sq, o x hx] using e7.2.2 (o x hx) (o x hx)⟩
 have bt : Integrable
   (fun p : (Fin n → ℝ) × Am d => ag (ak Y p.1 p.2) ^ 2)
   ((gC n).prod bv) := by
  refine ⟨(r.pow 2).aestronglyMeasurable, (ea _).mpr ?_⟩
  have c2 : AEMeasurable (fun p : (Fin n → ℝ) × Am d =>
    ofReal (ag (ak Y p.1 p.2) ^ 2)) ((gC n).prod bv) :=
   (bb.comp (r.pow 2).measurable).aemeasurable
  have d2 : ∀ p : (Fin n → ℝ) × Am d, ofReal ‖ag (ak Y p.1 p.2) ^ 2‖ =
    ofReal (ag (ak Y p.1 p.2) ^ 2) := fun _ => by
   rw [ai, aJ (aj _)]
  simp_rw [d2]; rw [i9 _ c2]
  have eu : (∫⁻ x, ∫⁻ a, ofReal (ag (ak Y a x) ^ 2) ∂gC n ∂bv) = ∫⁻ _, ofReal 24 ∂bv :=
   eZ ((aE aq).mono fun x hx => (dB (b0 x hx).1 (au fun _ => aj _)).symm.trans
     (a4 ofReal (b0 x hx).2))
  rw [eu, dV]; exact eh b7 (measure_lt_top _ _)
 have ae : Integrable (fun p : (Fin n → ℝ) × Am d => ag (ak Y p.1 p.2))
   ((gC n).prod bv) :=
  ((bt.add (aY 1)).div_const 2).mono' r.aestronglyMeasurable
   (au fun p => by
    simpa [Real.norm_eq_abs] using fW (ag (ak Y p.1 p.2)) 1)
 have c3 : (∫ a, a2 Y a ∂gC n) = 0 := by
  change (∫ a, (∫ x, ag (ak Y a x) ∂bv) ∂gC n) = 0; rw [fr ae]
  refine (cm ((aE aq).mono fun x hx => ?_)).trans
   (integral_zero _ _)
  have h1 := es (o x hx)
  rw [← dL (φ := fun a => ak Y a x) (f := ag) (cV _ fun i _ => (bT i).mul_const _).aemeasurable
   (by change AEStronglyMeasurable _ (Measure.map (fun a : Fin n → ℝ => ∑ i, a i * ao Y x i) _)
       rw [h1]
       exact (show Ct ag by unfold ag; fun_prop).aestronglyMeasurable),
   show Measure.map (fun a => ak Y a x) _ = _ from h1, e7.1]
 obtain ⟨c0, c1, dl⟩ := lq hd hn hY; exact ⟨cd, ae.integral_prod_left, c0, c3, c1, dl⟩
private lemma jQ {d : ℕ} (hd : 3 ≤ d) {f : Am d → ℝ}
  (hf : ContDiff ℝ 1 f) {o : ℝ} (z : 0 < o) :
  du f o = (π * ad (d - 1) / (2 * o)) *
   ∫ p, (if |f p.1| < o then |fderiv ℝ f p.1 p.2| else 0) ∂aC d := by
 have := d8 d; rw [smoothed_crofton hd hf z]
 let K : Am d × Am d → ℝ := fun p => if |f p.1| < o then |fderiv ℝ f p.1 p.2| else 0
 have cs : Ct (fun p : Am d × Am d => fderiv ℝ f p.1 p.2) :=
  isBoundedBilinearMap_apply.continuous.comp (((hf.continuous_fderiv a1).comp aB).prodMk aU)
 have bt : Ms K := cZ
  (ca (bl.comp (hf.continuous.comp aB)) al).measurableSet (bl.comp cs).measurable aK
 obtain ⟨B, hB⟩ := (dw (0 : Am d) 1).exists_bound_of_continuousOn
  (hf.continuous_fderiv a1).continuousOn
 have bd : (volume.restrict (Ioc 0 (2 * π))) univ < ⊤ := by
  rw [et, iq]; exact b7
 have : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * π))) := ⟨bd⟩
 have b0 : Ct (fun q : (Am d × Am d) × ℝ => aP q.2 q.1) := (((bJ.comp aU).smul (aB.comp aB)).add
   ((bF.comp aU).smul (aU.comp aB))).prodMk
   (((bF.comp aU).neg.smul (aB.comp aB)).add ((bJ.comp aU).smul (aU.comp aB)))
 have cR : Integrable (fun q : (Am d × Am d) × ℝ => K (aP q.2 q.1))
   ((aC d).prod (volume.restrict (Ioc 0 (2 * π)))) :=
  (aY (max B 0)).mono' (bt.comp b0.measurable).aestronglyMeasurable (by
   filter_upwards [(Measure.QuasiMeasurePreserving.ae
    Measure.quasiMeasurePreserving_fst (gm (show 1 ≤ d by omega)))]
    with ⟨⟨u, v⟩, φ⟩ ⟨hu, hv, huv⟩
   have r : inner ℝ v u = 0 := by rw [a5, huv]
   have h1 : ‖cos φ • u + sin φ • v‖ = 1 := by
    have hsq : ‖cos φ • u + sin φ • v‖ ^ 2 = 1 := by
     rw [← am, bR, a7, a7]; simp only [aN, ar, bk, am, hu, hv, huv, r, bM, aX, bD]
     linear_combination cX φ
    nlinarith [aH (cos φ • u + sin φ • v)]
   have h2 : ‖-(sin φ) • u + cos φ • v‖ = 1 := by
    have hsq : ‖-(sin φ) • u + cos φ • v‖ ^ 2 = 1 := by
     rw [← am, bR, a7, a7]; simp only [aN, ar, bk, am, hu, hv, huv, r, bM, aX, bD]
     linear_combination cX φ
    nlinarith [aH (-(sin φ) • u + cos φ • v)]
   rw [ai, aJ (by dsimp only [K]; split_ifs <;> positivity)]
   dsimp only [K, aP]; split_ifs
   · have bv : |fderiv ℝ f (cos φ • u + sin φ • v)
      (-(sin φ) • u + cos φ • v)| ≤
      ‖fderiv ℝ f (cos φ • u + sin φ • v)‖ := by
      simpa only [ai, h2, aX] using
       (fderiv ℝ f (cos φ • u + sin φ • v)).le_opNorm (-(sin φ) • u + cos φ • v)
     exact (bv.trans (hB _ (by simpa using h1))).trans (bB _ _)
   · exact bK _ _)
 simp_rw [cU (by positivity : (0 : ℝ) ≤ 2 * π)]
 change (ad (d - 1) / (4 * o)) * (∫ p, (∫ φ in Ioc 0 (2 * π), K (aP φ p)) ∂aC d) = _; rw [fr cR]
 have w : ∀ φ : ℝ, (∫ p, K (aP φ p) ∂aC d) = ∫ p, K p ∂aC d := fun φ => by
  have cd : Ms (aP (k := d + 1) φ) := (((aB.const_smul (cos φ)).add (aU.const_smul (sin φ))).prodMk
    ((aB.const_smul (-(sin φ))).add (aU.const_smul (cos φ)))).measurable
  rw [← dL cd.aemeasurable (by rw [fm (by omega) φ]; exact bt.aestronglyMeasurable),
   fm (by omega) φ]
 simp_rw [w, cI, aw, Measure.real, iq, cv, eg (by positivity : (0 : ℝ) ≤ 2 * π)]
 dsimp only [K]; field_simp [z.ne']; ring
private lemma lX {d : ℕ} (hd : 3 ≤ d) {ρ r ae o : ℝ}
  (_ : 0 < ae) (b0 : 0 < o) (cR : ae ^ 2 = o ^ 2 / (d : ℝ))
  {eu : aa d} (z : ‖eu‖ = 1) :
  (∫ w in mS (0 : aa d) 1, (1 / π) * (3 * ρ ^ 4 - 6 * ρ ^ 2 * (r / ae) ^ 2 * inner ℝ eu w ^ 2 -
    (r / ae) ^ 4 * inner ℝ eu w ^ 4) ∂rH (d - 1)) =
  (ad (d - 1) / π) *
   (3 * ρ ^ 4 - 6 * ρ ^ 2 * (r / o) ^ 2 - 3 * (d : ℝ) / ((d : ℝ) + 2) * (r / o) ^ 4) := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
 have c0 : 1 ≤ k := by omega
 have := bA c0; let γ : ℝ := r / ae
 have c3 : ∀ m : ℕ, IntegrableOn (fun w : aa (k + 1) => inner ℝ eu w ^ m)
   (mS 0 1) (rH k) := fun m =>
  (aY (1 : ℝ)).mono'
   (((al.inner bm).pow m).aestronglyMeasurable)
   ((aE aq).mono fun w hw => by
    have dl : ‖w‖ = 1 := by simpa using hw
    change ‖inner ℝ eu w ^ m‖ ≤ 1; rw [ai, cG]
    exact c5 (ay _) (by simpa [z, dl] using cz eu w))
 have cd : IntegrableOn (fun _ : aa (k + 1) => 3 * ρ ^ 4) (mS 0 1) (rH k) := aY _
 have c1 := (c3 2).const_mul (6 * ρ ^ 2 * γ ^ 2); have dt := (c3 4).const_mul (γ ^ 4)
 have h1 := bW (cd.sub c1) dt; dsimp only [Pi.sub_apply] at h1; have hsq := iW hd z
 have c2 := iT hd z; simp only [bN] at hsq c2 ⊢
 rw [aG, h1, bW cd c1, aG (6 * ρ ^ 2 * γ ^ 2), aG (γ ^ 4), cI, aw, Measure.real, c9 c0, hsq, c2]
 set D : ℝ := ((k + 1 : ℕ) : ℝ); have hD : 0 < D := by positivity
 have bt : γ ^ 2 = D * (r / o) ^ 2 := by
  dsimp only [γ]; rw [div_pow, div_pow, cR]; field_simp [hD.ne', b0.ne']
 have cs : γ ^ 4 = D ^ 2 * (r / o) ^ 4 := by
  rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, bt]; ring
 rw [bt, cs]; field_simp [pi_pos.ne', hD.ne', (show D + 2 ≠ 0 by linarith)]
private lemma lP {d : ℕ} (hd : 3 ≤ d) :
  ((rH d).restrict (sD d)) {u : Am d | ¬ |u 0| < 1} = 0 := by
 have ae : {u : Am d | ¬ |u 0| < 1} ∩ sD d ⊆
   {ab 0, -(ab 0 : Am d)} := fun u ⟨bv, hs⟩ => by
  have bt : ‖u‖ = 1 := by simpa [sD, sphere] using hs
  have b0 : |u 0| ≤ 1 := by simpa [bt] using cz (ab 0) u
  have o : |u 0| = 1 := le_antisymm b0 (d7.mp bv); have hsq := EuclideanSpace.norm_sq_eq u
  simp only [ai, aT, bt, bM] at hsq
  have cs : (∑ i : Fin (d + 1), u i ^ 2) = u 0 ^ 2 + ∑ j : Fin d, u j.succ ^ 2 := kL _
  have cd : u 0 ^ 2 = 1 := by rw [← aT, o, bM]
  have w : (∑ j : Fin d, u j.succ ^ 2) = 0 := by linarith
  have bd : ∀ j : Fin d, u j.succ = 0 := fun j =>
   sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => aj _).mp w j (fB j))
  rcases eq_or_eq_neg_of_abs_eq o with h1 | h1
  · exact Set.mem_insert_iff.mpr (inl (by
     ext i; refine cases (by simp [h1, aD])
      (fun j => by simp [bd j, aD]) i))
  · exact Set.mem_insert_iff.mpr (inr (Set.mem_singleton_iff.mpr (by
     ext i; refine cases (by simp [h1, aD])
      (fun j => by simp [bd j, aD]) i)))
 have r : ∀ z : Am d, rH d ({z} : Set (Am d)) = 0 := fun z => by
  rw [eV]
  have : hM (d : ℝ) ({z} : Set (Am d)) = 0 := @ig _ _ _ (k5 (X := Am d)
    (show (0 : ℝ) < d by positivity)) z
  simp [this]
 rw [show sD d = mS (0 : Am d) 1 from rfl, Measure.restrict_apply' aq]
 exact gu ae (measure_union_null (r _) (r _))
private lemma var_ge_trispectrum {d ae n : ℕ} (hd : 3 ≤ d) (d2 : 1 ≤ ae)
  (hn : 0 < n) {Y : Fin n → Poly d} (hY : hB ae Y) :
  let covInt := ∫ θ in (0 : ℝ)..Real.pi, (3 * af Y θ ^ 4 -
    6 * af Y θ ^ 2 * (deriv (af Y) θ / ap d ae) ^ 2 -
    (3 * (d : ℝ) / ((d : ℝ) + 2)) * (deriv (af Y) θ / ap d ae) ^ 4) *
    sin θ ^ (d - 1)
  let f4 := ∫ θ in (0 : ℝ)..Real.pi, af Y θ ^ 4 * sin θ ^ (d - 1)
  (ad (d - 1) ^ 2 * sqrt (a9 d ae) * covInt) ^ 2 / (24 * ad d * ad (d - 1) * f4) ≤
    variance (rV Y) (gC n) := by
 intro covInt f4; let μ := gC n; have := f5 n; have := d8 d
 have : IsFiniteMeasure ((rH d).restrict (sD d)) := bA (show 1 ≤ d by omega)
 have := bA (show 1 ≤ d - 1 by omega)
 obtain ⟨hZ, hy, mR, mx, hTvar, hTpos⟩ := trispectrum_props hd hn hY
 obtain ⟨bd, hj, c0, mf⟩ := i7 (by omega) d2 hn hY
 obtain ⟨_, _, _, _, mb, _, _, _, _, m8⟩ := dJ (by omega) hn hY; have hE : 0 < bL d n := jH hn
 have mm : 0 < a9 d ae := gL (by omega) d2; have hi : 0 < sqrt (a9 d ae) := bO.mpr mm
 have ih : 0 < ap d ae := el (by omega) d2; let bt : ℝ → (Fin n → ℝ) → ℝ := fun ε a => du (ak Y a) ε
 have cd : ∀ a : Fin n → ℝ, ak Y a =
   eP (∑ i : Fin n, MvPolynomial.C (a i / bL d n) * Y i) := fun a =>
  funext fun x => by
   simp only [ak, ao, dQ, dz, eS]
   exact aQ rfl fun i _ => by ring
 have cs : ∀ {ε : ℝ}, 0 < ε → ∀ a : Fin n → ℝ,
   0 ≤ bt ε a ∧ bt ε a ≤ ((ae : ℝ) + 1) * ad (d - 1) := fun {ε} gn a => by
  dsimp only [bt]; rw [cd a]
  refine smoothed_le_deg hd d2 _ (IsHomogeneous.sum _ _ _ fun i _ => ?_) gn
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (d + 1)) (a i / bL d n)).mul (hY.1 i).1
 have f2 : ∀ (a : Fin n → ℝ) (p : Am d × Am d), fderiv ℝ (ak Y a) p.1 p.2 =
    sqrt (a9 d ae) * ∑ i, a i * av Y ae p.1 p.2 i := fun a p => by
  have h6 := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
   (((br (m := 1) (Y i)).differentiable a1 p.1).hasFDerivAt.const_mul (a i / bL d n))
  rw [(h6.congr_of_eventuallyEq (au fun x => by
   simp only [ak, ao, gz]
   exact aQ rfl fun i _ => by ring)).fderiv]
  simp only [jk, e4, aw, av, b1]
  exact aQ rfl fun i _ => by field_simp [hE.ne', hi.ne']
 have c1 : ∀ i : Fin n, Ct (fun p : Am d × Am d => av Y ae p.1 p.2 i) := fun i => by
  rw [show (fun p : Am d × Am d => av Y ae p.1 p.2 i) = fun p =>
   (∑ r : Fin (d + 1), p.2 r * eP (pderiv r (Y i)) p.1) / (bL d n * sqrt (a9 d ae)) from
   funext fun p => by simp [av, kk]]
  exact (eA _ fun r _ => (((cA) r).comp aU).mul ((br (m := 0) _).continuous.comp aB)).div_const _
 have bv : ∀ i : Fin n, Ct (fun u : Am d => ao Y u i) := fun i =>
  ((br (m := 0) (Y i)).continuous).div_const _
 have c2 : ∀ {ε : ℝ}, 0 < ε → Ms (bt ε) := fun {ε} gn => by
  have mu : bt ε = fun a => (π * ad (d - 1) / (2 * ε)) * ∫ p, (if |ak Y a p.1| < ε then
     |sqrt (a9 d ae) * ∑ i, a i * av Y ae p.1 p.2 i| else 0) ∂aC d :=
   funext fun a => by
    dsimp only [bt]; rw [jQ hd (by rw [cd a]; exact br _) gn]; simp_rw [f2]
  rw [mu]
  have mo : Ms (fun q : (Fin n → ℝ) × (Am d × Am d) =>
    |ak Y q.1 q.2.1|) :=
   bl.measurable.comp (cV Finset.univ fun i _ => ((bT i).comp cq).mul
     ((bv i).measurable.comp (cq.comp cL)))
  have ma : Ms (fun q : (Fin n → ℝ) × (Am d × Am d) =>
    |sqrt (a9 d ae) * ∑ i, q.1 i * av Y ae q.2.1 q.2.2 i|) :=
   bl.measurable.comp ((cV Finset.univ fun i _ => ((bT i).comp cq).mul
     ((c1 i).measurable.comp cL)).const_mul _)
  have gp : Ms (fun q : (Fin n → ℝ) × (Am d × Am d) => if |ak Y q.1 q.2.1| < ε then
     |sqrt (a9 d ae) * ∑ i, q.1 i * av Y ae q.2.1 q.2.2 i| else 0) :=
   cZ (jp mo aK) ma aK
  exact aK.mul gp.stronglyMeasurable.integral_prod_right'.measurable
 let o : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
 have b0 : ∀ k, 0 < o k := fun k => by dsimp only [o]; positivity
 have f3 : Tendsto o atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, au b0⟩
 have e1 : ∀ᵐ a ∂μ, Tendsto (fun k => bt (o k) a) atTop
   (𝓝 (rV Y a)) := by
  filter_upwards [ae_regular_harm hd d2 hn hY] with a me
  have dl : ContDiff ℝ 1 (ak Y a) := by rw [cd a]; exact br _
  have hsc : ak Y a = fun x => (bL d n)⁻¹ * ∑ i, a i * eP (Y i) x := funext fun x => by
    simp only [ak, ao, b1, ek]
    exact aQ rfl fun i _ => by ring
  have h8 : ∀ x ∈ sD d, ak Y a x = 0 → aL (ak Y a) x ≠ 0 := fun x hx h0 mN => me x hx
    ((eR.mp (dq hsc x ▸ h0)).resolve_left (inv_ne_zero hE.ne')) (by
     have h6 : DifferentiableAt ℝ (fun y => ∑ i, a i * eP (Y i) y) x :=
      (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => (((br (m := 1) (Y i)).differentiable a1
        x).hasFDerivAt.const_mul (a i))).differentiableAt.congr_of_eventuallyEq
       (au fun y => by simp [Finset.sum_apply])
     have mK : fderiv ℝ (ak Y a) x = (bL d n)⁻¹ • fderiv ℝ (fun y => ∑ i, a i * eP (Y i) y) x := by
      simpa [← hsc] using (h6.hasFDerivAt.const_mul (bL d n)⁻¹).fderiv
     have mY : dN (ak Y a) x = (bL d n)⁻¹ • dN (fun y => ∑ i, a i * eP (Y i) y) x :=
      ext_inner_right ℝ fun v => by
       rw [gF, aN, bk, gF, mK]; rfl
     have m4 : aL (ak Y a) x = (bL d n)⁻¹ • aL (fun y => ∑ i, a i * eP (Y i) y) x := by
      simp only [aL, mY, ar, smul_sub, c7]
     exact (smul_eq_zero.mp (m4 ▸ mN)).resolve_left (inv_ne_zero hE.ne'))
  have mc : {x ∈ sD d | ak Y a x = 0} = {x ∈ sD d | (∑ i, a i * eP (Y i) x) = 0} := by
   ext x; simp [hsc, inv_ne_zero hE.ne']
  rw [rV, riemannianNodalVolume, ← mc]; exact (tubular_nodal_lim hd dl h8).2.comp f3
 have d1 : AEMeasurable (rV Y) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun k => (c2 (b0 k)).aemeasurable) e1
 let Bmax : ℝ := ((ae : ℝ) + 1) * ad (d - 1)
 have hk : ∀ᵐ a ∂μ, 0 ≤ rV Y a ∧ rV Y a ≤ Bmax :=
  e1.mono fun a ha => ⟨ge_of_tendsto' ha fun k => (cs (b0 k) a).1,
   le_of_tendsto' ha fun k => (cs (b0 k) a).2⟩
 let mL := ∫ b, rV Y b ∂μ
 have hL2 : Integrable (fun a => (rV Y a - mL) ^ 2) μ := (aY ((Bmax + |mL|) ^ 2)).mono'
   ((d1.sub_const _).pow_const 2).aestronglyMeasurable
   (hk.mono fun a ha => by
    rw [ai, aJ (aj _), ← aT]
    exact cf (ay _) ((abs_sub _ _).trans (fd (by rw [aJ ha.1]; exact ha.2) le_rfl)) 2)
 have mD : Integrable (fun a => rV Y a * a2 Y a) μ :=
  (hy.abs.const_mul Bmax).mono' (d1.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
   (hk.mono fun a ha => by
    rw [ai, aF, aJ ha.1]
    exact dD ha.2 (ay _))
 have m2 : (∫ a, rV Y a * a2 Y a ∂μ) ^ 2 / (∫ a, a2 Y a ^ 2 ∂μ) ≤ variance (rV Y) μ := by
  rw [variance_eq_integral d1]; let c := (∫ a, rV Y a * a2 Y a ∂μ) / (∫ a, a2 Y a ^ 2 ∂μ)
  have hP : Integrable (fun a => (rV Y a - mL) * a2 Y a) μ :=
   (mD.sub (hy.const_mul mL)).congr (au fun _ => (sub_mul _ _ _).symm)
  have hl : (∫ a, (rV Y a - mL) * a2 Y a ∂μ) = ∫ a, rV Y a * a2 Y a ∂μ := by
   simp_rw [sub_mul]; rw [bW mD (hy.const_mul mL), aG, mx, bD, cv]
  have hnn : 0 ≤ ∫ a, ((rV Y a - mL) - c * a2 Y a) ^ 2 ∂μ := dx fun _ => aj _
  rw [show (fun a => ((rV Y a - mL) - c * a2 Y a) ^ 2) = fun a => ((rV Y a - mL) ^ 2 -
     2 * c * ((rV Y a - mL) * a2 Y a)) +
     c ^ 2 * a2 Y a ^ 2 from funext fun _ => by ring,
   b9 (f := fun a => (rV Y a - mL) ^ 2 - 2 * c * ((rV Y a - mL) * a2 Y a))
    (g := fun a => c ^ 2 * a2 Y a ^ 2)
    (hL2.sub (hP.const_mul _)) (mR.const_mul _),
   bW (f := fun a => (rV Y a - mL) ^ 2)
    (g := fun a => 2 * c * ((rV Y a - mL) * a2 Y a))
    hL2 (hP.const_mul _), aG, aG, hl] at hnn
  have hsc : -2 * c * (∫ a, rV Y a * a2 Y a ∂μ) + c ^ 2 * (∫ a, a2 Y a ^ 2 ∂μ) =
    -((∫ a, rV Y a * a2 Y a ∂μ) ^ 2 / (∫ a, a2 Y a ^ 2 ∂μ)) := by
   dsimp only [c]; field_simp [hTpos.ne']; ring
  linarith
 suffices hcov : (∫ a, rV Y a * a2 Y a ∂μ) = ad (d - 1) ^ 2 * sqrt (a9 d ae) * covInt by
  rwa [hcov, hTvar] at m2
 have gs : Tendsto (fun k => ∫ a, bt (o k) a * a2 Y a ∂μ) atTop
   (𝓝 (∫ a, rV Y a * a2 Y a ∂μ)) :=
  iJ (fun a => Bmax * ‖a2 Y a‖)
   (fun k => (c2 (b0 k)).aestronglyMeasurable.mul hZ.aestronglyMeasurable)
   (hy.norm.const_mul Bmax)
   (fun k => au fun a => by
    rw [norm_mul, ai, aJ (cs (b0 k) a).1]
    exact dD (cs (b0 k) a).2 (aH _))
   (e1.mono fun _ ha => ha.mul dR)
 let e0 : Am d := ab 0
 have hA : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ sD d, (∫ a, bt ε a * ag (ak Y a x) ∂μ) =
    ∫ a, bt ε a * ag (ak Y a e0) ∂μ := fun {ε} gn x hx => by
  obtain ⟨Q, hQ⟩ := cy (aS 0) (by simpa [sD, sphere] using hx)
  choose c hc using fun i : Fin n => hY.2.2 _ (j5 Q (hY.1 i))
  have md : Matrix.of c * (Matrix.of c).transpose = 1 := by
   ext i j
   have fc : (∫ z in sD d, eP (az Q (Y i)) z * eP (az Q (Y j)) z
     ∂(hM (d : ℝ))) = if i = j then 1 else 0 := by
    simp_rw [ib]
    rw [ga, ec Q (f := fun z => eP (Y i) z * eP (Y j) z)
     ((br (m := 0) (Y i)).continuous.mul (br (m := 0) (Y j)).continuous).aestronglyMeasurable,
     ← ga, hY.2.1]
   have mi : ∀ r s : Fin n, IntegrableOn (fun z => eP (Y r) z * eP (Y s) z)
     (sD d) (hM (d : ℝ)) := fun r s => by
    have hR := (br (m := 0) (Y r)).continuous.mul (br (m := 0) (Y s)).continuous
    obtain ⟨B, hB⟩ := (dw (0 : Am d) 1).exists_bound_of_continuousOn hR.continuousOn
    exact (dS (C := B) (hs := (jP (by omega)).2.ne)).mono'
     hR.aestronglyMeasurable
     ((aE aq).mono fun z hz => hB z hz)
   have ml : ∀ z, eP (az Q (Y i)) z * eP (az Q (Y j)) z =
     ∑ r, ∑ s, (c i r * c j s) * (eP (Y r) z * eP (Y s) z) := fun z => by
    rw [← hc i, ← hc j, dQ, dQ, dX]; exact aQ rfl fun r _ => by
     rw [b1]; exact aQ rfl fun s _ => by
      simp [dz, eS]; ring
   simp_rw [ml] at fc
   rw [eG _ fun r _ => integrable_finsetSum _ fun s _ => (mi r s).const_mul _] at fc
   simp_rw [eG _ fun s _ => (mi _ s).const_mul _, aG, hY.2.1] at fc
   simpa [Matrix.mul_apply, Matrix.one_apply] using fc
  have m3 : Orthonormal ℝ (fun j : Fin n => toLp 2 fun i => c i j) := eY.mpr fun k l => by
    have h := a4 (fun A : Matrix (Fin n) (Fin n) ℝ => A k l) (mul_eq_one_comm.mp md)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
     Matrix.one_apply, mul_comm] using h
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun a j => ∑ i, a i * c i j
  have hg : Measure.map T μ = μ := f6 m3
  have hr : ∀ a, ak Y (T a) = ak Y a ∘ Q := fun a => funext fun z => by
   simp only [ak, ao, T, eB, ← ib, ← hc, dQ, dz, eS, dX, b1, ei]
   rw [e9]; exact aQ rfl fun _ _ => aQ rfl fun _ _ => by ring
  have mv : ∀ a, bt ε (T a) = bt ε a := fun a => by
   have dl : ContDiff ℝ 1 (ak Y a) := by rw [cd a]; exact br _
   dsimp only [bt, du]; congr 1; simp_rw [hr a, eB, lD (dl.differentiable a1) Q, Q.symm.norm_map]
   exact ec Q (cZ (ca (bl.comp dl.continuous) al).measurableSet (bf.comp (gl dl)).measurable
    aK).aestronglyMeasurable
  have hw : Ct ag := by unfold ag; fun_prop
  have hgm : AEStronglyMeasurable (fun a => bt ε a * ag (ak Y a x)) μ :=
   (c2 gn).aestronglyMeasurable.mul ((hw.comp (eA _ fun i _ => (fA i).mul al)).aestronglyMeasurable)
  have mJ : Ms T := measurable_of_coordinates fun _ => cV _ fun i _ => (bT i).mul_const _
  have hf_ae : AEStronglyMeasurable (fun a => bt ε a * ag (ak Y a e0))
    (Measure.map T μ) := by
   rw [hg]; exact (c2 gn).aestronglyMeasurable.mul
    ((hw.comp (eA _ fun i _ => (fA i).mul al)).aestronglyMeasurable)
  have h1 := dL (μ := μ) (φ := T) (f := fun a => bt ε a * ag (ak Y a e0)) mJ.aemeasurable hf_ae
  rw [hg] at h1; rw [h1]
  exact cm (au fun a => by
   dsimp only; rw [mv a, dq (hr a) e0]; dsimp only [Function.comp_apply, e0]
   rw [hQ])
 have hm : ∀ k : ℕ, (∫ a, bt (o k) a * a2 Y a ∂μ) =
   ad d * ∫ a, bt (o k) a * ag (ak Y a e0) ∂μ := fun k => by
  let ho := (rH d).restrict (sD d)
  have gp : Ms (fun q : (Fin n → ℝ) × Am d => bt (o k) q.1 * ag (ak Y q.1 q.2)) :=
   ((c2 (b0 k)).comp cq).mul
    ((show Ct ag by unfold ag; fun_prop).comp
     (eA _ fun i _ => ((fA i).comp aB).mul ((bv i).comp aU))).measurable
  have mV : Integrable (fun q : (Fin n → ℝ) × Am d =>
    bt (o k) q.1 * ag (ak Y q.1 q.2)) (μ.prod ho) := by
   refine ⟨gp.aestronglyMeasurable, (ea _).mpr ?_⟩
   rw [i9 (f := fun q : (Fin n → ℝ) × Am d => ofReal ‖bt (o k) q.1 * ag (ak Y q.1 q.2)‖)
    (bb.comp (bf.measurable.comp gp)).aemeasurable]
   refine b2 (kU ?_)
    (show (∫⁻ _, ofReal (Bmax * 13) ∂ho) < ⊤ by
     rw [dV]
     exact eh b7 (measure_lt_top _ _))
   filter_upwards [aE aq] with x hx
   have hF : ‖x‖ = 1 := by simpa [sD, sphere] using hx
   have mg := es (bd x hF)
   have mA : Integrable (fun a => ag (ak Y a x) ^ 2) μ :=
    (g5 (f := fun a => ak Y a x) (g := fun z => ag z ^ 2)
     (by change AEStronglyMeasurable _ (Measure.map (fun a : Fin n → ℝ => ∑ i, a i * ao Y x i) _)
         rw [mg]; exact da.aestronglyMeasurable)
     (cV _ fun i _ => (bT i).mul_const _).aemeasurable).mp
     (by change Integrable _ (Measure.map (fun a : Fin n → ℝ => ∑ i, a i * ao Y x i) _)
         rw [mg]; exact da)
   have ms : (∫ a, ag (ak Y a x) ^ 2 ∂μ) = 24 := by
    simpa [ak, sq, real_inner_self_eq_norm_sq, bd x hF] using e7.2.2 (bd x hF) (bd x hF)
   have hS : 0 ≤ Bmax := aW (by positivity) (aI (d - 1)).le
   calc (∫⁻ a, ofReal ‖bt (o k) a * ag (ak Y a x)‖ ∂μ)
         ≤ ∫⁻ a, ofReal (Bmax * ((ag (ak Y a x) ^ 2 + 1) / 2)) ∂μ := fI fun a => dk (by
           rw [norm_mul, ai, aJ (cs (b0 k) a).1, ai]
           exact c6 (cs (b0 k) a).2
            (by simpa using fW (ag (ak Y a x)) 1)
            (ay _) hS)
    _ ≤ ofReal (Bmax * 13) := by
     have m5 : Integrable (fun a => Bmax * ((ag (ak Y a x) ^ 2 + 1) / 2)) μ :=
      ((mA.add (aY 1)).div_const 2).const_mul Bmax
     rw [← dB m5 (au fun _ => aW hS (by positivity)), aG, jG, b9 mA (aY 1), ms, jx, aw, jB, b4]
     exact dk (by nlinarith)
  have e2 : ∀ a, bt (o k) a * a2 Y a = ∫ x, bt (o k) a * ag (ak Y a x) ∂ho := fun a => by
   dsimp only [a2, ho]; rw [aG]
  simp_rw [e2]; rw [fr mV]; dsimp only [ho, sD, sphere]
  rw [a0 aq fun x hx => hA (b0 k) x hx, cI, aw, Measure.real, c9 (by omega)]
 let hK : (Am d × Am d) → ℝ → ℝ := fun p ε =>
  (1 / (2 * ε)) * ∫ a, (if |∑ i, a i * ao Y p.1 i| < ε then
   |∑ i, a i * av Y ae p.1 p.2 i| * ag (∑ i, a i * ao Y e0 i) else 0) ∂μ
 let Kinf : Am d × Am d → ℝ := fun p => (1 / π) * (3 * inner ℝ (ao Y p.1) (ao Y e0) ^ 4 -
   6 * inner ℝ (ao Y p.1) (ao Y e0) ^ 2 * inner ℝ (av Y ae p.1 p.2) (ao Y e0) ^ 2 -
   inner ℝ (av Y ae p.1 p.2) (ao Y e0) ^ 4)
 have g2 : ∀ k : ℕ, (∫ a, bt (o k) a * ag (ak Y a e0) ∂μ) = π * ad (d - 1) * sqrt (a9 d ae) *
    ∫ p, hK p (o k) ∂aC d := fun k => by
  let J : (Fin n → ℝ) × (Am d × Am d) → ℝ := fun q => if |∑ i, q.1 i * ao Y q.2.1 i| < o k then
    |∑ i, q.1 i * av Y ae q.2.1 q.2.2 i| * ag (∑ i, q.1 i * ao Y e0 i) else 0
  have mF : Ms J := cZ
   (jp (bl.measurable.comp
    (cV Finset.univ fun i _ => ((bT i).comp cq).mul ((bv i).measurable.comp (cq.comp cL)))) aK)
   ((bl.measurable.comp (cV Finset.univ fun i _ => ((bT i).comp cq).mul
     ((c1 i).measurable.comp cL))).mul
    ((show Ct ag by unfold ag; fun_prop).measurable.comp
     (cV Finset.univ fun i _ => ((bT i).comp cq).mul aK)))
   aK
  have mQ : Integrable J (μ.prod (aC d)) := by
   refine ⟨mF.aestronglyMeasurable, (ea _).mpr ?_⟩
   rw [i9 (f := fun q : (Fin n → ℝ) × (Am d × Am d) => ofReal ‖J q‖)
    (bb.comp (bf.measurable.comp mF)).aemeasurable]
   refine b2 (kU ?_)
    (show (∫⁻ _, ofReal 13 ∂aC d) < ⊤ by simp)
   filter_upwards [gm (by omega)] with p hp
   obtain ⟨mr, mO⟩ := fj (c0 p hp).1 (bY 2); obtain ⟨mz, mI⟩ := fj (bd e0 (aS 0)) da
   calc (∫⁻ a, ofReal ‖J (a, p)‖ ∂μ)
         ≤ ∫⁻ a, ofReal (((∑ i, a i * av Y ae p.1 p.2 i) ^ 2 +
           ag (∑ i, a i * ao Y e0 i) ^ 2) / 2) ∂μ :=
          fI fun a => dk (by
           dsimp only [J]; split_ifs
           · rw [ai, aF, abs_abs]
             exact fW (∑ i, a i * av Y ae p.1 p.2 i) (ag (∑ i, a i * ao Y e0 i))
           · rw [dA]; positivity)
    _ ≤ ofReal 13 := by
     have mt : Integrable (fun a => ((∑ i, a i * av Y ae p.1 p.2 i) ^ 2 +
      ag (∑ i, a i * ao Y e0 i) ^ 2) / 2) μ := (mr.add mz).div_const 2
     rw [← dB mt (au fun _ => by positivity), jG, b9 mr mz, mO, gB.2.1, mI, e7.2.1]
     exact dk (by norm_num)
  have g0 : ∀ a, bt (o k) a * ag (ak Y a e0) = (π * ad (d - 1) * sqrt (a9 d ae) * (1 / (2 * o k))) *
     ∫ p, J (a, p) ∂aC d := fun a => by
   dsimp only [bt]; rw [jQ hd (by rw [cd a]; exact br _) (b0 k), aR, ← e3]
   have l8 : ∀ p, (if |ak Y a p.1| < o k then
     |fderiv ℝ (ak Y a) p.1 p.2| else 0) * ag (ak Y a e0) =
     sqrt (a9 d ae) * J (a, p) := fun p => by
    change (if |ak Y a p.1| < o k then
      |fderiv ℝ (ak Y a) p.1 p.2| else 0) * ag (ak Y a e0) =
     sqrt (a9 d ae) * (if |ak Y a p.1| < o k then
      |∑ i, a i * av Y ae p.1 p.2 i| * ag (ak Y a e0) else 0)
    split_ifs
    · rw [f2 a p, aF, ax hi, aR]
    · ring
   simp_rw [l8]; rw [aG]; ring
  simp_rw [g0]; rw [aG, fr mQ]
  have e2 : (1 / (2 * o k)) * (∫ p, ∫ a, J (a, p) ∂μ ∂aC d) = ∫ p, hK p (o k) ∂aC d := by
   rw [← aG]
  rw [← e2]; ring
 have h4 : ∀ k, AEStronglyMeasurable (fun p => hK p (o k)) (aC d) := fun k => by
  have gp : Ms (fun q : (Am d × Am d) × (Fin n → ℝ) => if |∑ i, q.2 i * ao Y q.1.1 i| < o k then
     |∑ i, q.2 i * av Y ae q.1.1 q.1.2 i| * ag (∑ i, q.2 i * ao Y e0 i) else 0) :=
   cZ
    (jp (bl.measurable.comp (cV _ fun i _ => ((bT i).comp cL).mul
      ((bv i).measurable.comp (cq.comp cq))))
     aK)
    ((bl.measurable.comp (cV _ fun i _ => ((bT i).comp cL).mul ((c1 i).measurable.comp cq))).mul
     ((show Ct ag by unfold ag; fun_prop).measurable.comp
      (cV _ fun i _ => ((bT i).comp cL).mul_const _)))
    aK
  exact (gp.stronglyMeasurable.integral_prod_right'.const_mul _).aestronglyMeasurable
 have hf : Tendsto (fun k => ∫ p, hK p (o k) ∂aC d) atTop
   (𝓝 (∫ p, Kinf p ∂aC d)) :=
  iJ (fun _ => (200 : ℝ)) h4 (aY 200)
   (fun k => (gm (by omega)).mono fun p hp => by
    rw [ai]
    exact (kacRice3_limit (bd p.1 hp.1) (c0 p hp).1 (c0 p hp).2 (bd e0 (aS 0))).1 (o k) (b0 k))
   ((gm (by omega)).mono fun p hp => (kacRice3_limit (bd p.1 hp.1) (c0 p hp).1 (c0 p hp).2
     (bd e0 (aS 0))).2.comp f3)
 have hq : Ms Kinf := by
  have h1c : Ct (fun p : Am d × Am d => inner ℝ (ao Y p.1) (ao Y e0)) := (eA Finset.univ fun i _ =>
    ((bv i).comp aB).mul (al (y := ao Y e0 i))).congr
    fun p => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h2c : Ct (fun p : Am d × Am d => inner ℝ (av Y ae p.1 p.2) (ao Y e0)) :=
   (eA Finset.univ fun i _ => (c1 i).mul (al (y := ao Y e0 i))).congr
    fun p => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  exact (show Ct Kinf by dsimp only [Kinf]; fun_prop).measurable
 have hC : ∀ u : Am d, ∃ Q : Am d ≃ₗᵢ[ℝ] Am d, ‖u‖ = 1 → Q (ab 0) = u := fun u => by
  by_cases hu : ‖u‖ = 1
  · obtain ⟨Q, hQ⟩ := cy (aS 0) hu; exact ⟨Q, fun _ => hQ⟩
  · exact ⟨LinearIsometryEquiv.refl ℝ (Am d), fun h => (hu h).elim⟩
 choose Qu mW using hC
 have dt : ∀ u ∈ sD d, Qu u (ab 0) = u := fun u hu => mW u (by simpa [sD, sphere] using hu)
 have he : ∀ p ∈ a3 d, |Kinf p| ≤ 10 := fun p hp => by
  let α := inner ℝ (ao Y p.1) (ao Y e0); let β := inner ℝ (av Y ae p.1 p.2) (ao Y e0)
  have ha : |α| ≤ 1 := by
   simpa [α, bd p.1 hp.1, bd e0 (aS 0)] using cz (ao Y p.1) (ao Y e0)
  have hb : |β| ≤ 1 := by
   simpa [β, (c0 p hp).1, bd e0 (aS 0)] using cz (av Y ae p.1 p.2) (ao Y e0)
  have my : α ^ 2 ≤ 1 := by rw [← aT]; nlinarith [ay α]
  have mq : β ^ 2 ≤ 1 := by rw [← aT]; nlinarith [ay β]
  change |(1 / π) * (3 * α ^ 4 - 6 * α ^ 2 * β ^ 2 - β ^ 4)| ≤ 10; rw [aF, ax (by positivity)]
  have m7 : (1 : ℝ) / π ≤ 1 := jj (by linarith [d4]) pi_pos.le
  have m9 : |3 * α ^ 4 - 6 * α ^ 2 * β ^ 2 - β ^ 4| ≤ 10 := cx.mpr
   ⟨by nlinarith [aj α, aj β, c6 my mq (aj β) ci], by nlinarith [aj α, aj β, c6 my mq (aj β) ci]⟩
  nlinarith [ay (3 * α ^ 4 - 6 * α ^ 2 * β ^ 2 - β ^ 4)]
 let eE : ℝ → ℝ := fun t => 3 * af Y (arccos t) ^ 4 -
   6 * af Y (arccos t) ^ 2 * (deriv (af Y) (arccos t) / ap d ae) ^ 2 -
   (3 * (d : ℝ) / ((d : ℝ) + 2)) * (deriv (af Y) (arccos t) / ap d ae) ^ 4
 have g1 : ∀ u ∈ sD d, |u 0| < 1 → (∫ w in mS (0 : aa d) 1, Kinf (u, Qu u (ac 0 w))
    ∂rH (d - 1)) = (ad (d - 1) / π) * eE (u 0) :=
  fun u hu kv => by
   have mn : ‖u‖ = 1 := by simpa [sD, sphere] using hu
   obtain ⟨mT, m6, m1⟩ := mf u mn kv; let θ := arccos (u 0)
   let eu : aa d := as ((Qu u).symm (ct u)); have hU : ((Qu u).symm (ct u)) 0 = 0 := by
    rw [← bI 0, ← (Qu u).inner_map_map, dt u hu, (Qu u).apply_symm_apply, m6]
   have mw : ‖eu‖ = 1 := by
    have hsq := co (((Qu u).symm (ct u)) 0) eu; rw [b8, (Qu u).symm.norm_map, mT, hU] at hsq
    nlinarith [aH eu]
   have j0 : ∀ w : aa d, inner ℝ (ct u) (Qu u (ac 0 w)) = inner ℝ eu w := fun w => by
     rw [← (Qu u).symm.inner_map_map, (Qu u).symm_apply_apply,
      ← b8 ((Qu u).symm (ct u)), hU, fL]; ring
   let γ : ℝ := deriv (af Y) θ / sqrt (a9 d ae)
   have l8 : ∀ w ∈ mS (0 : aa d) 1, Kinf (u, Qu u (ac 0 w)) = (1 / π) * (3 * af Y θ ^ 4 -
      (6 * af Y θ ^ 2 * γ ^ 2) * inner ℝ eu w ^ 2 -
      γ ^ 4 * inner ℝ eu w ^ 4) := fun w _ => by
    have m0 : inner ℝ u (Qu u (ac 0 w)) = 0 := by
     simpa [dt u hu, bI, ch] using (Qu u).inner_map_map (ab 0) (ac 0 w)
    dsimp only [Kinf]; rw [hj mn (aS 0), eX, m1 _ m0, j0]; dsimp only [γ, θ]; ring
   rw [a0 aq l8]
   exact lX hd hi ih (by
    rw [sq_sqrt mm.le, a9, fP (by omega)]) mw
 have eF : (∫ p, Kinf p ∂aC d) = (ad (d - 1) / (π * ad d)) * covInt := by
  have hN := lP hd
  have l7 : ∀ᵐ u ∂(rH d).restrict (sD d), (∫ w in mS (0 : aa d) 1, Kinf (u, Qu u (ac 0 w))
     ∂rH (d - 1)) = (ad (d - 1) / π) * eE (u 0) :=
   (aE aq).mp ((er.mpr hN).mono fun u kv hu => g1 u hu kv)
  rw [gi (by omega) hq ⟨10, he⟩ Qu dt, cm l7, aG]; have hh : Ct eE := by
   have mj : Ct (af Y) := mb.continuous
   have mh : Ct (deriv (af Y)) := (cc.mp
    (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from mb.of_le le_top)).2.2.continuous
   exact (((al.mul ((mj.comp fy).pow 4)).sub
    ((al.mul ((mj.comp fy).pow 2)).mul (((mh.comp fy).div_const _).pow 2))).sub
    (al.mul (((mh.comp fy).div_const _).pow 4)))
  obtain ⟨Mg, mZ⟩ := isCompact_Icc.exists_bound_of_continuousOn
   (s := Icc (-1 : ℝ) 1) hh.continuousOn
  have hz := ey (m := d) (by omega) (aS (k := d + 1) 0)
   hh.measurable ⟨Mg, fun t ht => by simpa [Real.norm_eq_abs] using mZ t ht⟩
  simp_rw [bI] at hz
  rw [show (∫ u in sD d, eE (u 0) ∂rH d) = ad (d - 1) * covInt from
   hz.trans (a4 (ad (d - 1) * ·) (d9 fun θ h3 => by
    rw [dW pi_pos.le] at h3
    dsimp only [eE]; rw [iE h3.1 h3.2]))]
  field_simp [(aI d).ne', (aI (d - 1)).ne', pi_pos.ne']
 refine hT gs ?_
 simp_rw [hm, g2]; have h := (hf.const_mul (π * ad (d - 1) * sqrt (a9 d ae))).const_mul (ad d)
 rw [eF] at h
 convert h using 2
 field_simp [(aI d).ne', pi_pos.ne']
/-! ### Section 4. Bessel spherical average, uniform Sonin bounds, and Mehler-Heine limit -/
private noncomputable def ah (d : ℕ) (t : ℝ) : ℝ := (ad (d - 2) / ad (d - 1)) *
  ∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * sin φ ^ (d - 2)
private noncomputable def cE (d : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), ah d t ^ 4 * t ^ (d - 1)
private noncomputable def fe (d : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ),
  (3 * ah d t ^ 4 - 6 * ah d t ^ 2 * deriv (ah d) t ^ 2 -
   (3 * (d : ℝ) / ((d : ℝ) + 2)) * deriv (ah d) t ^ 4) * t ^ (d - 1)
private lemma besselAvg_props {d : ℕ} (hd : 3 ≤ d) :
  ah d 0 = 1 ∧
  deriv (ah d) 0 = 0 ∧
  ContDiff ℝ 2 (ah d) ∧
  (∀ t : ℝ, t ≠ 0 → deriv (deriv (ah d)) t + ((d : ℝ) - 1) / t * deriv (ah d) t + ah d t = 0) ∧
  (∀ x : aa d, (∫ w in mS (0 : aa d) 1, cos (inner ℝ x w)
   ∂rH (d - 1)) = ad (d - 1) * ah d ‖x‖) := by
 let κ : ℝ := ad (d - 2) / ad (d - 1)
 have cR : ∀ x : aa d, (∫ w in mS (0 : aa d) 1, cos (inner ℝ x w)
   ∂rH (d - 1)) = ad (d - 1) * ah d ‖x‖ := fun x => by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [bN]
  have h1 : ∀ t : ℝ, (∫ w in mS (0 : aa (m + 1)) 1, cos (t * inner ℝ (ab 0) w) ∂rH m) = ad (m - 1) *
     ∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * sin φ ^ (m - 1) := fun t =>
   ey (by omega) (aS 0) (g := fun s => cos (t * s)) (by fun_prop) ⟨1, fun s _ => cr _⟩
  have bv : ad m * ah (m + 1) ‖x‖ = ad (m - 1) *
    ∫ φ in (0 : ℝ)..Real.pi, cos (‖x‖ * cos φ) * sin φ ^ (m - 1) := by
   unfold ah; simp only [bN]
   rw [show m + 1 - 2 = m - 1 by omega]
   field_simp [(aI m).ne']
  rw [bv]; by_cases c3 : x = 0
  · subst c3; rw [dA, ← h1 0]; simp
  · have c2 : 0 < ‖x‖ := cO.mpr c3
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ c2.ne']
    have e0 : ∀ w : aa (m + 1), inner ℝ x w = ‖x‖ * inner ℝ (‖x‖⁻¹ • x) w := fun w => by
     rw [aN, bk, mul_inv_cancel_left₀ c2.ne']
    simp_rw [e0]
    exact ey (by omega) hu (g := fun s => cos (‖x‖ * s)) (by fun_prop) ⟨1, fun _ _ => cr _⟩
 have fc : ah d 0 = 1 := by
  have h := cR 0; simp only [js, cos_zero, dA, cI, aw, aX, Measure.real] at h
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [bN, c9 (show 1 ≤ m by omega)] at h
  exact jn (aI m).ne' (by linarith)
 have z : volume (Ioc 0 π) < ⊤ := by
  rw [iq]; exact b7
 let g1 : ℝ → ℝ := fun t => -κ * ∫ φ in (0 : ℝ)..Real.pi, sin (t * cos φ) * cos φ * sin φ ^ (d - 2)
 let g2 : ℝ → ℝ := fun t => -κ *
  ∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * cos φ ^ 2 * sin φ ^ (d - 2)
 have dt : ∀ t : ℝ, Hd (ah d) (g1 t) t := fun t => by
  have bt : Hd (fun s : ℝ => ∫ φ in Ioc 0 π, cos (s * cos φ) * sin φ ^ (d - 2))
    (∫ φ in Ioc 0 π, -(sin (t * cos φ)) * cos φ * sin φ ^ (d - 2)) t :=
   (jM (F := fun s φ => cos (s * cos φ) * sin φ ^ (d - 2))
    (F' := fun s φ => -(sin (s * cos φ)) * cos φ * sin φ ^ (d - 2))
    (s := mB t 1) (bound := fun _ => (1 : ℝ)) (fs t one_pos)
    (au fun s => (by fun_prop))
    ((dS (C := (1 : ℝ)) (hs := z.ne)).mono' (by fun_prop)
     ((aE cn).mono fun φ r => by
      have o := ez ⟨r.1.le, r.2⟩; rw [ai, aF, cG, aJ o]
      exact bH (cr _) (bc o _) (c5 o (fb _))))
    (by fun_prop)
    ((aE cn).mono fun φ r s _ => by
     have o := ez ⟨r.1.le, r.2⟩; rw [ai, aF, aF, abs_neg, cG, aJ o]
     exact bH (bH (gE _) (ay _) (cr _)) (bc o _) (c5 o (fb _)))
    (dS (C := (1 : ℝ)) (hs := z.ne))
    ((aE cn).mono fun φ _ s _ => ((de s (h₂ := cos) (dg (s * cos φ))
      ((be s).mul_const (cos φ))).mul_const
      (sin φ ^ (d - 2))).congr_deriv (by ring))).2
  have h' : Hd (ah d) (κ * ∫ φ in (0 : ℝ)..Real.pi,
    -(sin (t * cos φ)) * cos φ * sin φ ^ (d - 2)) t := by
   have hh := bt.const_mul κ
   rwa [show (fun s : ℝ => κ * ∫ φ in Ioc 0 π, cos (s * cos φ) * sin φ ^ (d - 2)) = ah d from
    funext fun s => by simp [ah, κ, intervalIntegral.integral_of_le pi_pos.le],
    ← cU pi_pos.le] at hh
  refine h'.congr_deriv ?_
  dsimp only [g1]
  have : (fun φ : ℝ => -(sin (t * cos φ)) * cos φ * sin φ ^ (d - 2)) =
    fun φ => -(sin (t * cos φ) * cos φ * sin φ ^ (d - 2)) :=
   funext fun _ => by ring
  simp_rw [this, j2]; ring
 have hd2 : ∀ t : ℝ, Hd g1 (g2 t) t := fun t => by
  have bt : Hd (fun s : ℝ => ∫ φ in Ioc 0 π, sin (s * cos φ) * cos φ * sin φ ^ (d - 2))
    (∫ φ in Ioc 0 π, cos (t * cos φ) * cos φ ^ 2 * sin φ ^ (d - 2)) t :=
   (jM (F := fun s φ => sin (s * cos φ) * cos φ * sin φ ^ (d - 2))
    (F' := fun s φ => cos (s * cos φ) * cos φ ^ 2 * sin φ ^ (d - 2))
    (s := mB t 1) (bound := fun _ => (1 : ℝ)) (fs t one_pos)
    (au fun s => (by fun_prop))
    ((dS (C := (1 : ℝ)) (hs := z.ne)).mono' (by fun_prop)
     ((aE cn).mono fun φ r => by
      have o := ez ⟨r.1.le, r.2⟩; rw [ai, aF, aF, cG, aJ o]
      exact bH (bH (gE _) (ay _) (cr _)) (bc o _) (c5 o (fb _))))
    (by fun_prop)
    ((aE cn).mono fun φ r s _ => by
     have o := ez ⟨r.1.le, r.2⟩; rw [ai, aF, aF, cG, cG, aJ o]
     exact bH (bH (cr _) (by positivity) (c5 (ay _) (cr _))) (bc o _) (c5 o (fb _)))
    (dS (C := (1 : ℝ)) (hs := z.ne))
    ((aE cn).mono fun φ _ s _ => (((de s (h₂ := sin) (cg (s * cos φ))
      ((be s).mul_const (cos φ))).mul_const (cos φ)).mul_const
      (sin φ ^ (d - 2))).congr_deriv (by ring))).2
  have hh := bt.const_mul (-κ)
  rwa [show (fun s : ℝ => -κ * ∫ φ in Ioc 0 π, sin (s * cos φ) * cos φ * sin φ ^ (d - 2)) = g1 from
   funext fun s => by simp [g1, intervalIntegral.integral_of_le pi_pos.le],
   ← cU pi_pos.le] at hh
 have d2 : Ct g2 := by
  rw [Ct, fh]; intro fk; dsimp only [g2]; simp_rw [cU pi_pos.le]
  refine ia.mul (continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
   (au fun _ => by fun_prop) (au fun s =>
    (aE cn).mono fun φ r => by
     have o := ez ⟨r.1.le, r.2⟩; rw [ai, aF, aF, cG, cG, aJ o]
     exact bH (bH (cr _) (by positivity) (c5 (ay _) (cr _))) (bc o _) (c5 o (fb _)))
   (dS (C := (1 : ℝ)) (hs := z.ne))
   ((aE cn).mono fun φ _ => by fun_prop))
 have cd : deriv (ah d) = g1 := funext fun t => (dt t).deriv
 have eF : deriv (deriv (ah d)) = g2 := by rw [cd]; exact funext fun t => (hd2 t).deriv
 have eE : ContDiff ℝ 2 (ah d) := cc.mpr ⟨fun t => (dt t).differentiableAt, by simp,
   cd ▸ cc.mpr ⟨fun t => (hd2 t).differentiableAt, by simp,
    (funext fun t => (hd2 t).deriv) ▸ contDiff_zero.mpr d2⟩⟩
 refine ⟨fc, by rw [cd]; simp [g1], eE, fun t ht => ?_, cR⟩
 rw [eF, cd]
 have b0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
  (u := fun φ => sin (t * cos φ))
  (u' := fun φ => cos (t * cos φ) * (-(t * sin φ)))
  (v := fun φ => sin φ ^ (d - 1))
  (v' := fun φ => ((d - 1 : ℕ) : ℝ) * sin φ ^ (d - 2) * cos φ)
  (fun φ _ => (de φ (h₂ := sin) (cg (t * cos φ)) ((dg φ).const_mul t)).congr_deriv (by ring))
  (fun φ _ => by
   have h := (cg φ).pow (d - 1)
   rw [show d - 1 - 1 = d - 2 by omega] at h; exact h)
  ((by fun_prop : Ct _).intervalIntegrable _ _)
  ((by fun_prop : Ct _).intervalIntegrable _ _)
 have hbd : sin (t * cos π) * sin π ^ (d - 1) - sin (t * cos 0) * sin 0 ^ (d - 1) = 0 := by
  simp [zero_pow (show d - 1 ≠ 0 by omega)]
 rw [hbd, gM] at b0; have bd : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
  rw [dK (by omega : 1 ≤ d), fQ]
 have eu : (∫ φ in (0 : ℝ)..Real.pi, sin (t * cos φ) *
   (((d - 1 : ℕ) : ℝ) * sin φ ^ (d - 2) * cos φ)) =
   ((d : ℝ) - 1) * ∫ φ in (0 : ℝ)..Real.pi, sin (t * cos φ) * cos φ * sin φ ^ (d - 2) := by
  rw [← f7, bd]; exact d9 fun φ _ => by ring
 have bv : -(∫ φ in (0 : ℝ)..Real.pi, (cos (t * cos φ) * -(t * sin φ)) * sin φ ^ (d - 1)) =
   t * ((∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * sin φ ^ (d - 2)) - ∫ φ in (0 : ℝ)..Real.pi,
     cos (t * cos φ) * cos φ ^ 2 * sin φ ^ (d - 2)) := by
  rw [← gO ((by fun_prop : Ct _).intervalIntegrable _ _)
    ((by fun_prop : Ct _).intervalIntegrable _ _),
   ← f7, ← j2]
  refine d9 fun φ _ => ?_
  have dl : sin φ * sin φ ^ (d - 1) = sin φ ^ 2 * sin φ ^ (d - 2) := by
   rw [← fZ, ← pow_add, show d - 1 + 1 = 2 + (d - 2) by omega]
  have e1 : sin φ ^ 2 = 1 - cos φ ^ 2 := by
   linear_combination eK φ
  calc -((cos (t * cos φ) * -(t * sin φ)) * sin φ ^ (d - 1))
        = t * cos (t * cos φ) * (sin φ * sin φ ^ (d - 1)) := by ring
   _ = _ := by rw [dl, e1]; ring
 rw [eu, bv] at b0
 have d1 : ah d t = κ * ∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * sin φ ^ (d - 2) := rfl
 rw [d1]; dsimp only [g1, g2]; have c0 : t ≠ 0 := ht
 calc -κ * (∫ φ in (0 : ℝ)..Real.pi,
       cos (t * cos φ) * cos φ ^ 2 * sin φ ^ (d - 2)) +
       ((d : ℝ) - 1) / t * (-κ * ∫ φ in (0 : ℝ)..Real.pi,
        sin (t * cos φ) * cos φ * sin φ ^ (d - 2)) +
       κ * ∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * sin φ ^ (d - 2)
       = (κ / t) * (t * (∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * sin φ ^ (d - 2)) -
         t * (∫ φ in (0 : ℝ)..Real.pi, cos (t * cos φ) * cos φ ^ 2 * sin φ ^ (d - 2)) -
         ((d : ℝ) - 1) * ∫ φ in (0 : ℝ)..Real.pi, sin (t * cos φ) * cos φ * sin φ ^ (d - 2)) := by
        field_simp [c0]; ring
  _ = 0 := by linear_combination -(κ / t) * b0
private lemma besselAvg_decay {d : ℕ} (hd : 3 ≤ d) :
  (∀ t : ℝ, 0 ≤ t → ah d t ^ 2 + deriv (ah d) t ^ 2 ≤ 1) ∧
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
   |ah d t| ≤ C * (1 + t) ^ (-(((d : ℝ) - 1) / 2)) ∧
   |deriv (ah d) t| ≤ C * (1 + t) ^ (-(((d : ℝ) - 1) / 2)) := by
 obtain ⟨gp, fc, cd, d2, _⟩ := besselAvg_props hd; let g := ah d
 have e1 : ∀ t, Hd g (deriv g t) t := fun t => (cd.differentiable (by norm_num) t).hasDerivAt
 have eu : ∀ t, Hd (deriv g) (deriv (deriv g) t) t := fun t =>
  ((cc.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from cd)).2.2.differentiable a1 t).hasDerivAt
 have ae : (0 : ℝ) < d := by positivity
 have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
 have bt : ∀ t : ℝ, 0 ≤ t → g t ^ 2 + deriv g t ^ 2 ≤ 1 := fun t ht => by
  let E : ℝ → ℝ := fun s => g s ^ 2 + deriv g s ^ 2
  have fn : ∀ s : ℝ, 0 < s → Hd E (-2 * (((d : ℝ) - 1) / s) * deriv g s ^ 2) s := fun s hs => by
    refine (((e1 s).pow 2).add ((eu s).pow 2)).congr_deriv ?_
    have ho := d2 s hs.ne'; dsimp only [g] at ho ⊢; linear_combination 2 * deriv (ah d) s * ho
  have bv : AntitoneOn E (Ici 0) := gS (convex_Ici 0)
   (by dsimp only [E, g]
       have := (cc.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from cd)).2.2.continuous
       have := cd.continuous; fun_prop)
   (fun s hs => (fn s (by simpa using hs)).differentiableAt.differentiableWithinAt)
   (fun s hs => by
    have cR : 0 < s := by simpa using hs
    rw [(fn s cR).deriv]
    exact f8
     (f8 (by norm_num) (bC (by linarith) cR.le))
     (aj _))
  simpa [E, g, gp, fc] using bv (@le_rfl ℝ _ _) ht ht
 let m : ℝ := ((d : ℝ) - 1) / 2; have hm1 : 1 ≤ m := by dsimp only [m]; linarith
 let q : ℝ → ℝ := fun t => m * (m - 1) / t ^ 2
 have bd : ∀ t : ℝ, (d : ℝ) ≤ t → 0 ≤ q t ∧ q t ≤ 1 / 4 := fun t ht =>
  ⟨bC (aW (by linarith) (by linarith)) (aj t), (en (sq_pos_of_pos (bj ae ht))).mpr
    (by dsimp only [m]; nlinarith [mul_self_le_mul_self ae.le ht])⟩
 let v : ℝ → ℝ := fun t => t ^ m * g t
 let w : ℝ → ℝ := fun t => t ^ m * deriv g t + m * t ^ (m - 1) * g t
 let L : ℝ → ℝ := fun t => v t ^ 2 + w t ^ 2 / (1 - q t)
 have eF : ∀ t : ℝ, (d : ℝ) ≤ t →
   Hd L ((-2 * m * (m - 1) / t ^ 3) * w t ^ 2 / (1 - q t) ^ 2) t := fun t ht => by
  have r : 0 < t := bj ae ht; have cs : 0 < 1 - q t := by linarith [(bd t ht).2]
  have g0 : Hd v (w t) t := (((be t).rpow_const (inl r.ne')).mul (e1 t)).congr_deriv (by
    dsimp only [w, id]; ring)
  have g2 : Hd w (-(1 - q t) * v t) t := by
   have h1 := ((be t).rpow_const (p := m) (inl r.ne')).mul (eu t)
   have h2 := (((be t).rpow_const (p := m - 1) (inl r.ne')).const_mul m).mul (e1 t)
   refine (h1.add h2).congr_deriv ?_
   have ho := d2 t r.ne'; dsimp only [g] at ho ⊢; have fk : t ^ (m - 1) = t ^ m / t := e6 r.ne' m
   have fp : t ^ (m - 1 - 1) = t ^ m / t ^ 2 := by
    rw [e6 r.ne', fk, div_div, sq]
   dsimp only [id]; rw [fk, fp]; dsimp only [q, v, m] at *
   have c3 : deriv (deriv (ah d)) t = -(((d : ℝ) - 1) / t * deriv (ah d) t + ah d t) := by linarith
   rw [c3]; field_simp [r.ne']; ring
  have f4 : Hd (fun s => 1 - q s) (2 * m * (m - 1) / t ^ 3) t := by
   have h := ((jo t (m * (m - 1))).div ((be t).pow 2) (pow_ne_zero 2 r.ne')).const_sub 1
   exact h.congr_deriv (by dsimp only [id, Pi.pow_apply]; field_simp [r.ne']; ring)
  refine (((g0.pow 2).add ((g2.pow 2).div f4 cs.ne'))).congr_deriv ?_
  dsimp only [Pi.pow_apply]; field_simp [cs.ne']; ring
 have c0 : ∀ t : ℝ, (d : ℝ) ≤ t → L t ≤ L d := fun t ht => by
  have bv : AntitoneOn L (Ici (d : ℝ)) := gS (convex_Ici _)
   (fun s (hs : (d : ℝ) ≤ s) => (eF s hs).continuousAt.continuousWithinAt)
   (fun s hs => (eF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
   (fun s hs => by
    have cR : (d : ℝ) ≤ s := interior_subset hs; have hsp : 0 < s := bj ae cR; rw [(eF s cR).deriv]
    exact jY
     (f8 (jY (by nlinarith) (by positivity)) (aj _))
     (aj _))
  exact bv (@le_rfl ℝ _ _) ht ht
 have b0 : 0 ≤ L d := iH (aj _) (bC (aj _) (by linarith [(bd d le_rfl).2]))
 let o : ℝ := sqrt (L d) + 1; let C : ℝ := max ((1 + (d : ℝ)) ^ m) (2 * o * (2 : ℝ) ^ m)
 have gn : 1 ≤ C := (Real.one_le_rpow (by linarith) (by linarith)).trans (bB _ _)
 refine ⟨bt, C, gn, fun t ht => ?_⟩
 by_cases gs : t < d
 · have h1 : 1 ≤ C * (1 + t) ^ (-m) := by
    rw [dY (by linarith), ← ek, one_le_div (dE (by linarith) m)]
    exact (eI (by linarith) (by linarith) (by linarith)).trans (bB _ _)
   have he := bt t ht
   exact ⟨(show |g t| ≤ 1 by
    have : |g t| ^ 2 ≤ 1 := by rw [aT]; nlinarith [aj (deriv g t)]
    nlinarith [ay (g t)]).trans h1, (show |deriv g t| ≤ 1 by
      have : |deriv g t| ^ 2 ≤ 1 := by rw [aT]; nlinarith [aj (g t)]
      nlinarith [ay (deriv g t)]).trans h1⟩
 · have d1 : (d : ℝ) ≤ t := d7.mp gs; have r : 0 < t := bj ae d1; have hLt := c0 t d1
   have cs : 0 < 1 - q t ∧ 1 - q t ≤ 1 := ⟨by linarith [(bd t d1).2], by linarith [(bd t d1).1]⟩
   have c1 : |v t| ≤ o := by
    have : |v t| ^ 2 ≤ o ^ 2 := by
     rw [aT]; have h2 : w t ^ 2 / (1 - q t) ≥ 0 := bC (aj _) cs.1.le
     dsimp only [o]; nlinarith [sq_sqrt b0, fX (L d)]
    nlinarith [ay (v t), show 0 < o by dsimp only [o]; positivity]
   have g1 : |w t| ≤ o := by
    have : |w t| ^ 2 ≤ o ^ 2 := by
     rw [aT]; have h2 : w t ^ 2 ≤ w t ^ 2 / (1 - q t) := le_div_self (aj _) cs.1 cs.2
     dsimp only [o]; nlinarith [sq_sqrt b0, fX (L d), aj (v t)]
    nlinarith [ay (w t), show 0 < o by dsimp only [o]; positivity]
   have z : 0 < t ^ m := dE r m; have e0 : t ^ (-m) ≤ (2 : ℝ) ^ m * (1 + t) ^ (-m) := by
    rw [dY r.le, dY (by linarith), inv_eq_one_div, ← ek, jv z (dE (by linarith) m), b4,
     ← Real.mul_rpow cb.le r.le]
    exact eI (by linarith) (by linarith) (by linarith)
   have eE : |g t| ≤ o * t ^ (-m) := by
    rw [dY r.le, ← ek, jI z, aO, ← ax z, ← aF]; exact c1
   have dt : |deriv g t| ≤ 2 * o * t ^ (-m) := by
    rw [dY r.le, ← ek, jI z, aO, ← ax z, ← aF]
    have dl : t ^ m * deriv g t = w t - (m / t) * v t := by
     dsimp only [w, v]; rw [e6 r.ne']; ring
    have f3 : m / t ≤ 1 := (iD r).mpr (by dsimp only [m]; linarith)
    rw [dl]; refine (abs_sub _ _).trans ?_
    rw [aF, ax (cj (by linarith) r)]; nlinarith [ay (v t), c6 f3 c1 (ay _) ci]
   have e2 : 0 < o := by dsimp only [o]; positivity
   have c2 : 2 * o * t ^ (-m) ≤ C * (1 + t) ^ (-m) := (bP e0 (by positivity)).trans (by
     rw [← aR]
     exact dD (bK _ _) (dc (by linarith) _))
   exact ⟨(eE.trans (dD (by linarith) (dc r.le _))).trans c2, dt.trans c2⟩
private lemma lY : π ^ 2 ≤ 12 := by
 have h1 : ∀ y ≥ (0 : ℝ), 1 - y ^ 2 / 2 ≤ cos y := fun y hy => by
  have r : MonotoneOn (fun z => cos z - (1 - z ^ 2 / 2)) (Ici 0) := gT (convex_Ici 0) (by fun_prop)
    (fun z _ => (by fun_prop : DifferentiableAt ℝ _ z).differentiableWithinAt) fun z hz => by
     have o : 0 < z := by simpa [interior_Ici] using hz
     have hd : Hd (fun w => cos w - (1 - w ^ 2 / 2)) (z - sin z) z :=
      ((dg z).sub ((((be z).pow 2).div_const 2).const_sub
       1)).congr_deriv (by
        change -sin z - -(↑2 * z ^ 1 * 1 / 2) = z - sin z; ring)
     rw [hd.deriv]; linarith [sin_le o.le]
  have h := r (@le_rfl ℝ _ _) hy hy; simp at h; linarith
 have h2 : ∀ y ≥ (0 : ℝ), y - y ^ 3 / 6 ≤ sin y := fun y hy => by
  have r : MonotoneOn (fun z => sin z - (z - z ^ 3 / 6)) (Ici 0) := gT (convex_Ici 0) (by fun_prop)
    (fun z _ => (by fun_prop : DifferentiableAt ℝ _ z).differentiableWithinAt) fun z hz => by
     have o : 0 < z := by simpa [interior_Ici] using hz
     have hd : Hd (fun w => sin w - (w - w ^ 3 / 6))
       (cos z - (1 - z ^ 2 / 2)) z :=
      ((cg z).sub ((be z).sub (((be z).pow
       3).div_const 6))).congr_deriv (by
        change cos z - (1 - ↑3 * z ^ 2 * 1 / 6) = cos z - (1 - z ^ 2 / 2); ring)
     rw [hd.deriv]; linarith [h1 z o.le]
  have h := r (@le_rfl ℝ _ _) hy hy; simp at h; linarith
 have r : MonotoneOn (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - cos z) (Ici 0) :=
  gT (convex_Ici 0) (by fun_prop)
   (fun z _ => (by fun_prop : DifferentiableAt ℝ _ z).differentiableWithinAt) fun z hz => by
    have o : 0 < z := by simpa [interior_Ici] using hz
    have hd : Hd (fun w => 1 - w ^ 2 / 2 + w ^ 4 / 24 - cos w)
      (sin z - (z - z ^ 3 / 6)) z :=
     ((((((be z).pow 2).div_const 2).const_sub 1).add (((be z).pow
      4).div_const 24)).sub (dg z)).congr_deriv (by
       change -(↑2 * z ^ 1 * 1 / 2) + ↑4 * z ^ 3 * 1 / 24 - -sin z = sin z - (z - z ^ 3 / 6); ring)
    rw [hd.deriv]; linarith [h2 z o.le]
 have hx : π / 3 ∈ Ici (0 : ℝ) := (cj pi_pos (by norm_num)).le; have h3 := r (@le_rfl ℝ _ _) hx hx
 simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, cv, di,
  cos_zero, sub_self, cos_pi_div_three] at h3
 have hu : π ^ 2 ≤ 16 := by nlinarith [pi_le_four, pi_pos]
 nlinarith [aj (16 - π ^ 2)]
private lemma lQ {d r n : ℕ} (hd : 3 ≤ d) (bt : 1 ≤ r) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB r Y) {θ : ℝ} (ae : θ ∈ Icc 0 (π / 2)) :
  af Y θ ^ 2 + (deriv (af Y) θ / ap d r) ^ 2 ≤ 1 := by
 have : NeZero d := ⟨by omega⟩; have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
 obtain ⟨_, _, _, _, w, h0, _, cd, _, _⟩ := dJ (by omega) hn hY; let s := ap d r
 have hsp : 0 < s := el (by omega) bt
 have c0 : s ^ 2 = (r : ℝ) * ((r : ℝ) + (d : ℝ) - 1) := fP (by omega)
 have c2 : ContDiff ℝ ((1 : ℕ∞) + 1) (af Y) := w.of_le le_top
 have bv : ContDiff ℝ 1 (deriv (af Y)) := (cc.mp c2).2.2
 have cs : ∀ φ, Hd (af Y) (deriv (af Y) φ) φ := fun φ =>
  ((w.of_le le_top : ContDiff ℝ 1 _).differentiable a1 φ).hasDerivAt
 have hd2 : ∀ φ, Hd (deriv (af Y)) (deriv (deriv (af Y)) φ) φ := fun φ =>
  (bv.differentiable a1 φ).hasDerivAt
 let E : ℝ → ℝ := fun φ => af Y φ ^ 2 + (deriv (af Y) φ / s) ^ 2
 have bd : ∀ φ ∈ Ioo 0 (π / 2), Hd E
   (-2 * ((d : ℝ) - 1) * (cos φ / sin φ) * (deriv (af Y) φ / s) ^ 2) φ := fun φ o => by
  refine (((cs φ).pow 2).add (((hd2 φ).div_const s).pow 2)).congr_deriv ?_
  have ho := angCorr_ode (by omega) hn hY ⟨o.1, by linarith [o.2, pi_pos]⟩
  rw [← c0] at ho
  have c1 : deriv (deriv (af Y)) φ = -(((d : ℝ) - 1) * (cos φ / sin φ) * deriv (af Y) φ +
    s ^ 2 * af Y φ) := by linarith
  have b0 := (ce ⟨o.1, by linarith [o.2, pi_pos]⟩).ne'
  change (2 : ℕ) * af Y φ ^ (2 - 1) * deriv (af Y) φ +
   (2 : ℕ) * (deriv (af Y) φ / s) ^ (2 - 1) * (deriv (deriv (af Y)) φ / s) = _
  push_cast; rw [pow_one, pow_one, c1]; field_simp [hsp.ne', b0]; ring
 have c3 : cN E (Icc 0 (π / 2)) :=
  ((w.continuous.pow 2).add ((bv.continuous.div_const s).pow 2)).continuousOn
 have z : AntitoneOn E (Icc 0 (π / 2)) := gS (convex_Icc _ _) c3
   (fun φ o => by
    rw [interior_Icc] at o; exact (bd φ o).differentiableAt.differentiableWithinAt)
   (fun φ o => by
    rw [interior_Icc] at o; rw [(bd φ o).deriv]
    exact f8
     (f8 (by linarith)
      (bC (i4 ⟨by linarith [o.1, pi_pos], o.2.le⟩) (ce ⟨o.1, by linarith [o.2, pi_pos]⟩).le))
     (aj _))
 simpa [E, h0, cd] using z ⟨le_rfl, (cQ pi_pos).le⟩ ae ae.1
private lemma l1 {d : ℕ} (hd : 3 ≤ d) {s t b0 bt wv : ℝ}
  (hsp : 0 < s) (dl : (d : ℝ) ≤ t) (w : 0 < sin (t / s))
  (cs : 2 / π * (t / s) ≤ sin (t / s))
  (d1 : wv = (((d : ℝ) - 1) / 2) * sin (t / s) ^ (((d : ℝ) - 1) / 2 - 1) *
   cos (t / s) * b0 + sin (t / s) ^ (((d : ℝ) - 1) / 2) * bt)
  (d2 : |sin (t / s) ^ (((d : ℝ) - 1) / 2) * b0| ≤ 5 * ((d : ℝ) / s) ^ (((d : ℝ) - 1) / 2))
  (eF : |wv / s| ≤ 8 * ((d : ℝ) / s) ^ (((d : ℝ) - 1) / 2)) :
  let m : ℝ := ((d : ℝ) - 1) / 2; let C : ℝ := 32 * (2 * π * (d : ℝ)) ^ m
  |b0| ≤ C * (1 + t) ^ (-m) ∧ |bt / s| ≤ C * (1 + t) ^ (-m) := by
 intro m C; have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
 have z : (0 : ℝ) < d := by linarith
 have cR : 0 < t := bj z dl; have e2 : 1 ≤ m := by dsimp only [m]; linarith
 let θ : ℝ := t / s; let r : ℝ := (d : ℝ) / s; have bd : 0 < r := cj z hsp
 have c2 : r ^ m / sin θ ^ m ≤ (π * (d : ℝ) / 2) ^ m * t ^ (-m) := by
  rw [← jA bd.le w.le, dY cR.le, ← ek, ← jA (by positivity) cR.le]
  refine eI (by positivity) ((jv w cR).mpr ?_) (by linarith)
  have eE : 2 * t ≤ π * (s * sin θ) := by
   have h1 := bP cs (aW pi_pos.le hsp.le); have hl : π * s * (2 / π * θ) = 2 * t := by
    dsimp only [θ]
    rw [show π * s * (2 / π * (t / s)) = (π * (2 / π)) * (s * (t / s)) by ring,
     ir 2 pi_pos.ne', ir t hsp.ne']
   linarith
  have eu : (d : ℝ) * (2 * t) ≤ (d : ℝ) * (π * (s * sin θ)) := bP eE z.le
  rw [show r * t = (d : ℝ) * (2 * t) / (2 * s) by dsimp only [r]; ring,
   show π * (d : ℝ) / 2 * sin θ = (d : ℝ) * (π * (s * sin θ)) / (2 * s) by field_simp [hsp.ne']]
  exact gU eu (by positivity)
 have fc : (π * (d : ℝ) / 2) ^ m * t ^ (-m) ≤ (2 * π * (d : ℝ)) ^ m * (1 + t) ^ (-m) := by
  rw [dY cR.le, dY (by linarith), ← ek, ← ek,
   ← jA (by positivity) cR.le, ← jA (by positivity) (by linarith)]
  refine eI (by positivity) ((jv cR (by linarith)).mpr ?_) (by linarith)
  nlinarith [bE pi_pos z, bP dl (bE pi_pos z).le]
 have o : 0 < sin θ ^ m := dE w m; have cd : |b0| ≤ 5 * (r ^ m / sin θ ^ m) := by
  rw [mul_div_assoc', jI o, aO, ← ax o, ← aF]; exact d2
 have dt : m / (s * sin θ) ≤ 2 := by
  rw [en (bE hsp w)]
  have hst : 2 / π * (d : ℝ) ≤ s * sin θ := (bP dl (by positivity)).trans
    ((show 2 / π * t = s * (2 / π * θ) by
      dsimp only [θ]; rw [gG, ir t hsp.ne']).trans_le
     (bP cs hsp.le))
  have fk : (d : ℝ) ≤ 2 * (2 / π * (d : ℝ)) := by
   rw [show 2 * (2 / π * (d : ℝ)) = 4 / π * (d : ℝ) by ring]
   simpa using dD ((one_le_div pi_pos).mpr pi_le_four) z.le
  have hmd : m ≤ (d : ℝ) := by dsimp only [m]; linarith
  linarith
 have e1 : 0 < m := bj zero_lt_one e2; have bv : 0 < m / (s * sin θ) := cj e1 (bE hsp w)
 have hR : 0 ≤ r ^ m / sin θ ^ m := bC (dc bd.le m) o.le
 have c0 : |bt / s| ≤ 32 * (r ^ m / sin θ ^ m) := by
  have c1 : bt / s = (wv / s) / sin θ ^ m - (m / (s * sin θ)) * cos θ * b0 := by
   rw [d1]; change _ = ((m * sin θ ^ (m - 1) * cos θ * b0 + sin θ ^ m * bt) / s) / sin θ ^ m - _
   rw [e6 w.ne']; dsimp only [θ] at w o ⊢; field_simp [hsp.ne', w.ne', o.ne']; ring
  rw [c1]; refine (abs_sub _ _).trans ?_
  rw [abs_div, ax o, aF, aF, ax bv]; have h1 : |wv / s| / sin θ ^ m ≤ 8 * (r ^ m / sin θ ^ m) := by
   rw [mul_div_assoc']; exact gU eF o.le
  have h2 : m / (s * sin θ) * |cos θ| ≤ 2 := (ee bv.le (cr _)).trans dt
  have h3 : m / (s * sin θ) * |cos θ| * |b0| ≤ 10 * (r ^ m / sin θ ^ m) :=
   (c6 h2 cd (ay _) ep).trans_eq (by ring)
  exact (fd h1 h3).trans (by linarith)
 have c3 : r ^ m / sin θ ^ m ≤ (2 * π * (d : ℝ)) ^ m * (1 + t) ^ (-m) := c2.trans fc
 have e0 : 32 * (r ^ m / sin θ ^ m) ≤ C * (1 + t) ^ (-m) :=
  (bP c3 (by norm_num)).trans_eq (by dsimp only [C]; ring)
 exact ⟨(cd.trans (by linarith)).trans e0, c0.trans e0⟩
private lemma kl {d : ℕ} (hd : 3 ≤ d) :
  (∀ {bt n : ℕ}, 1 ≤ bt → 0 < n → ∀ {Y : Fin n → Poly d}, hB bt Y → ∀ θ ∈ Icc 0 (π / 2),
    af Y θ ^ 2 + (deriv (af Y) θ / ap d bt) ^ 2 ≤ 1) ∧
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {bt n : ℕ}, 1 ≤ bt → 4 * (d : ℝ) ≤ ap d bt → 0 < n →
   ∀ {Y : Fin n → Poly d}, hB bt Y → ∀ t ∈ Icc (0 : ℝ) (π / 2 * ap d bt),
     |af Y (t / ap d bt)| ≤ C * (1 + t) ^ (-(((d : ℝ) - 1) / 2)) ∧
     |deriv (af Y) (t / ap d bt) / ap d bt| ≤ C * (1 + t) ^ (-(((d : ℝ) - 1) / 2)) := by
 have : NeZero d := ⟨by omega⟩; have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
 have c2 : (0 : ℝ) < d := by positivity
 have cR : ∀ {bt n : ℕ}, 1 ≤ bt → 0 < n → ∀ {Y : Fin n → Poly d}, hB bt Y → ∀ θ ∈ Icc 0 (π / 2),
   af Y θ ^ 2 + (deriv (af Y) θ / ap d bt) ^ 2 ≤ 1 :=
  fun {_ _} d2 hn {_} hY _ e0 => lQ hd d2 hn hY e0
 have dt : ∀ θ ∈ Icc 0 (π / 2), 2 / π * θ ≤ sin θ := fun θ e0 => mul_le_sin e0.1 e0.2
 let m : ℝ := ((d : ℝ) - 1) / 2; have hm1 : 1 ≤ m := by dsimp only [m]; linarith
 let C : ℝ := 32 * (2 * π * (d : ℝ)) ^ m; have hE : 1 ≤ C := by
  have h1 : (1 : ℝ) ≤ (2 * π * (d : ℝ)) ^ m := Real.one_le_rpow (by nlinarith [d4]) (by linarith)
  dsimp only [C]; linarith
 refine ⟨cR, C, hE, fun {bt n} d2 hr hn {Y} hY t ht => ?_⟩
 obtain ⟨_, _, _, _, ha, _, _, _, _, _⟩ := dJ (by omega) hn hY; let s := ap d bt
 have hsp : 0 < s := el (by omega) d2
 have hU : s ^ 2 = (bt : ℝ) * ((bt : ℝ) + (d : ℝ) - 1) := fP (by omega)
 have ae : t / s ∈ Icc 0 (π / 2) := ⟨bC ht.1 hsp.le, (en hsp).mpr ht.2⟩; by_cases hw : t < d
 · have he := cR d2 hn hY (t / s) ae
   have h1 : 1 ≤ C * (1 + t) ^ (-m) := by
    have ht0 : 0 ≤ t := ht.1; rw [dY (by linarith), ← ek, one_le_div (dE (by linarith) m)]
    have gs : 1 + t ≤ 2 * π * (d : ℝ) := by nlinarith [d4]
    have hrp : 0 < (2 * π * (d : ℝ)) ^ m := dE (by positivity) m
    exact (eI (by linarith) gs (by linarith)).trans (by dsimp only [C]; linarith)
   exact ⟨(show |af Y (t / s)| ≤ 1 by
     have : |af Y (t / s)| ^ 2 ≤ 1 := by
      rw [aT]; nlinarith [aj (deriv (af Y) (t / s) / s)]
     nlinarith [ay (af Y (t / s))]).trans h1,
    (show |deriv (af Y) (t / s) / s| ≤ 1 by
     have : |deriv (af Y) (t / s) / s| ^ 2 ≤ 1 := by
      rw [aT]; nlinarith [aj (af Y (t / s))]
     nlinarith [ay (deriv (af Y) (t / s) / s)]).trans h1⟩
 · have g2 : (d : ℝ) ≤ t := d7.mp hw; have htp : 0 < t := bj c2 g2; let o : ℝ := (d : ℝ) / s
   let θ : ℝ := t / s; have r : 0 < o := cj c2 hsp; have z : o ≤ θ := gU g2 hsp.le; let ρ := af Y
   have hh : ∀ φ, Hd ρ (deriv ρ φ) φ := fun φ => (ha.differentiable (by simp) φ).hasDerivAt
   have hd2 : ∀ φ, Hd (deriv ρ) (deriv (deriv ρ) φ) φ := fun φ => ((cc.mp
     (ha.of_le (show ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2.differentiable
     a1 φ).hasDerivAt
   let P : ℝ → ℝ := fun φ => 1 + (m - m * (m - 1) * (cos φ / sin φ) ^ 2) / s ^ 2
   have c1 : ∀ φ ∈ Icc o (π / 2), 1 / 4 ≤ P φ ∧ P φ ≤ 2 := fun φ cd => by
    have fk : 0 < φ := bj r cd.1; have f3 : 0 < sin φ := ce ⟨fk, by linarith [cd.2, pi_pos]⟩
    have eu : 2 * (d : ℝ) / (π * s) ≤ sin φ := (show 2 * (d : ℝ) / (π * s) = 2 / π * o by
      dsimp only [o]; ring).symm ▸
      (bP cd.1 (by positivity)).trans (dt φ ⟨fk.le, cd.2⟩)
    have eE : (cos φ / sin φ) ^ 2 / s ^ 2 ≤ π ^ 2 / (4 * (d : ℝ) ^ 2) := by
     rw [div_pow, div_div, ← bq, jv (dj (bE f3 hsp) 2) (by positivity)]
     have hc2 : cos φ ^ 2 ≤ 1 := by
      nlinarith [eK φ, aj (sin φ)]
     have hz : 2 * (d : ℝ) ≤ π * (sin φ * s) := by
      have := (en (bE pi_pos hsp)).mp eu; linarith
     have h3 : 4 * (d : ℝ) ^ 2 ≤ π ^ 2 * (sin φ * s) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hz; linarith
     nlinarith [aj (sin φ * s)]
    have hA : m * (m - 1) * ((cos φ / sin φ) ^ 2 / s ^ 2) ≤ 3 / 4 := by
     have hx : m * (m - 1) ≤ (d : ℝ) ^ 2 / 4 := by dsimp only [m]; nlinarith
     calc m * (m - 1) * ((cos φ / sin φ) ^ 2 / s ^ 2)
           ≤ ((d : ℝ) ^ 2 / 4) * (π ^ 2 / (4 * (d : ℝ) ^ 2)) :=
            c6 hx eE (by positivity) (by positivity)
      _ = π ^ 2 / 16 := by field_simp [c2.ne']; ring
      _ ≤ 3 / 4 := by linarith [lY]
    have hms : m / s ^ 2 ≤ 1 := (iD (by positivity)).mpr
     (by dsimp only [m]; nlinarith [show (4 * (d : ℝ)) ^ 2 ≤ s ^ 2 from cf (by positivity) hr 2])
    refine ⟨?_, ?_⟩
    · have : P φ = 1 + m / s ^ 2 - m * (m - 1) * ((cos φ / sin φ) ^ 2 / s ^ 2) := by
       dsimp only [P]; ring
      linarith [show 0 ≤ m / s ^ 2 by positivity]
    · have : P φ ≤ 1 + m / s ^ 2 := by
       dsimp only [P]; have : 0 ≤ m * (m - 1) * (cos φ / sin φ) ^ 2 / s ^ 2 :=
        bC (aW (by nlinarith) (aj _)) (aj _)
       linarith [sub_div m (m * (m - 1) * (cos φ / sin φ) ^ 2) (s ^ 2)]
      linarith
   let u : ℝ → ℝ := fun φ => sin φ ^ m * ρ φ
   let w : ℝ → ℝ := fun φ => sin φ ^ m * deriv ρ φ + m * sin φ ^ (m - 1) * cos φ * ρ φ
   let L : ℝ → ℝ := fun φ => u φ ^ 2 + (w φ / s) ^ 2 / P φ
   have f4 : ∀ φ ∈ Icc o (π / 2), Hd L
     (-(2 * m * (m - 1) * cos φ / (s ^ 2 * sin φ ^ 3)) *
      (w φ / s) ^ 2 / P φ ^ 2) φ := fun φ cd => by
    have bd : 0 < sin φ := ce ⟨bj r cd.1, by linarith [cd.2, pi_pos]⟩
    have fc : 0 < P φ := by linarith [(c1 φ cd).1]
    have hP : Hd u (w φ) φ := (((cg φ).rpow_const (inl bd.ne')).mul (hh φ)).congr_deriv
      (by dsimp only [w]; ring)
    have hR : Hd w (-(s ^ 2 * P φ) * u φ) φ := by
     have h1 := ((cg φ).rpow_const (p := m) (inl bd.ne')).mul (hd2 φ)
     have h2 := ((((cg φ).rpow_const (p := m - 1) (inl bd.ne')).const_mul m).mul (dg φ)).mul (hh φ)
     refine (h1.add h2).congr_deriv ?_
     have ho := angCorr_ode (by omega) hn hY
      ⟨bj r cd.1, by linarith [cd.2, pi_pos]⟩
     rw [← hU] at ho
     have hQ : deriv (deriv ρ) φ =
       -(((d : ℝ) - 1) * (cos φ / sin φ) * deriv ρ φ + s ^ 2 * ρ φ) := by
      dsimp only [ρ]; linarith
     have fn : sin φ ^ (m - 1) = sin φ ^ m / sin φ := e6 bd.ne' m
     have hl : sin φ ^ (m - 1 - 1) = sin φ ^ m / sin φ ^ 2 := by
      rw [e6 bd.ne', fn, div_div, sq]
     dsimp only [Pi.mul_apply]; rw [hQ, fn, hl]; dsimp only [P, u]
     have hm : (d : ℝ) - 1 = 2 * m := by dsimp only [m]; ring
     rw [hm]; field_simp [bd.ne', hsp.ne']
     rw [show cos φ ^ 2 = 1 - sin φ ^ 2 by
      linarith [eK φ]]; ring
    have hS : Hd P (2 * m * (m - 1) * cos φ / (s ^ 2 * sin φ ^ 3)) φ := by
     have hb : Hd (fun ψ => cos ψ / sin ψ) (-(1 / sin φ ^ 2)) φ :=
      ((dg φ).div (cg φ) bd.ne').congr_deriv (by
       field_simp [bd.ne']; linear_combination -(eK φ))
     refine (((((hb.pow 2).const_mul (m * (m - 1))).const_sub m).div_const
      (s ^ 2)).const_add 1).congr_deriv (by
       change -(m * (m - 1) * ((2 : ℕ) * (cos φ / sin φ) ^ (2 - 1) * -(1 / sin φ ^ 2))) / s ^ 2 =
        2 * m * (m - 1) * cos φ / (s ^ 2 * sin φ ^ 3)
       push_cast; rw [pow_one]; field_simp [bd.ne', hsp.ne'])
    refine (((hP.pow 2).add (((hR.div_const s).pow 2).div hS fc.ne'))).congr_deriv ?_
    change 2 * u φ ^ 1 * w φ + (2 * (w φ / s) ^ 1 * (-(s ^ 2 * P φ) * u φ / s) * P φ -
     (w φ / s) ^ 2 * (2 * m * (m - 1) * cos φ / (s ^ 2 * sin φ ^ 3))) /
     P φ ^ 2 = _
    field_simp [fc.ne', hsp.ne']; ring
   have gn : L θ ≤ L o := by
    have gp : AntitoneOn L (Icc o (π / 2)) := gS (convex_Icc _ _)
      (fun φ cd => (f4 φ cd).continuousAt.continuousWithinAt)
      (fun φ cd => (f4 φ (interior_subset cd)).differentiableAt.differentiableWithinAt)
      (fun φ cd => by
       have d1 := interior_subset cd
       have bd : 0 < sin φ := ce
         ⟨bj r d1.1, by linarith [d1.2, pi_pos]⟩
       have hi : 0 ≤ cos φ := i4 ⟨by linarith [r, d1.1, pi_pos], d1.2⟩
       have hj : 0 ≤ 2 * m * (m - 1) * cos φ := aW (aW (by linarith) (by linarith)) hi
       rw [(f4 φ d1).deriv]
       exact jY
        (f8 (neg_nonpos.mpr (bC hj (by positivity))) (aj _))
        (aj _))
    exact gp ⟨le_rfl, z.trans ae.2⟩ ⟨z, ae.2⟩ z
   have bv : o ∈ Icc 0 (π / 2) := ⟨r.le, z.trans ae.2⟩; have he0 := cR d2 hn hY o bv
   have fp : |ρ o| ≤ 1 := cx.mpr
    (abs_le_of_sq_le_sq' (by dsimp only [ρ]; linarith [aj (deriv ρ o / s)]) ci)
   have g1 : |deriv ρ o / s| ≤ 1 := cx.mpr
    (abs_le_of_sq_le_sq' (by dsimp only [ρ]; linarith [aj (ρ o)]) ci)
   have cs : 0 < sin o := ce ⟨r, b2 bv.2 (fS pi_pos)⟩; have c3 : sin o ≤ o := sin_le r.le
   have hC : |u o| ≤ o ^ m := by
    dsimp only [u]; rw [aF, ax (dE cs m)]
    exact ee (dc cs.le m) fp |>.trans (eI cs.le c3 (by linarith))
   have hq : |w o / s| ≤ 2 * o ^ m := by
    have e1 : w o / s = sin o ^ m * (deriv ρ o / s) +
     (m / s) * sin o ^ (m - 1) * cos o * ρ o := by dsimp only [w]; ring
    rw [e1]; refine (abs_add_le _ _).trans ?_
    have hy : |sin o ^ m * (deriv ρ o / s)| ≤ o ^ m := by
     rw [aF, ax (dE cs m)]; exact (ee (dc cs.le m) g1).trans (eI cs.le c3 (by linarith))
    have hK : |(m / s) * sin o ^ (m - 1) * cos o * ρ o| ≤ o ^ m := by
     rw [aF, aF, aF, ax (by positivity), ax (dE cs _)]
     have h1 : sin o ^ (m - 1) ≤ o ^ (m - 1) := eI cs.le c3 (by linarith)
     have h2 : (m / s) * o ^ (m - 1) ≤ o ^ m := by
      have : o ^ m = o * o ^ (m - 1) := by
       rw [e6 r.ne']; field_simp [r.ne']
      rw [this]; refine dD ?_ (dc r.le _)
      dsimp only [o]; exact gU (by dsimp only [m]; linarith) hsp.le
     have hu : |cos o| * |ρ o| ≤ 1 := bH (cr _) (ay _) fp
     calc m / s * sin o ^ (m - 1) * |cos o| * |ρ o|
           ≤ m / s * o ^ (m - 1) * 1 := by
            rw [aR (_ * _)]; exact c6 (bP h1 (by positivity)) hu (by positivity) (by positivity)
      _ = m / s * o ^ (m - 1) := aX _
      _ ≤ o ^ m := h2
    exact (fd hy hK).trans_eq (two_mul _).symm
   have hN : L o ≤ 25 * (o ^ m) ^ 2 := by
    have hF : 1 / 4 ≤ P o := (c1 o ⟨le_rfl, bv.2⟩).1; have hv : u o ^ 2 ≤ (o ^ m) ^ 2 := by
     rw [← aT]; exact cf (ay _) hC 2
    have hZ : (w o / s) ^ 2 / P o ≤ 16 * (o ^ m) ^ 2 := by
     rw [en (by linarith)]; have h4 : (w o / s) ^ 2 ≤ 4 * (o ^ m) ^ 2 := by
      have h := cf (ay _) hq 2; rw [aT] at h; exact h.trans_eq (by ring)
     have hnn : 0 ≤ (o ^ m) ^ 2 := aj _
     calc (w o / s) ^ 2 ≤ 4 * (o ^ m) ^ 2 := h4
      _ = 16 * (o ^ m) ^ 2 * (1 / 4) := by ring
      _ ≤ 16 * (o ^ m) ^ 2 * P o := bP hF (by linarith)
    have hnn : 0 ≤ (o ^ m) ^ 2 := aj (o ^ m); exact (fd hv hZ).trans (by linarith)
   have eF := c1 θ ⟨z, ae.2⟩
   have f2 : u θ ^ 2 + (w θ / s) ^ 2 / P θ ≤ 25 * (o ^ m) ^ 2 := gn.trans hN
   have dl : 0 ≤ o ^ m := dc r.le m; have hg : |u θ| ≤ 5 * o ^ m := by
    have hf : 0 ≤ (w θ / s) ^ 2 / P θ := bC (aj _) (bj (by norm_num) eF.1).le
    have hsq : |u θ| ^ 2 ≤ (5 * o ^ m) ^ 2 := by
     rw [aT]; exact (le_add_of_nonneg_right hf).trans (f2.trans_eq (by ring))
    exact le_of_sq_le_sq hsq (aW (by norm_num) dl)
   have hp : |w θ / s| ≤ 8 * o ^ m := by
    have fc : 0 < P θ := bj (by norm_num : (0 : ℝ) < 1 / 4) eF.1
    have hk : (w θ / s) ^ 2 / P θ ≤ 25 * (o ^ m) ^ 2 := (le_add_of_nonneg_left (aj (u θ))).trans f2
    have h1 : (w θ / s) ^ 2 ≤ 25 * (o ^ m) ^ 2 * P θ := (en fc).mp hk
    have h2 : 25 * (o ^ m) ^ 2 * P θ ≤ 25 * (o ^ m) ^ 2 * 2 :=
     bP eF.2 (aW (by norm_num) (aj (o ^ m)))
    have hsq : |w θ / s| ^ 2 ≤ (8 * o ^ m) ^ 2 := by
     rw [aT]; refine (h1.trans h2).trans ?_
     have hnn : 0 ≤ (o ^ m) ^ 2 := aj (o ^ m); linarith
    exact le_of_sq_le_sq hsq (aW (by norm_num) dl)
   have g0 : 0 < sin θ := ce ⟨bj r z, by linarith [ae.2]⟩
   have e2 : 2 / π * θ ≤ sin θ := dt θ ae; exact l1 hd (wv := w θ) hsp g2 g0 e2 (add_comm _ _) hg hp
private lemma lR {d ae n : ℕ} (hd : 3 ≤ d) (dt : 1 ≤ ae) (hn : 0 < n)
  {Y : Fin n → Poly d} (hY : hB ae Y) {t : ℝ} (ht : 0 ≤ t)
  (ha : max t 1 ≤ ap d ae) :
  (af Y (t / ap d ae) - ah d t) ^ 2 + (deriv (af Y) (t / ap d ae) / ap d ae - deriv (ah d) t) ^ 2 ≤
    ((d : ℝ) - 1) * t ^ 4 / ap d ae ^ 4 := by
 obtain ⟨gs, e1, c1, d1, _⟩ := besselAvg_props hd
 obtain ⟨_, _, _, _, cd, fc, _, eF, _, _⟩ := dJ (by omega) hn hY; have cR := (kl hd).1 dt hn hY
 let s := ap d ae; have hsp : 0 < s := el (by omega) dt
 have g2 : s ^ 2 = (ae : ℝ) * ((ae : ℝ) + (d : ℝ) - 1) := fP (by omega)
 have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
 have cs : ∀ z ∈ Ioo (0 : ℝ) 1, |1 / z - cos z / sin z| ≤ z := fun z w => by
  have bv : 0 < sin z := ce ⟨w.1, by linarith [w.2, d4]⟩
  have hnn : 0 ≤ sin z - z * cos z := by
   have hm : MonotoneOn (fun x => sin x - x * cos x) (Icc 0 z) :=
    gT (convex_Icc _ _) (by fun_prop) (by fun_prop) fun x hx => by
     rw [interior_Icc] at hx
     have hd : Hd (fun y => sin y - y * cos y) (x * sin x) x := ((cg x).sub ((be x).mul
       (dg x))).congr_deriv (by dsimp only [id]; ring)
     rw [hd.deriv]
     exact aW hx.1.le
      (ez ⟨hx.1.le, by linarith [hx.2, w.2, d4]⟩)
   simpa using hm ⟨le_rfl, w.1.le⟩ ⟨w.1.le, le_rfl⟩ w.1.le
  have hub : sin z - z * cos z ≤ z ^ 2 * sin z := by
   have hm : MonotoneOn (fun x => x ^ 2 * sin x - (sin x - x * cos x))
     (Icc 0 z) :=
    gT (convex_Icc _ _) (by fun_prop) (by fun_prop) fun x hx => by
     rw [interior_Icc] at hx
     have hd : Hd (fun y => y ^ 2 * sin y - (sin y - y * cos y))
       (x * (sin x + x * cos x)) x :=
      ((((be x).pow 2).mul (cg x)).sub
       ((cg x).sub ((be x).mul (dg x)))).congr_deriv (by dsimp only [id, Pi.pow_apply]; ring)
     rw [hd.deriv]; have fn : x ≤ π / 2 := by linarith [hx.2, w.2, d4]
     exact aW hx.1.le (iH (ez ⟨hx.1.le, by linarith [pi_pos]⟩)
      (aW hx.1.le (i4 ⟨by linarith [hx.1, pi_pos], fn⟩)))
   have h := hm ⟨le_rfl, w.1.le⟩ ⟨w.1.le, le_rfl⟩ w.1.le; simp at h; linarith
  have fp : 1 / z - cos z / sin z = (sin z - z * cos z) / (z * sin z) := by
   field_simp [w.1.ne', bv.ne']
  rw [fp, aJ (bC hnn (bE w.1 bv).le), en (bE w.1 bv)]; linarith
 let h : ℝ → ℝ := fun u => af Y (u / s) - ah d u
 let hp : ℝ → ℝ := fun u => deriv (af Y) (u / s) / s - deriv (ah d) u
 let F : ℝ → ℝ := fun u => h u ^ 2 + hp u ^ 2 - ((d : ℝ) - 1) * u ^ 4 / s ^ 4
 have c0 : ContDiff ℝ 1 (deriv (af Y)) :=
  (cc.mp (cd.of_le (show ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2
 have dl : ContDiff ℝ 1 (deriv (ah d)) := (cc.mp c1).2.2
 have fk : ∀ u ∈ Ioo (0 : ℝ) t, ∃ f' ≤ 0, Hd F f' u := fun u hu => by
  have bt : u / s ∈ Ioo (0 : ℝ) 1 :=
   ⟨cj hu.1 hsp, (div_lt_one hsp).mpr (hu.2.trans_le ((bB t 1).trans ha))⟩
  have f4 : Hd h (hp u) u := (((de u (h₂ := af Y) ((cd.differentiable (by simp) (u / s)).hasDerivAt)
    ((be u).div_const s)).sub
    ((c1.differentiable (by norm_num) u).hasDerivAt))).congr_deriv
    (by dsimp only [hp, id]; ring)
  let r : ℝ := ((d : ℝ) - 1) * (1 / u - cos (u / s) / (s * sin (u / s))) *
   (deriv (af Y) (u / s) / s)
  have e2 : Hd hp (-(((d : ℝ) - 1) / u) * hp u - h u + r) u := by
   have h1 := ((c0.differentiable a1 (u / s)).hasDerivAt.comp u ((be u).div_const s)).div_const s
   have h2 := (dl.differentiable a1 u).hasDerivAt
   refine (h1.sub h2).congr_deriv ?_
   have gp := angCorr_ode (by omega) hn hY ⟨bt.1, by linarith [bt.2, d4]⟩
   rw [← g2] at gp; have ho2 := d1 u hu.1.ne'
   have c2 : deriv (deriv (af Y)) (u / s) =
    -(((d : ℝ) - 1) * (cos (u / s) / sin (u / s)) * deriv (af Y) (u / s) +
     s ^ 2 * af Y (u / s)) := by linarith
   have c3 : deriv (deriv (ah d)) u = -(((d : ℝ) - 1) / u * deriv (ah d) u + ah d u) := by linarith
   rw [c2, c3]; dsimp only [hp, h, r]; have b0 := (ce ⟨bt.1, by linarith [bt.2, d4]⟩).ne'
   field_simp [hsp.ne', hu.1.ne', b0]; ring
  have f2 : Hd (fun v => ((d : ℝ) - 1) * v ^ 4 / s ^ 4)
    (4 * ((d : ℝ) - 1) * u ^ 3 / s ^ 4) u := by
   refine ((((be u).pow 4).const_mul ((d : ℝ) - 1)).div_const (s ^ 4)).congr_deriv
    (by dsimp only [id, Pi.pow_apply]; ring)
  refine ⟨_, ?_, ((f4.pow 2).add (e2.pow 2)).sub f2⟩
  have o : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have eE : |r| ≤ ((d : ℝ) - 1) * u / s ^ 2 := by
   have h1 : 1 / u - cos (u / s) / (s * sin (u / s)) =
     (1 / (u / s) - cos (u / s) / sin (u / s)) / s := by
    have b0 := (ce ⟨bt.1, by linarith [bt.2, d4]⟩).ne'
    field_simp [hsp.ne', hu.1.ne', b0]
   have eu : |deriv (af Y) (u / s) / s| ≤ 1 := by
    have he := cR (u / s) ⟨bt.1.le, by linarith [bt.2, d4]⟩
    have : |deriv (af Y) (u / s) / s| ^ 2 ≤ 1 := by
     rw [aT]; nlinarith [aj (af Y (u / s))]
    nlinarith [ay (deriv (af Y) (u / s) / s)]
   dsimp only [r]; rw [h1, aF, aF, ax (by linarith), abs_div, ax hsp]
   calc ((d : ℝ) - 1) * (|1 / (u / s) - cos (u / s) / sin (u / s)| / s) *
         |deriv (af Y) (u / s) / s|
         ≤ ((d : ℝ) - 1) * ((u / s) / s) * 1 := c6 (bP (gU (cs (u / s) bt) hsp.le) (by linarith))
           eu (ay _) (aW o.le (bC (bC hu.1.le hsp.le) hsp.le))
    _ = ((d : ℝ) - 1) * u / s ^ 2 := by field_simp [hsp.ne']
  have gn : r ^ 2 ≤ ((d : ℝ) - 1) ^ 2 * u ^ 2 / s ^ 4 := by
   have := cf (ay _) eE 2; rw [aT] at this; exact this.trans_eq (by ring)
  have hcs : -2 * (((d : ℝ) - 1) / u) * hp u ^ 2 + 2 * hp u * r ≤
    u / (2 * ((d : ℝ) - 1)) * r ^ 2 := by
   have hsq : 0 ≤ 2 * (((d : ℝ) - 1) / u) * (hp u - u / (2 * ((d : ℝ) - 1)) * r) ^ 2 :=
    aW (aW ep (bC o.le hu.1.le)) (aj _)
   have hid : -2 * (((d : ℝ) - 1) / u) * hp u ^ 2 + 2 * hp u * r = u / (2 * ((d : ℝ) - 1)) * r ^ 2 -
      2 * (((d : ℝ) - 1) / u) * (hp u - u / (2 * ((d : ℝ) - 1)) * r) ^ 2 := by
    field_simp [hu.1.ne', (show (d : ℝ) - 1 ≠ 0 by linarith)]; ring
   linarith
  have g1 : u / (2 * ((d : ℝ) - 1)) * r ^ 2 ≤ 4 * ((d : ℝ) - 1) * u ^ 3 / s ^ 4 := by
   calc u / (2 * ((d : ℝ) - 1)) * r ^ 2
         ≤ u / (2 * ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 * u ^ 2 / s ^ 4) :=
          bP gn (bC hu.1.le (aW ep o.le))
    _ = (1 / 2) * (((d : ℝ) - 1) * u ^ 3 / s ^ 4) := by
     field_simp [o.ne', hsp.ne']
    _ ≤ 4 * ((d : ℝ) - 1) * u ^ 3 / s ^ 4 := by
     rw [show 4 * ((d : ℝ) - 1) * u ^ 3 / s ^ 4 = 4 * (((d : ℝ) - 1) * u ^ 3 / s ^ 4) by ring]
     have : 0 ≤ ((d : ℝ) - 1) * u ^ 3 / s ^ 4 := bC (aW o.le (bc hu.1.le 3)) (bc hsp.le 4); linarith
  linarith [show 2 * h u * hp u + 2 * hp u * (-(((d : ℝ) - 1) / u) * hp u - h u + r) -
   4 * ((d : ℝ) - 1) * u ^ 3 / s ^ 4 =
   (-2 * (((d : ℝ) - 1) / u) * hp u ^ 2 + 2 * hp u * r) - 4 * ((d : ℝ) - 1) * u ^ 3 / s ^ 4 by ring]
 have d2 : AntitoneOn F (Icc 0 t) := gS (convex_Icc _ _)
  (by have := cd.continuous; have := c1.continuous
      have := c0.continuous; have := dl.continuous
      dsimp only [F, h, hp]; fun_prop)
  (fun u hu => by
   rw [interior_Icc] at hu
   obtain ⟨_, _, hd⟩ := fk u hu; exact hd.differentiableAt.differentiableWithinAt)
  (fun u hu => by
   rw [interior_Icc] at hu
   obtain ⟨f', hf', hd⟩ := fk u hu; rwa [hd.deriv])
 have e0 := d2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; have f3 : F 0 = 0 := by simp [F, h, hp, fc, gs, eF, e1]
 rw [f3] at e0; dsimp only [F, h, hp] at e0; linarith
private lemma kh {d : ℕ} (hd : 3 ≤ d) :
  IntegrableOn (fun t : ℝ => (1 + t) ^ (-2 * ((d : ℝ) - 1)) * t ^ (d - 1)) (Ioi 0) volume := by
 have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
 have z : IntegrableOn (fun t : ℝ => (1 + t) ^ (-((d : ℝ) - 1))) (Ioi 0) volume := by
  have o : (∫⁻ t in Ioi (0 : ℝ), ofReal ((1 + t) ^ (-((d : ℝ) - 1)))) < ⊤ := by
   have r : ∀ R : ℝ, 0 ≤ R →
     (∫ t in (0 : ℝ)..R, (1 + t) ^ (-((d : ℝ) - 1))) ≤ 1 / ((d : ℝ) - 2) := fun R hR => by
    let F : ℝ → ℝ := fun t => -((1 + t) ^ (2 - (d : ℝ))) / ((d : ℝ) - 2)
    have ae := f1 (f := F) (a := 0) (b := R)
     (fun t ht => by
      rw [dW hR] at ht; have bv : 0 < 1 + t := by linarith [ht.1]
      exact ((((be t).const_add 1).rpow_const
       (inl bv.ne')).neg.div_const ((d : ℝ) - 2)).congr_deriv (by
       change -(1 * (2 - (d : ℝ)) * (1 + t) ^ ((2 - (d : ℝ)) - 1)) / ((d : ℝ) - 2) =
        (1 + t) ^ (-((d : ℝ) - 1))
       rw [show (2 - (d : ℝ)) - 1 = -((d : ℝ) - 1) by ring]
       field_simp [(show (d : ℝ) - 2 ≠ 0 by linarith)]; ring))
     ((iY (f := fun t : ℝ => 1 + t)
      (al.add bm).continuousOn fun t ht =>
       inl (by rw [dW hR] at ht; linarith [ht.1])).intervalIntegrable)
    rw [ae]; dsimp only [F]
    have hnn : 0 ≤ (1 + R) ^ (2 - (d : ℝ)) / ((d : ℝ) - 2) := bC (dc (by linarith) _) (by linarith)
    simp only [di, Real.one_rpow, neg_div]; linarith
   have bd : (∫⁻ t in Ioi (0 : ℝ), ofReal ((1 + t) ^ (-((d : ℝ) - 1)))) =
     ∫⁻ t : ℝ, ⨆ k : ℕ, (Ioc (0 : ℝ) (k : ℝ)).indicator
      (fun s => ofReal ((1 + s) ^ (-((d : ℝ) - 1)))) t := by
    rw [← bZ a6]
    refine df fun t => ?_
    by_cases ht : 0 < t
    · rw [bQ (s := Ioi (0 : ℝ)) ht]; symm
      refine le_antisymm (iSup_le fun k => by
       by_cases hk : t ≤ k <;> simp [Set.indicator, ht, hk]) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact le_iSup_of_le k (by
       rw [bQ (s := Ioc (0 : ℝ) k) ⟨ht, hk⟩])
    · rw [b6 (s := Ioi (0 : ℝ)) ht]; simp [show ∀ k : ℕ, t ∉ Ioc (0 : ℝ) k from fun k h => ht h.1]
   rw [bd, lintegral_iSup
    (fun k => (kp (f := fun s : ℝ => ofReal ((1 + s) ^ (-((d : ℝ) - 1))))
     (bb.comp ((aK.add b3).pow_const _))
     cn))
    (fun j k bt t => Set.indicator_le_indicator_of_subset
     (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr bt)) (fun _ => bot_le) t)]
   refine b2 (b := ofReal (1 / ((d : ℝ) - 2))) (iSup_le fun k => ?_)
    b7
   rw [bZ cn, ← dB
     (intervalIntegrable_iff_integrableOn_Ioc_of_le (cp k) |>.mp
      ((iY (by fun_prop) fun t ht => inl (by
        rw [dW (cp k)] at ht; linarith [ht.1])).intervalIntegrable))
     ((aE cn).mono fun t ht => dc (by linarith [ht.1]) _),
    ← cU (cp k)]
   exact dk (r k (cp k))
  exact ⟨(iY (by fun_prop) fun t (ht : 0 < t) => inl (by linarith)).aestronglyMeasurable a6,
   (ea _).mpr (lt_of_eq_of_lt (bn a6
    fun t (ht : 0 < t) => by
     rw [ai, aJ (dc (by linarith) _)]) o)⟩
 refine z.mono' ((ContinuousOn.mul (iY (by fun_prop)
  fun t (ht : 0 < t) => inl (by linarith)) (by fun_prop)).aestronglyMeasurable
  a6) ((aE a6).mono fun t (ht : 0 < t) => ?_)
 rw [ai, aJ (aW (dc (by linarith) _) (bc ht.le _))]
 have w : (t ^ (d - 1) : ℝ) ≤ (1 + t) ^ ((d : ℝ) - 1) := by
  rw [← bw t (d - 1), show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by
   rw [dK (by omega : 1 ≤ d), fQ]]
  exact eI ht.le (by linarith) (by linarith)
 calc (1 + t) ^ (-2 * ((d : ℝ) - 1)) * t ^ (d - 1)
       ≤ (1 + t) ^ (-2 * ((d : ℝ) - 1)) * (1 + t) ^ ((d : ℝ) - 1) := bP w (dc (by linarith) _)
  _ = (1 + t) ^ (-((d : ℝ) - 1)) := by
   rw [← cM (by linarith)]; congr 1; ring
private lemma gegenbauer_bessel {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (ho : 0 < ε) :
  ∃ L : ℕ, 1 ≤ L ∧ ∀ r : ℕ, L ≤ r → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d, hB r Y →
    |ap d r ^ d * (∫ w in (0 : ℝ)..Real.pi, af Y w ^ 4 * sin w ^ (d - 1)) - 2 * cE d| < ε ∧
    |ap d r ^ d * (∫ w in (0 : ℝ)..Real.pi, (3 * af Y w ^ 4 -
       6 * af Y w ^ 2 * (deriv (af Y) w / ap d r) ^ 2 -
       (3 * (d : ℝ) / ((d : ℝ) + 2)) * (deriv (af Y) w / ap d r) ^ 4) *
       sin w ^ (d - 1)) -
     2 * fe d| < ε := by
 have bd : ∀ {r n : ℕ} (bt : 1 ≤ r) (hn : 0 < n) {Y : Fin n → Poly d}
   (hY : hB r Y) (Φ : ℝ → ℝ → ℝ),
   Ct (fun p : ℝ × ℝ => Φ p.1 p.2) →
   (∀ a b : ℝ, Φ ((-1 : ℝ) ^ r * a) (-((-1 : ℝ) ^ r * b)) = Φ a b) →
   ap d r ^ d * (∫ w in (0 : ℝ)..Real.pi, Φ (af Y w) (deriv (af Y) w / ap d r) * sin w ^ (d - 1)) =
   2 * ∫ t in Ioi (0 : ℝ), (Ioc 0 (π / 2 * ap d r)).indicator (fun u =>
    Φ (af Y (u / ap d r)) (deriv (af Y) (u / ap d r) / ap d r) *
     (ap d r * sin (u / ap d r)) ^ (d - 1)) t :=
  fun {r n} bt hn {Y} hY Φ cd b0 => by
   obtain ⟨_, _, _, _, cs, _, _, _, ha, _⟩ := dJ (by omega) hn hY; let s := ap d r
   have hsp : 0 < s := el (by omega) bt
   have g2 : ∀ w, deriv (af Y) (π - w) = -((-1 : ℝ) ^ r * deriv (af Y) w) := fun w => by
     have h1 : Hd (fun φ => af Y (π - φ))
       (-(deriv (af Y) (π - w))) w :=
      (((cs.differentiable (by simp) (π - w)).hasDerivAt).comp w
       ((be w).const_sub π)).congr_deriv (by ring)
     have h2 : Hd (fun φ => (-1 : ℝ) ^ r * af Y φ)
       ((-1 : ℝ) ^ r * deriv (af Y) w) w :=
      ((cs.differentiable (by simp) w).hasDerivAt).const_mul _
     simp_rw [ha] at h1; linarith [h1.unique h2]
   let h : ℝ → ℝ := fun w => Φ (af Y w) (deriv (af Y) w / s) * sin w ^ (d - 1); have gs : Ct h := by
    have hc0 := cs.continuous
    have f3 := (cc.mp (cs.of_le (show ((0 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2.continuous
    exact (cd.comp (hc0.prodMk (f3.div_const s))).mul (bF.pow _)
   have eE := (iI (gs.intervalIntegrable (μ := volume) 0 (π / 2))
    (gs.intervalIntegrable (μ := volume) (π / 2) π)).symm
   have he : (∫ w in (π / 2)..Real.pi, h w) = ∫ w in (0 : ℝ)..(π / 2), h w := by
    have hc := intervalIntegral.integral_comp_sub_left h π (a := 0) (b := π / 2)
    rw [cv, show π - π / 2 = π / 2 by ring] at hc
    rw [← hc]; refine d9 fun w _ => ?_
    dsimp only [h]
    rw [ha, g2, sin_pi_sub, show -((-1 : ℝ) ^ r * deriv (af Y) w) / s =
      -((-1 : ℝ) ^ r * (deriv (af Y) w / s)) by ring, b0]
   rw [eE, he, ← two_mul]
   have hsc := intervalIntegral.integral_comp_div (fun u => h (u)) hsp.ne' (a := 0) (b := π / 2 * s)
   rw [zero_div, mul_div_cancel_right₀ _ hsp.ne'] at hsc
   rw [show s ^ d * (2 * ∫ w in (0 : ℝ)..(π / 2), h w) =
     2 * (s ^ (d - 1) * (s * ∫ w in (0 : ℝ)..(π / 2), h w)) by
      rw [show s ^ d = s ^ (d - 1) * s by
       rw [← pow_succ, show d - 1 + 1 = d by omega]]; ring,
    ← aw (a := s), ← hsc, ← f7,
    cU (by positivity : 0 ≤ π / 2 * s),
    show (∫ x in Ioc (0 : ℝ) (π / 2 * s), s ^ (d - 1) * h (x / s)) =
     ∫ t in Ioi (0 : ℝ), (Ioc 0 (π / 2 * s)).indicator
      (fun u => Φ (af Y (u / s)) (deriv (af Y) (u / s) / s) * (s * sin (u / s)) ^ (d - 1)) t by
     rw [i5 cn, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]; exact a0 cn fun u _ => by
      dsimp only [h]; rw [bq]; ring]
 obtain ⟨C, hC1, fp⟩ := (kl hd).2; have hg := kh hd
 have e0 : ∀ (Φ : ℝ → ℝ → ℝ) (A : ℝ), 0 ≤ A → Ct (fun p : ℝ × ℝ => Φ p.1 p.2) →
   (∀ a b : ℝ, |Φ a b| ≤ A * (a ^ 4 + b ^ 4)) →
   (∀ (r : ℕ) (a b : ℝ), Φ ((-1 : ℝ) ^ r * a) (-((-1 : ℝ) ^ r * b)) = Φ a b) →
   ∃ L : ℕ, 1 ≤ L ∧ ∀ r : ℕ, L ≤ r → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d, hB r Y →
     |ap d r ^ d * (∫ w in (0 : ℝ)..Real.pi,
      Φ (af Y w) (deriv (af Y) w / ap d r) * sin w ^ (d - 1)) -
      2 * ∫ t in Ioi (0 : ℝ), Φ (ah d t) (deriv (ah d) t) * t ^ (d - 1)| < ε :=
  fun Φ A hA cd e1 b0 => by
   by_contra hnot
   have hE : ∀ k : ℕ, ∃ r ≥ k + 1, ∃ n > 0, ∃ Y : Fin n → Poly d, hB r Y ∧
     ε ≤ |ap d r ^ d * (∫ w in (0 : ℝ)..Real.pi,
      Φ (af Y w) (deriv (af Y) w / ap d r) * sin w ^ (d - 1)) -
      2 * ∫ t in Ioi (0 : ℝ), Φ (ah d t) (deriv (ah d) t) * t ^ (d - 1)| :=
    fun k => by
     by_contra hk
     exact hnot ⟨k + 1, by omega, fun r bt n hn Y hY =>
      lt_of_not_ge fun hq => hk ⟨r, bt, n, hn, Y, hY, hq⟩⟩
   choose o ae nk hnk Yk hYk hbad using hE
   have c0 : Tendsto (fun k => ap d (o k)) atTop atTop := by
    refine gH.mpr fun B => ?_
    obtain ⟨K, hK⟩ := exists_nat_ge (max B 0 ^ 2 + 1)
    filter_upwards [eventually_ge_atTop K] with k hk
    have h1 : (max B 0) ^ 2 ≤ (o k : ℝ) := by
     have : ((K : ℝ)) ≤ (o k : ℝ) := by exact_mod_cast le_trans hk (by linarith [ae k])
     linarith
    have h2 : (max B 0) ^ 2 ≤ ap d (o k) ^ 2 := by
     rw [fP (by omega)]; have hu : (3 : ℝ) ≤ d := by exact_mod_cast hd
     have z : (1 : ℝ) ≤ o k := by exact_mod_cast (show 1 ≤ o k by linarith [ae k])
     nlinarith
    exact (bB B 0).trans (le_of_pow_le_pow_left₀ fY (el (by omega) (by linarith [ae k])).le h2)
   obtain ⟨K0, hv⟩ := (gH.mp c0 (4 * (d : ℝ))).exists_forall_of_atTop
   let fk : ℕ → ℝ → ℝ := fun k t => (Ioc 0 (π / 2 * ap d (o (k + K0)))).indicator (fun u =>
     Φ (af (Yk (k + K0)) (u / ap d (o (k + K0))))
      (deriv (af (Yk (k + K0))) (u / ap d (o (k + K0))) / ap d (o (k + K0))) *
      (ap d (o (k + K0)) * sin (u / ap d (o (k + K0)))) ^ (d - 1)) t
   have fc : Tendsto (fun k => ∫ t in Ioi (0 : ℝ), fk k t) atTop
     (𝓝 (∫ t in Ioi (0 : ℝ), Φ (ah d t) (deriv (ah d) t) * t ^ (d - 1))) :=
    iJ (F := fk)
     (fun t => 2 * A * C ^ 4 * ((1 + t) ^ (-2 * ((d : ℝ) - 1)) * t ^ (d - 1)))
     (fun k => by
      obtain ⟨_, _, _, _, cs, _, _, _, _, _⟩ := dJ (by omega) (hnk (k + K0)) (hYk (k + K0))
      let sk := ap d (o (k + K0))
      have hc0 : Ct (fun u : ℝ => af (Yk (k + K0)) (u / sk)) := cs.continuous.comp (bm.div_const sk)
      have f3 : Ct (fun u : ℝ => deriv (af (Yk (k + K0))) (u / sk) / sk) := ((cc.mp
        (cs.of_le (show ((0 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤ by simp))).2.2.continuous.comp
        (bm.div_const sk)).div_const sk
      have hz : Ct (fun u : ℝ => (ap d (o (k + K0)) * sin (u / ap d (o (k + K0)))) ^ (d - 1)) :=
       (al.mul (bF.comp (bm.div_const _))).pow _
      exact (Continuous.aestronglyMeasurable ((cd.comp (hc0.prodMk f3)).mul hz)).indicator cn)
     (hg.const_mul _)
     (fun k => (aE a6).mono fun t (ht : 0 < t) => by
      dsimp only [fk]; by_cases eu : t ∈ Ioc 0 (π / 2 * ap d (o (k + K0)))
      · rw [bQ eu, ai, aF]; have z : 1 ≤ o (k + K0) := by have := ae (k + K0); omega
        have hsp : 0 < ap d (o (k + K0)) := el (by omega) z
        have ⟨hb1, f2⟩ := fp z (hv (k + K0) (by omega)) (hnk (k + K0))
         (hYk (k + K0)) t ⟨ht.le, eu.2⟩
        have d1 : |ap d (o (k + K0)) * sin (t / ap d (o (k + K0)))| ≤ t := by
         rw [aF, ax hsp, aJ (ez ⟨by positivity, ((en hsp).mpr eu.2).trans (by linarith [pi_pos])⟩)]
         exact (bP (sin_le (by positivity)) hsp.le).trans_eq (ir t hsp.ne')
        have hf : ∀ {x : ℝ}, |x| ≤ C * (1 + t) ^ (-(((d : ℝ) - 1) / 2)) →
          x ^ 4 ≤ C ^ 4 * (1 + t) ^ (-2 * ((d : ℝ) - 1)) := fun {x} hx => by
         have gp : |x| ^ 4 = x ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, cw, aT, ← cw]
         rw [← gp]; refine (cf (ay _) hx 4).trans_eq ?_
         rw [bq, ← bw ((1 + t) ^ _) 4, ← dn (by linarith)]; congr 2; push_cast; ring
        calc |Φ _ _| * |_ ^ (d - 1)|
              ≤ (A * (C ^ 4 * (1 + t) ^ (-2 * ((d : ℝ) - 1)) +
                C ^ 4 * (1 + t) ^ (-2 * ((d : ℝ) - 1)))) * t ^ (d - 1) :=
               c6 ((e1 _ _).trans (bP (fd (hf hb1) (hf f2)) hA))
                (by rw [cG]; exact cf (ay _) d1 _)
                (by positivity) (by positivity)
         _ = _ := by ring
      · rw [b6 eu, dA]; positivity)
     ((aE a6).mono fun t (ht : 0 < t) => by
      have dt : Tendsto (fun k => ap d (o (k + K0))) atTop atTop :=
       c0.comp (tendsto_add_atTop_nat K0)
      have c1 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ k in atTop,
        (af (Yk (k + K0)) (t / ap d (o (k + K0))) - ah d t) ^ 2 +
        (deriv (af (Yk (k + K0))) (t / ap d (o (k + K0))) /
         ap d (o (k + K0)) - deriv (ah d) t) ^ 2 < δ ^ 2 :=
       fun {δ} cR => by
        filter_upwards [gH.mp dt
         (max (max t 1) (((d : ℝ) - 1) ^ (1 / 4 : ℝ) * t / sqrt δ + 1))] with k hk
        have z : 1 ≤ o (k + K0) := by have := ae (k + K0); omega
        have hsp : 0 < ap d (o (k + K0)) := el (by omega) z
        have hi := lR hd z (hnk (k + K0)) (hYk (k + K0)) ht.le ((bB _ _).trans hk)
        have e2 : ((d : ℝ) - 1) ^ (1 / 4 : ℝ) * t / sqrt δ < ap d (o (k + K0)) := by
         linarith [bK (max t 1) (((d : ℝ) - 1) ^ (1 / 4 : ℝ) * t / sqrt δ + 1)]
        refine hi.trans_lt ((div_lt_iff₀ (dj hsp 4)).mpr ?_)
        have hu : (3 : ℝ) ≤ d := by exact_mod_cast hd
        have fn : 0 ≤ ((d : ℝ) - 1) ^ (1 / 4 : ℝ) * t / sqrt δ := bC (aW (dc (by linarith) _) ht.le)
          (fX _)
        have hp := pow_lt_pow_left₀ e2 fn (by norm_num : 4 ≠ 0)
        rw [div_pow, bq, ← bw _ 4, ← dn (by linarith),
         show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, jz,
         show sqrt δ ^ 4 = (sqrt δ ^ 2) ^ 2 by ring,
         sq_sqrt cR.le, div_lt_iff₀ (by positivity)] at hp
        linarith
      have eF : Tendsto (fun k => af (Yk (k + K0)) (t / ap d (o (k + K0)))) atTop
        (𝓝 (ah d t)) := ks.mpr fun δ cR =>
       eventually_atTop.mp ((c1 cR).mono fun k hk => by
        rw [c4]
        have hnn := aj (deriv (af (Yk (k + K0))) (t / ap d (o (k + K0))) / ap d (o (k + K0)) -
         deriv (ah d) t)
        exact g3 2 cR.le (by rw [aT]; linarith))
      have d2 : Tendsto (fun k => deriv (af (Yk (k + K0))) (t / ap d (o (k + K0))) /
         ap d (o (k + K0))) atTop (𝓝 (deriv (ah d) t)) :=
       ks.mpr fun δ cR => eventually_atTop.mp ((c1 cR).mono fun k hk => by
         rw [c4]; have hnn := aj (af (Yk (k + K0)) (t / ap d (o (k + K0))) - ah d t)
         exact g3 2 cR.le (by rw [aT]; linarith))
      have c2 : Tendsto (fun k => ap d (o (k + K0)) * sin (t / ap d (o (k + K0))))
        atTop (𝓝 t) := by
       have hj : Tendsto (fun x : ℝ => sin x / x) (𝓝[≠] 0) (𝓝 1) := by
        have h0 := iM.mp (cg 0); rw [cos_zero] at h0
        exact h0.congr fun _ => by simp [smul_eq_mul, div_eq_inv_mul]
       have g1 : Tendsto (fun k => t / ap d (o (k + K0))) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
         ⟨dR.div_atTop dt, (gH.mp dt 1).mono fun k hk => div_ne_zero ht.ne' (by linarith)⟩
       have h1 := (hj.comp g1).mul_const t; rw [b4] at h1
       exact h1.congr' ((gH.mp dt 1).mono fun k hk => by
        dsimp only [Function.comp_apply]; have hb : ap d (o (k + K0)) ≠ 0 := by linarith
        field_simp [ht.ne', hb])
      refine (((cd.continuousAt.tendsto.comp (eF.prodMk_nhds d2)).mul (c2.pow (d - 1)))).congr' ?_
      filter_upwards [gH.mp dt (t * (2 / π))] with k hk
      have hm : t ∈ Ioc 0 (π / 2 * ap d (o (k + K0))) := ⟨ht, by
        have := bP hk (cQ pi_pos).le
        rwa [show π / 2 * (t * (2 / π)) = t by
         field_simp [pi_pos.ne']] at this⟩
      simp [fk, Set.indicator_of_mem hm])
   obtain ⟨k, hF⟩ := ks.mp (fc.const_mul 2) ε ho; have hk := hF k le_rfl
   rw [c4, ← bd (by have := ae (k + K0); omega) (hnk (k + K0)) (hYk (k + K0)) Φ cd (b0 _)] at hk
   linarith [hbad (k + K0)]
 obtain ⟨L1, hL1, h1⟩ := e0 (fun a _ => a ^ 4) 1 ci (by fun_prop)
  (fun a b => by rw [aJ (by positivity)]; nlinarith [bc (aj b) 2])
  (fun r a _ => by
   rw [bq, ← cw, show r * 4 = 2 * (2 * r) by omega, cw]; norm_num)
 obtain ⟨L2, hL2, h2⟩ := e0
  (fun a b => 3 * a ^ 4 - 6 * a ^ 2 * b ^ 2 - (3 * (d : ℝ) / ((d : ℝ) + 2)) * b ^ 4)
  6 (by norm_num) (by fun_prop)
  (fun a b => by
   have hy : 0 ≤ 3 * (d : ℝ) / ((d : ℝ) + 2) ∧ 3 * (d : ℝ) / ((d : ℝ) + 2) ≤ 3 :=
    ⟨by positivity, (en (by positivity)).mpr (by linarith)⟩
   refine ((abs_sub _ _).trans (fd (abs_sub _ _) le_rfl)).trans ?_
   rw [aJ (by positivity), aJ (by positivity), aJ (by positivity)]
   nlinarith [aj (a ^ 2 - b ^ 2), show (0 : ℝ) ≤ b ^ 4 by positivity,
    dD hy.2 (show (0 : ℝ) ≤ b ^ 4 by positivity)])
  (fun r a b => by
   have g0 : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← cw, aO, cw]; norm_num
   have hr : ((-1 : ℝ) ^ r) ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, cw, g0, bM]
   have hw : (-((-1 : ℝ) ^ r * b)) ^ 4 = ((-1 : ℝ) ^ r) ^ 4 * b ^ 4 := by ring
   have hl : ((-1 : ℝ) ^ r * a) ^ 4 = ((-1 : ℝ) ^ r) ^ 4 * a ^ 4 := bq _ _ 4
   have hC : ((-1 : ℝ) ^ r * a) ^ 2 = ((-1 : ℝ) ^ r) ^ 2 * a ^ 2 := bq _ _ 2
   have f2 : (-((-1 : ℝ) ^ r * b)) ^ 2 = ((-1 : ℝ) ^ r) ^ 2 * b ^ 2 := by ring
   rw [hl, hC, f2, hw, g0, hr]; ring)
 exact ⟨max L1 L2, le_trans hL1 (bB _ _), fun r bt n hn Y hY => ⟨h1 r ((bB _ _).trans bt) n hn Y hY,
   h2 r ((bK _ _).trans bt) n hn Y hY⟩⟩
/-! ### Section 5. Positivity and exact closed form of the limiting four-Bessel integral -/
private noncomputable def iA (d : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), deriv (ah d) t ^ 4 * t ^ (d - 1)
private lemma eW {d : ℕ} (hd : 3 ≤ d) (p q : ℕ) (w : p + q = 4) :
  IntegrableOn (fun t : ℝ => ah d t ^ p * deriv (ah d) t ^ q * t ^ (d - 1))
   (Ioi 0) volume := by
 obtain ⟨_, _, o, _, _⟩ := besselAvg_props hd; obtain ⟨_, C, _, hC⟩ := besselAvg_decay hd
 have hc0 := o.continuous
 have z := (cc.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from o)).2.2.continuous
 refine ((kh hd).const_mul (C ^ 4)).mono'
  (by fun_prop : Ct _).aestronglyMeasurable
  ((aE a6).mono fun t (ht : 0 < t) => ?_)
 obtain ⟨h1, h2⟩ := hC t ht.le; rw [ai, aF, aF, cG, cG, ax (dj ht _)]
 have hb := c6 (cf (ay _) h1 p) (cf (ay _) h2 q) (by positivity) (by positivity)
 refine (dD hb (bc ht.le _)).trans_eq ?_
 set r : ℝ := (1 + t) ^ (-(((d : ℝ) - 1) / 2))
 rw [bq, bq, show C ^ p * r ^ p * (C ^ q * r ^ q) = (C ^ p * C ^ q) * (r ^ p * r ^ q) by ring,
  ← pow_add, ← pow_add, w, ← bw r 4,
  ← dn (by linarith),
  show -(((d : ℝ) - 1) / 2) * (4 : ℕ) = -2 * ((d : ℝ) - 1) by push_cast; ring, aR]
private lemma l6 {d : ℕ} (hd : 3 ≤ d) :
  (∫ t in Ioi (0 : ℝ), ah d t ^ 2 * deriv (ah d) t ^ 2 * t ^ (d - 1)) = (1 / 3 : ℝ) * cE d := by
 obtain ⟨_, _, o, ae, _⟩ := besselAvg_props hd; obtain ⟨_, C, _, hC⟩ := besselAvg_decay hd
 let g := ah d; have hc0 : Ct g := o.continuous
 have hc1 : Ct (deriv g) := (cc.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from o)).2.2.continuous
 let F : ℝ → ℝ := fun t => g t ^ 3 * deriv g t * t ^ (d - 1)
 let h : ℝ → ℝ := fun t => (3 * (g t ^ 2 * deriv g t ^ 2 * t ^ (d - 1))) - g t ^ 4 * t ^ (d - 1)
 have cR : ∀ t : ℝ, 0 < t → Hd F (h t) t := fun t ht => by
  have c0 : Hd g (deriv g t) t := (o.differentiable (by norm_num) t).hasDerivAt
  have cs : Hd (deriv g) (deriv (deriv g) t) t := ((cc.mp
    (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from o)).2.2.differentiable a1 t).hasDerivAt
  have d2 : Hd (fun s : ℝ => s ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * t ^ (d - 2)) t :=
   ((be t).pow (d - 1)).congr_deriv
    (by rw [show d - 1 - 1 = d - 2 by omega]; dsimp only [id]; ring)
  refine ((((c0.pow 3).mul cs).mul d2)).congr_deriv ?_
  have ho := ae t ht.ne'; have c1 : deriv (deriv g) t = -(((d : ℝ) - 1) / t * deriv g t + g t) := by
   dsimp only [g] at ho ⊢; linarith
  have d1 : t ^ (d - 1) = t * t ^ (d - 2) := by
   rw [← fZ, show d - 2 + 1 = d - 1 by omega]
  change (3 * g t ^ (3 - 1) * deriv g t * deriv g t + g t ^ 3 * deriv (deriv g) t) *
   t ^ (d - 1) + g t ^ 3 * deriv g t * (((d - 1 : ℕ) : ℝ) * t ^ (d - 2)) = h t
  dsimp only [h]; rw [c1, dK (by omega : 1 ≤ d), fQ, d1]; field_simp [ht.ne']; ring
 have cd : F 0 = 0 := by simp [F, zero_pow (show d - 1 ≠ 0 by omega)]
 have z : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), (Ioc 0 (k : ℝ)).indicator h t) = F k := fun k => by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (cp k)
   (by dsimp only [F]; fun_prop : Ct F).continuousOn
   (fun t ht => cR t ht.1)
   ((by dsimp only [h]; fun_prop : Ct h).intervalIntegrable 0 k)
  rw [cd, cv, cU (cp k), ← fx cn] at h1
  rwa [i5 cn, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, ← fx cn]
 have r := eW hd 2 2 rfl
 have w : IntegrableOn (fun t : ℝ => g t ^ 4 * t ^ (d - 1)) (Ioi 0) volume := by
  simpa [g] using eW hd 4 0 rfl
 have c3 : IntegrableOn h (Ioi 0) volume := (r.const_mul 3).sub w
 have bv : Tendsto (fun k : ℕ => ∫ t in Ioi (0 : ℝ), (Ioc 0 (k : ℝ)).indicator h t)
   atTop (𝓝 (∫ t in Ioi (0 : ℝ), h t)) :=
  iJ (F := fun k t => (Ioc 0 (k : ℝ)).indicator h t)
   (fun t => |h t|)
   (fun k => ((by dsimp only [h]; fun_prop : Ct h).aestronglyMeasurable).indicator cn) c3.abs
   (fun k => (aE a6).mono fun t _ => by
    by_cases hm : t ∈ Ioc (0 : ℝ) k <;> simp [hm])
   ((aE a6).mono fun t (ht : 0 < t) => by
    obtain ⟨K, hK⟩ := exists_nat_ge t
    exact dR.congr' ((eventually_ge_atTop K).mono fun k hk => (bQ (s := Ioc (0 : ℝ) (k : ℝ))
      ⟨ht, hK.trans (Nat.cast_le.mpr hk)⟩ h).symm))
 have dl : Tendsto (fun k : ℕ => F k) atTop (𝓝 0) :=
  squeeze_zero_norm (a := fun k : ℕ => C ^ 4 * (1 + (k : ℝ))⁻¹) (fun k => by
   obtain ⟨h1, h2⟩ := hC k (cp k); have c2 := c6 (cf (ay _) h1 3) h2 (ay _) (by positivity)
   rw [ai]; dsimp only [F]; rw [aF, aF, cG, aJ (bc (cp (α := ℝ) k) _)]
   refine (dD c2 (bc (cp k) _)).trans ?_
   have bt : (C * (1 + (k : ℝ)) ^ (-(((d : ℝ) - 1) / 2))) ^ 3 *
     (C * (1 + (k : ℝ)) ^ (-(((d : ℝ) - 1) / 2))) =
     C ^ 4 * ((1 + (k : ℝ)) ^ (d - 1))⁻¹ ^ 2 := by
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [bq, show C ^ 3 * _ * (C * _) = C ^ 4 * ((1 + (k : ℝ)) ^ (-(((d : ℝ) - 1) / 2))) ^ 4 by ring,
     ← bw ((1 + (k : ℝ)) ^ _) 4, ← dn (by positivity),
     ← bw (1 + (k : ℝ)) (d - 1),
     ← dY (by positivity), ← bw _ 2,
     ← dn (by positivity), dK (by omega : 1 ≤ d), fQ]
    congr 2; push_cast; ring
   rw [bt, sq, aR, aR]; have dt : 0 < (1 + (k : ℝ)) ^ (d - 1) := by positivity
   have bd : ((1 + (k : ℝ)) ^ (d - 1))⁻¹ * (k : ℝ) ^ (d - 1) ≤ 1 := (inv_mul_le_iff₀ dt).mpr (by
     rw [aX]; exact cf (cp k) (by linarith) _)
   have b0 : ((1 + (k : ℝ)) ^ (d - 1))⁻¹ ≤ (1 + (k : ℝ))⁻¹ := inv_anti₀ (by positivity) (by
     simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + k) (show 1 ≤ d - 1 by omega))
   exact bP ((ee (by positivity) bd).trans b0) (by positivity))
   (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul
        (C ^ 4))
 simp_rw [z] at bv; have h0 : (∫ t in Ioi (0 : ℝ), h t) = 0 := hT bv dl
 rw [bW (f := fun t => 3 * (g t ^ 2 * deriv g t ^ 2 * t ^ (d - 1)))
   (g := fun t => g t ^ 4 * t ^ (d - 1)) (r.const_mul 3) w,
  aG] at h0
 unfold cE; dsimp only [g] at h0; linarith
private lemma lZ {k : ℕ} {fc : aa k → ℂ} (cd : Integrable fc volume)
  (bt : MemLp fc 2 volume) :
  (fourier (bt.toLp fc) : aa k → ℂ) =ᵐ[volume]
   fourier fc := by
 let g : Lp ℂ 2 (volume : Measure (aa k)) := bt.toLp fc
 have bd : Ct (fourier fc) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar jl cd
 have c1 : LocallyIntegrable (fun y : aa (k) => (fourier g : aa (k) → ℂ) y - fourier fc y) volume :=
  ((Lp.memLp (fourier g)).locallyIntegrable iG).sub bd.locallyIntegrable
 refine (ae_eq_zero_of_integral_contDiff_smul_eq_zero c1 fun φ z o => ?_).mono
  fun y hy => eQ.mp hy
 let ψ : SchwartzMap (aa (k)) ℂ := (o.comp_left (g := ofRealCLM) rfl).toSchwartzMap
   (ofRealCLM.contDiff.comp z)
 have c0 : ∀ y, ψ y = (φ y : ℂ) := fun _ => rfl
 have h1 : (∫ y, φ y • (fourier g : aa (k) → ℂ) y) = ∫ r, (fourier ψ : aa (k) → ℂ) r • fc r := by
  have hd := a4 (fun T : TemperedDistribution (aa (k)) ℂ => T ψ)
   (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
  rw [show (∫ y, φ y • (fourier g : aa (k) → ℂ) y) = ∫ y, ψ y • (fourier g : aa (k) → ℂ) y from
   cm (au fun y => by
    dsimp only; rw [c0, Complex.real_smul]; rfl), ← hd]
  exact cm (bt.coeFn_toLp.mono fun r c3 => by dsimp only [g]; rw [c3])
 have h2 : (∫ y, φ y • fourier fc y) = ∫ r, (fourier ψ : aa (k) → ℂ) r • fc r := by
  have c2 : (innerₛₗ (E := aa k) ℝ).flip = innerₛₗ ℝ :=
   LinearMap.ext fun u => LinearMap.ext fun v => a5 u v
  have ae := VectorFourier.integral_fourierIntegral_smul_eq_flip
   (e := fourierChar) (μ := (volume : Measure (aa k)))
   (ν := (volume : Measure (aa k))) (L := innerₛₗ (E := aa k) ℝ)
   (f := fc) (g := (ψ : aa k → ℂ)) Real.continuous_fourierChar
   jl cd ψ.integrable
  rw [c2] at ae
  calc (∫ y, φ y • fourier fc y)
        = ∫ y, fourier fc y • ψ y := cm (au fun y => by
          dsimp only; rw [c0, Complex.real_smul, aw, aO])
   _ = ∫ r, fc r • fourier (ψ : aa (k) → ℂ) r := ae
   _ = ∫ r, (fourier ψ : aa (k) → ℂ) r • fc r :=
    cm (au fun r => by
     dsimp only; rw [SchwartzMap.fourier_coe, aw, aw, aO])
 have bv : ∀ {w : aa (k) → ℂ}, LocallyIntegrable w volume →
   Integrable (fun y => φ y • w y) volume := fun {w} cs => by
  obtain ⟨M, hM⟩ := o.exists_bound_of_continuous z.continuous
  have cR : Integrable ((tsupport φ).indicator fun y => max M 0 * ‖w y‖) volume :=
   (integrable_indicator_iff o.isClosed.measurableSet).mpr
    ((cs.integrableOn_isCompact o).norm.const_mul (max M 0))
  refine cR.mono' (z.continuous.aestronglyMeasurable.smul cs.aestronglyMeasurable)
   (au fun y => by
    by_cases hy : y ∈ tsupport φ
    · rw [eM hy, aV]; exact dD ((hM y).trans (bB _ _)) (aH _)
    · rw [fv hy, image_eq_zero_of_notMem_tsupport hy, d3, dA])
 rw [show (fun y => φ y • ((fourier g : aa (k) → ℂ) y - fourier fc y)) = fun y =>
   φ y • (fourier g : aa (k) → ℂ) y - φ y • fourier fc y from funext fun _ => smul_sub _ _ _,
  bW (bv ((Lp.memLp (fourier g)).locallyIntegrable iG)) (bv bd.locallyIntegrable), h1, h2, sub_self]
private lemma cosine_plancherel {d : ℕ} (hd : 3 ≤ d) {f : aa d → ℝ}
  (cd : Ms f) (c0 : ∀ o, f (-o) = f o) (bv : ∀ o, 2 ≤ ‖o‖ → f o = 0)
  (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ o, o ≠ 0 → |f o| ≤ C / ‖o‖) :
  Integrable (fun o => f o ^ 2) volume ∧
  (∫ x : aa d, (∫ o : aa d, f o * cos (inner ℝ x o)) ^ 2) = (2 * π) ^ d * ∫ o : aa d, f o ^ 2 := by
 obtain ⟨C, _, hC⟩ := hbd; obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
 have c1 : Integrable (fun o => f o ^ 2) volume := by
  refine ⟨(cd.pow_const 2).aestronglyMeasurable, (ea _).mpr ?_⟩
  rw [lintegral_polar (F := fun a => ofReal ‖f a ^ 2‖) (by omega) (bb.comp (cd.pow_const 2).norm)]
  have fp : (∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ m) *
    ∫⁻ w in mS (0 : aa (m + 1)) 1, ofReal ‖f (r • w) ^ 2‖ ∂rH m) ≤
    ∫⁻ _ in Ioo (0 : ℝ) 2, ofReal (C ^ 2 * ad m * (2 : ℝ) ^ (m - 2)) := by
   rw [← bZ a6, ← bZ bi]
   refine fI fun r => ?_
   by_cases hr : 0 < r
   · rw [eM (show r ∈ Ioi (0 : ℝ) from hr)]; by_cases ae : r < 2
     · rw [eM (show r ∈ Ioo (0 : ℝ) 2 from ⟨hr, ae⟩)]
       have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1,
         ofReal ‖f (r • w) ^ 2‖ ≤ ofReal ((C / r) ^ 2) := fun w hw => by
        have c2 : ‖r • w‖ = r := by
         rw [aV, show ‖w‖ = 1 by simpa using hw, aX, ai, ax hr]
        refine dk ?_
        rw [ai, aJ (aj _), ← aT]
        have eE := hC (r • w) fun h0 => hr.ne' (by rw [h0, dA] at c2; exact c2.symm)
        rw [c2] at eE; exact cf (ay _) eE 2
       refine (fz (fw aq hw) (ofReal (r ^ m))).trans ?_
       rw [gq, ev (by omega), ← a8 (aj _), ← a8 (bc hr.le m)]
       refine dk ?_
       rw [show r ^ m * ((C / r) ^ 2 * ad m) = C ^ 2 * ad m * r ^ (m - 2) by
        rw [show r ^ m = r ^ 2 * r ^ (m - 2) by
         rw [← pow_add, show 2 + (m - 2) = m by omega]]; field_simp [hr.ne']]
       exact bP (cf hr.le ae.le _) (aW (aj C) (aI m).le)
     · rw [fv (show r ∉ Ioo (0 : ℝ) 2 from fun h => ae h.2)]
       have h0 : ∀ w ∈ mS (0 : aa (m + 1)) 1, ofReal ‖f (r • w) ^ 2‖ = 0 := fun w hw => by
        rw [bv _ (by simp [norm_smul, show ‖w‖ = 1 by simpa using hw,
                      abs_of_pos hr, not_lt.mp ae])]; simp
       rw [bn aq h0, fJ, bD]
   · rw [fv (show r ∉ Ioi (0 : ℝ) from hr), fv (show r ∉ Ioo (0 : ℝ) 2 from fun h => hr h.1)]
  exact b2 fp (by simp [Real.volume_Ioo, ENNReal.mul_lt_top])
 refine ⟨c1, ?_⟩
 have d2 : Integrable f volume := by
  have g0 : Integrable ((mB (0 : aa (m + 1)) 2).indicator fun _ => (1 : ℝ)) volume :=
   (dS (hs := fu.ne)).integrable_indicator bo.measurableSet
  refine ((g0.add c1).div_const 2).mono' cd.aestronglyMeasurable (au fun o => ?_)
  rw [ai]; by_cases h : o ∈ mB (0 : aa (m + 1)) 2
  · rw [jF, eM h]; nlinarith [aj (|f o| - 1), aT (f o)]
  · rw [jF, fv h, bv o (by simpa using h), abs_zero]; positivity
 let fc : aa (m + 1) → ℂ := fun o => (f o : ℂ); have cs : Integrable fc volume := d2.ofReal
 have bt : MemLp fc 2 volume := (memLp_two_iff_integrable_sq_norm cs.aestronglyMeasurable).mpr
   (by simpa [fc, Complex.norm_real] using c1)
 let g : Lp ℂ 2 (volume : Measure (aa (m + 1))) := bt.toLp fc
 have fn : (fourier g : aa (m + 1) → ℂ) =ᵐ[volume] fourier fc := lZ cs bt
 have d1 : ∀ y : aa (m + 1), ‖fourier fc y‖ ^ 2 =
   (∫ o, f o * cos (inner ℝ ((2 * π) • y) o)) ^ 2 := fun y => by
  have cR : (∫ o, f o * sin (-(2 * π * inner ℝ o y))) = 0 := by
   have h := kt (fun o => f o * sin (-(2 * π * inner ℝ o y))) volume
   have hn : (fun o => f (-o) * sin (-(2 * π * inner ℝ (-o) y))) =
     fun o => -(f o * sin (-(2 * π * inner ℝ o y))) := funext fun o => by
    rw [c0, inner_neg_left, mul_neg, neg_neg, sin_neg]; ring
   simp_rw [hn] at h; rw [gK] at h; linarith
  have bd : ∀ {t : ℝ → ℝ}, Ct t → (∀ r, |t r| ≤ 1) →
    Integrable (fun o => f o * t (-(2 * π * inner ℝ o y))) :=
   fun {t} e2 gp => d2.norm.mono'
    (show Ms fun o => f o * t (-(2 * π * inner ℝ o y)) from cd.mul (e2.comp (al.mul
      (bm.inner al)).neg).measurable).aestronglyMeasurable
    (au fun o => by
     change ‖f o * t _‖ ≤ ‖f o‖; rw [ai, aF, ← ai]
     exact ee (aH _) (gp _))
  rw [Real.fourier_eq']
  have c3 : (fun o => Complex.exp ((-2 * π * inner ℝ o y : ℝ) * Complex.I) • fc o) =
    fun o => ((f o * cos (-(2 * π * inner ℝ o y)) : ℝ) : ℂ) +
     ((f o * sin (-(2 * π * inner ℝ o y)) : ℝ) : ℂ) * Complex.I :=
   funext fun o => by
    dsimp only [fc]; rw [show (-2 * π * inner ℝ o y : ℝ) =
     -(2 * π * inner ℝ o y) by ring, Complex.exp_mul_I, aw,
     ← Complex.ofReal_cos, ← Complex.ofReal_sin, h9, h9]; ring
  simp_rw [c3]; have gs := bd bJ cr; have e0 := bd bF gE
  have f3 : Integrable (fun o => ((f o * cos (-(2 * π * inner ℝ o y)) : ℝ) : ℂ)) := gs.ofReal
  have fk : Integrable (fun o => ((f o * sin (-(2 * π * inner ℝ o y)) : ℝ) : ℂ) * Complex.I) :=
   e0.ofReal.mul_const Complex.I
  have eF : (∫ a, ((f a * cos (-(2 * π * inner ℝ a y)) : ℝ) : ℂ)) =
   ((∫ a, f a * cos (-(2 * π * inner ℝ a y)) : ℝ) : ℂ) := integral_ofReal
  have ae : (∫ a, ((f a * sin (-(2 * π * inner ℝ a y)) : ℝ) : ℂ)) =
   ((∫ a, f a * sin (-(2 * π * inner ℝ a y)) : ℝ) : ℂ) := integral_ofReal
  rw [b9 f3 fk, e3, eF, ae, cR, Complex.ofReal_zero, ff, di, kQ, ai, aT]
  congr 1; refine cm (au fun o => ?_)
  dsimp only; rw [cos_neg, aN, kT, eO, a5]
 have z : ∀ u : Lp ℂ 2 (volume : Measure (aa (m + 1))),
   (∫ y, ‖(u : aa (m + 1) → ℂ) y‖ ^ 2) = ‖u‖ ^ 2 := fun u => by
  have e1 : Integrable (fun y => ‖(u : aa (m + 1) → ℂ) y‖ ^ 2) :=
   (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal fY ENNReal.ofNat_ne_top,
   ENNReal.toReal_ofNat, ← ENNReal.toReal_pow, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul,
   one_div_mul_cancel fY, ENNReal.rpow_one,
   cH (au fun _ => aj _) e1.aestronglyMeasurable]
  · congr 1; refine df fun _ => (ENNReal.ofReal_pow (aH _) 2).trans ?_; simp [ofReal_norm]
 have gn : (∫ y, (∫ o, f o * cos (inner ℝ ((2 * π) • y) o)) ^ 2) = ∫ o, f o ^ 2 := by
  rw [← cm (f := fun y => ‖(fourier g : aa (m + 1) → ℂ) y‖ ^ 2)
    (fn.mono fun y hy => by dsimp only; rw [hy, d1 y]),
   z (fourier g), Lp.norm_fourier_eq, ← z g]
  exact cm (bt.coeFn_toLp.mono fun o f2 => by
   dsimp only [g]; rw [f2]; simp [fc, Complex.norm_real])
 have dl : (0 : ℝ) < (2 * π) ^ (m + 1) := by positivity
 have eu := (volume : Measure (aa (m + 1))).integral_comp_smul
  (fun x : aa (m + 1) => (∫ o, f o * cos (inner ℝ x o)) ^ 2) (2 * π)
 rw [gZ, eL, ax (eU.mpr dl), aw, gn] at eu; rw [eu, ← aR, dU dl.ne', b4]
private lemma integral_slice {m : ℕ} (hm : 2 ≤ m) {h : aa (m + 1) → ℝ}
  (c1 : Ct h) :
  (∫ z in mS (0 : aa (m + 1)) 1, h z ∂rH m) = ∫ φ in Ioo 0 π, sin φ ^ (m - 1) *
    ∫ w in mS (0 : aa m) 1, h (ac (cos φ) (sin φ • w)) ∂rH (m - 1) := by
 have := bA (show 1 ≤ m by omega)
 have : IsFiniteMeasure ((rH (m - 1)).restrict (mS (0 : aa m) 1)) :=
  by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
     exact bA (by omega)
 have cs : ∀ {k : ℕ} [IsFiniteMeasure ((rH k).restrict
   (mS (0 : aa (k + 1)) 1))] {g : aa (k + 1) → ℝ}, Ct g →
   IntegrableOn g (mS 0 1) (rH k) := fun {_} _ {_} o => by
  obtain ⟨M, hM⟩ := (dw _ _).exists_bound_of_continuousOn o.continuousOn
  exact (aY M).mono' o.aestronglyMeasurable ((aE aq).mono fun z hz => hM z hz)
 have c0 : ∀ {g : aa (m + 1) → ℝ}, Ct g →
   Ct (fun p : ℝ × aa m => g (ac (cos p.1) (sin p.1 • p.2))) :=
  fun {g} o => o.comp (dH.mpr fun i =>
   cases (bJ.comp aB) (fun j => (bF.comp aB).mul (((cA) j).comp aU)) i)
 have bv : ∀ (φ : ℝ) {g : aa (m + 1) → ℝ}, Ct g → IntegrableOn
   (fun w : aa m => g (ac (cos φ) (sin φ • w))) (mS 0 1)
   (rH (m - 1)) := fun φ {g} o => by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := bA (show 1 ≤ k by omega)
  exact cs ((c0 o).comp (al.prodMk bm))
 have hnn : ∀ {g : aa (m + 1) → ℝ}, Ct g → (∀ z, 0 ≤ g z) →
   (∫ z in mS (0 : aa (m + 1)) 1, g z ∂rH m) = ∫ φ in Ioo 0 π, sin φ ^ (m - 1) *
     ∫ w in mS (0 : aa m) 1, g (ac (cos φ) (sin φ • w)) ∂rH (m - 1) := by
  intro g o cR
  rw [cH (au cR) o.aestronglyMeasurable, lintegral_slice (g := fun z => ofReal (g z)) hm
    (bb.comp o.measurable),
   cH
    ((aE bi).mono fun φ bd => aW (bc (ce bd).le _) (dx fun _ => cR _))
    (Measurable.aestronglyMeasurable ((bF.pow (m - 1)).measurable.mul
     (c0 o).measurable.stronglyMeasurable.integral_prod_right'.measurable))]
  congr 1; refine bn bi fun φ bd => ?_
  rw [a8 (bc (ce bd).le _), dB (bv φ o) (au fun _ => cR _)]
 have r : ∀ {g : aa (m + 1) → ℝ}, Ct g → IntegrableOn (fun φ : ℝ => sin φ ^ (m - 1) *
    ∫ w in mS (0 : aa m) 1, g (ac (cos φ) (sin φ • w)) ∂rH (m - 1))
    (Ioo 0 π) := fun {g} o => by
  obtain ⟨M, hM⟩ := (dw (0 : aa (m + 1)) 1).exists_bound_of_continuousOn o.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioo 0 π)) := ⟨by simp [Real.volume_Ioo]⟩
  refine (aY (ad (m - 1) * max M 0)).mono'
   (Measurable.aestronglyMeasurable ((bF.pow (m - 1)).measurable.mul
    (c0 o).measurable.stronglyMeasurable.integral_prod_right'.measurable))
   ((aE bi).mono fun φ bd => ?_)
  have ae := ce bd; rw [ai, aF, ax (dj ae _)]
  refine (gh (ay _) (c5 ae.le (fb φ))).trans ((ai _ ▸ jX _).trans ((kB
    (bv φ o).norm (aY (max M 0)) aq fun w hw =>
    (hM _ (by
     simp only [Metric.mem_sphere, ju]
     refine (eT (aH _) ci).mp ?_
     rw [bM, co, aV, show ‖w‖ = 1 by simpa using hw, aX, ai, ax ae, cX])).trans
     (bB _ _)).trans_eq ?_))
  have c2 : ((rH (m - 1)) (mS (0 : aa m) 1)).toReal = ad (m - 1) := by
   obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
   exact c9 (by omega)
  rw [cI, aw, Measure.real, c2]
 let hp : aa (m + 1) → ℝ := fun z => max (h z) 0; let hn : aa (m + 1) → ℝ := fun z => max (-h z) 0
 have b0 : Ct hp := c1.max al; have bt : Ct hn := c1.neg.max al
 have cd : h = fun z => hp z - hn z := funext fun z => by
  dsimp only [hp, hn]; rcases le_total 0 (h z) with h0 | h0
  · rw [eo h0, em (by linarith), cv]
  · rw [em h0, eo (by linarith), gM, neg_neg]
 conv_lhs => rw [cd]
 rw [bW (cs b0) (cs bt), hnn b0 (fun _ => bK _ _), hnn bt (fun _ => bK _ _), ← bW (r b0) (r bt)]
 refine a0 bi fun φ _ => ?_
 rw [← mul_sub, ← bW (bv φ b0) (bv φ bt)]
 congr 1; exact a0 aq fun w _ => (dq cd (ac (cos φ) (sin φ • w))).symm
private lemma sphere_pair_stiefel {m : ℕ} (hm : 2 ≤ m) {a : aa (m + 1) → ℝ}
  (c0 : Ct a) (x : aa (m + 1)) :
  (∫ u in mS (0 : aa (m + 1)) 1, (∫ v in mS (0 : aa (m + 1)) 1,
    a u * a v * cos (inner ℝ x (u - v)) ∂rH m)
   ∂rH m) =
  ad m * ad (m - 1) * ∫ r in Ioo (0 : ℝ) 2, r ^ (m - 1) * (1 - r ^ 2 / 4) ^ (((m : ℝ) - 2) / 2) *
    ∫ p, a (sqrt (1 - r ^ 2 / 4) • p.1 + (r / 2) • p.2) *
     a (sqrt (1 - r ^ 2 / 4) • p.1 - (r / 2) • p.2) *
     cos (r * inner ℝ x p.2) ∂aC m := by
 have c3 : 1 ≤ m := by omega
 have := bA c3
 have : IsFiniteMeasure ((rH (m - 1)).restrict (mS (0 : aa m) 1)) :=
  by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
     exact bA (by omega)
 have := d8 m; have : IsFiniteMeasure (volume.restrict (Ioo 0 π)) := ⟨by simp [Real.volume_Ioo]⟩
 obtain ⟨Ma, g1⟩ := (dw (0 : aa (m + 1)) 1).exists_bound_of_continuousOn c0.continuousOn
 let B : ℝ := max Ma 0
 have hB : ∀ u : aa (m + 1), ‖u‖ = 1 → |a u| ≤ B := fun u hu =>
  le_trans (by simpa [Real.norm_eq_abs] using g1 u (by simp [hu])) (bB _ _)
 let K : aa (m + 1) × aa (m + 1) → ℝ := fun q => a q.1 * a q.2 * cos (inner ℝ x (q.1 - q.2))
 have bv : Ct K := ((c0.comp aB).mul (c0.comp aU)).mul (by fun_prop)
 have fn : ∀ {u v : aa (m + 1)} (φ : ℝ), (u, v) ∈ a3 m →
   ‖cos φ • u - sin φ • v‖ = 1 := fun {u v} φ ⟨hu, hv, ha⟩ =>
  (eT (aH _) ci).mp (by
   have h0 : inner ℝ u v = 0 := ha; have h1 : ‖u‖ = 1 := hu; have h2 : ‖v‖ = 1 := hv
   rw [bM, @norm_sub_sq_real (aa (m + 1)) _ _, aV, aV, ai, ai, bq, bq, aT, aT, aN, ar,
    bk, h0, h1, h2]
   linear_combination cX φ)
 have hb : ∀ u v : aa (m + 1), ‖u‖ = 1 → ‖v‖ = 1 → |K (u, v)| ≤ B ^ 2 := fun u v hu hv => by
  dsimp only [K]; rw [aF, aF, sq]
  exact (ee (by positivity) (cr _)).trans (c6 (hB u hu) (hB v hv) (ay _) (bK _ _))
 choose Q hQ using fun u : aa (m + 1) => cy (aS (k := m + 1) 0)
   (show ‖if ‖u‖ = 1 then u else ab 0‖ = 1 by split_ifs with h <;> simp [h])
 have b0 : ∀ u ∈ sD m, Q u (ab 0) = u := fun u hu => by
  simpa [show ‖u‖ = 1 by simpa [sD, sphere] using hu] using hQ u
 let H0 : (aa (m + 1) × aa (m + 1)) × ℝ → ℝ := fun q =>
  sin q.2 ^ (m - 1) * K (q.1.1, cos q.2 • q.1.1 - sin q.2 • q.1.2)
 have ae : Ct H0 := (bF.comp aU |>.pow _).mul
  (bv.comp ((aB.comp aB).prodMk
   (((bJ.comp aU).smul (aB.comp aB)).sub ((bF.comp aU).smul (aU.comp aB)))))
 have bt : ∀ p ∈ a3 m, ∀ φ ∈ Ioo 0 π, |H0 (p, φ)| ≤ B ^ 2 := fun p hp φ o => by
   dsimp only [H0]; rw [aF, ax (dj (ce o) _)]
   exact (gh (ay _) (c5 (ce o).le (fb φ))).trans (hb _ _ hp.1 (fn φ hp))
 have f4 : Ct (fun w : aa m => ac 0 w) := dH.mpr fun i =>
  cases al (fun j => (cA) j) i
 have cR : ∀ u ∈ sD m, ∀ w ∈ mS (0 : aa m) 1, (u, Q u (ac 0 w)) ∈ a3 m := fun u hu w hw => by
  refine ⟨by simpa [sD, sphere] using hu, ?_, ?_⟩
  · rw [(Q u).norm_map]; exact (eT (aH _) ci).mp
     (by rw [co, show ‖w‖ = 1 by simpa using hw]; ring)
  · change inner ℝ u _ = 0
    calc inner ℝ u (Q u (ac 0 w))
          = inner ℝ (Q u (ab 0)) (Q u (ac 0 w)) := by rw [b0 u hu]
     _ = 0 := by rw [(Q u).inner_map_map, bI, ch]
 have gs : ∀ u ∈ mS (0 : aa (m + 1)) 1, (∫ v in mS (0 : aa (m + 1)) 1, K (u, v) ∂rH m) =
   ∫ w in mS (0 : aa m) 1, (∫ φ in Ioo 0 π, H0 ((u, Q u (ac 0 w)), φ)) ∂rH (m - 1) := fun u hu => by
  have gn := ec (d := m) (Q u) (f := fun v => K (u, v))
   (bv.comp (al.prodMk bm)).aestronglyMeasurable
  have e0 := integral_slice hm (h := fun z => K (u, Q u z)) (bv.comp (al.prodMk (Q u).continuous))
  change (∫ v in sD m, K (u, v) ∂rH m) = _
  rw [← gn]; exact e0.trans (by
  have f3 : Integrable (fun q : aa m × ℝ => H0 ((u, Q u (ac 0 q.1)), q.2))
    (((rH (m - 1)).restrict (mS 0 1)).prod (volume.restrict (Ioo 0 π))) :=
   (aY (B ^ 2)).mono' (ae.comp ((al.prodMk
    ((Q u).continuous.comp f4)).prodMap bm)).aestronglyMeasurable
    (((iV (aq.prod bi)).mpr ((aE aq).mono fun w hw => (aE bi).mono fun φ o => ⟨hw, o⟩)).mono
     fun ⟨w, φ⟩ ⟨hw, o⟩ => (ai _).trans_le (bt _ (cR u hu w hw) φ o))
  rw [fr f3]; refine a0 bi fun φ _ => ?_
  dsimp only [H0]; rw [aG]; congr 1
  have eE : (∫ w in mS (0 : aa m) 1, K (u, Q u (ac (cos φ) (sin φ • (-w)))) ∂rH (m - 1)) =
    ∫ w in mS (0 : aa m) 1, K (u, Q u (ac (cos φ) (sin φ • w))) ∂rH (m - 1) := by
   obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
   exact ec (d := k) (LinearIsometryEquiv.neg ℝ (E := aa (k + 1)))
    (f := fun w => K (u, Q u (ac (cos φ) (sin φ • w)))) (by
    refine (bv.comp (al.prodMk ((Q u).continuous.comp ?_))).aestronglyMeasurable
    exact dH.mpr fun i => cases al (fun j => al.mul ((cA) j)) i)
  rw [← eE]; refine a0 aq fun w _ => ?_
  rw [show ac (cos φ) (sin φ • (-w)) = cos φ • ab 0 - sin φ • ac 0 w by
   ext i; exact cases (by simp [ch, aD])
    (fun j => by simp [dZ, aD]) i,
   d6, bh, bh, b0 u hu])
 have gp : Integrable H0 ((aC m).prod (volume.restrict (Ioo 0 π))) := by
  have he : ∀ᵐ p ∂aC m, p ∈ a3 m := by
   have eu := fl m
   rw [er, show {p | p ∉ a3 m} = (a3 m)ᶜ from rfl, ← iZ eu.compl, g6 hm (H := (a3 m)ᶜ.indicator 1)
     (aK.indicator eu.compl) Q b0,
    show (∫⁻ u in sD m, (∫⁻ w in mS (0 : aa m) 1, (a3 m)ᶜ.indicator 1 (u, Q u (ac 0 w)) ∂rH (m - 1))
      ∂rH m) = 0 by
     unfold sD sphere; rw [bn aq fun u hu => by
      rw [bn aq fun w hw => b6 (show (u, Q u (ac 0 w)) ∉ (a3 m)ᶜ from
        fun hc => hc (cR u hu w hw)) 1, fJ], fJ],
    bD]
  exact (aY (B ^ 2)).mono' ae.aestronglyMeasurable
   (((iV ((fl m).prod bi)).mpr (he.mono fun p hp => (aE bi).mono fun φ o => ⟨hp, o⟩)).mono
    fun ⟨p, φ⟩ ⟨hp, o⟩ => (ai _).trans_le (bt p hp φ o))
 have f2 := gi hm (H := fun p => ∫ φ in Ioo 0 π, H0 (p, φ))
  ae.measurable.stronglyMeasurable.integral_prod_right'.measurable
  ⟨π * B ^ 2, fun p hp => (ai _ ▸ jX _).trans
   ((kB ((Continuous.integrableOn_Icc (ae.comp (al.prodMk bm)).norm).mono_set
    Ioo_subset_Icc_self) (aY (B ^ 2))
    bi fun φ o => (ai _).trans_le (bt p hp φ o)).trans_eq
    (by rw [cI, aw, Measure.real, jq, cv, eg pi_pos.le]))⟩ Q b0
 have eF : ∀ φ : ℝ, (∫ p, H0 (p, φ) ∂aC m) = sin φ ^ (m - 1) *
   ∫ p, a (cos (φ / 2) • p.1 + sin (φ / 2) • p.2) * a (cos (φ / 2) • p.1 - sin (φ / 2) • p.2) *
    cos (2 * sin (φ / 2) * inner ℝ x p.2) ∂aC m := fun φ => by
  dsimp only [H0]; rw [aG]; congr 1
  have e1 : Ct (aP (k := m + 1) (φ / 2)) := by unfold aP; fun_prop
  have c2 := dL (μ := aC m) e1.measurable.aemeasurable
   (f := fun p : aa (m + 1) × aa (m + 1) => K (p.1, cos φ • p.1 - sin φ • p.2))
   (bv.comp (show Ct fun p : aa (m + 1) × aa (m + 1) =>
    (p.1, cos φ • p.1 - sin φ • p.2) by fun_prop)).aestronglyMeasurable
  rw [fm (by omega : 1 ≤ m) (φ / 2)] at c2
  refine c2.trans (cm (au fun ⟨u, v⟩ => ?_))
  have hc : cos φ = cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2 := by
   simpa [show 2 * (φ / 2) = φ by ring] using cos_two_mul' (φ / 2)
  have hs : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
   simpa [show 2 * (φ / 2) = φ by ring] using sin_two_mul (φ / 2)
  have fc : (aP (φ / 2) (u, v)).1 = cos (φ / 2) • u + sin (φ / 2) • v := by
   rfl
  have fk : cos φ • (aP (φ / 2) (u, v)).1 - sin φ • (aP (φ / 2) (u, v)).2 =
    cos (φ / 2) • u - sin (φ / 2) • v := by
   ext i; simp only [aP, PiLp.sub_apply, jw, dd, aw, hc, hs]
   linear_combination (cos (φ / 2) * u i - sin (φ / 2) * v i) * cX (φ / 2)
  dsimp only [K]; rw [fk, fc, show (cos (φ / 2) • u + sin (φ / 2) • v) -
   (cos (φ / 2) • u - sin (φ / 2) • v) = (2 * sin (φ / 2)) • v by
    ext i; simp; ring, ar]
 change (∫ u in mS (0 : aa (m + 1)) 1, (∫ v in mS (0 : aa (m + 1)) 1, K (u, v) ∂rH m) ∂rH m) = _
 have cs := (eq_inv_mul_iff_mul_eq₀ (bE (aI m) (aI (m - 1))).ne').mp f2; unfold sD sphere at cs
 rw [a0 aq gs, ← cs]; congr 1; rw [fr gp, a0 bi fun φ _ => eF φ]
 let γ : ℝ → ℝ := fun φ => 2 * sin (φ / 2); have d2 : ∀ φ, Hd γ (cos (φ / 2)) φ := fun φ => by
  have h1 := ((cg (φ / 2)).comp φ ((hasDerivAt_id' φ).div_const 2)).const_mul 2
  exact h1.congr_deriv (by ring)
 have c1 : γ '' Ioo 0 π = Ioo 0 2 := by
  ext r; constructor
  · rintro ⟨φ, o, rfl⟩
    exact ⟨bE zero_lt_two (ce ⟨by linarith [o.1], by linarith [o.1, o.2]⟩), by
     have e2 := strictMonoOn_sin ⟨by linarith [o.1, pi_pos], by linarith [o.2]⟩
      ⟨by linarith [pi_pos], le_rfl⟩ (show φ / 2 < π / 2 by linarith [o.2])
     have hf : sin (φ / 2) < 1 := by simpa [sin_pi_div_two] using e2
     linarith⟩
  · rintro ⟨hr0, dl⟩
    refine ⟨2 * arcsin (r / 2), ⟨bE zero_lt_two (arcsin_pos.mpr (by linarith)),
     by linarith [arcsin_lt_pi_div_two.mpr (by linarith : r / 2 < 1)]⟩, ?_⟩
    dsimp only [γ]; rw [ft _ fY, sin_arcsin (by linarith) (by linarith)]; ring
 have dt : InjOn γ (Ioo 0 π) := fun fp cd g2 h₂ h => by
  have := strictMonoOn_sin.injOn ⟨by linarith [cd.1, pi_pos], by linarith [cd.2]⟩
   ⟨by linarith [h₂.1, pi_pos], by linarith [h₂.2]⟩
   (jn fY h); linarith
 rw [← c1, integral_image_eq_integral_abs_deriv_smul bi (fun φ _ => (d2 φ).hasDerivWithinAt) dt]
 refine a0 bi fun φ o => ?_
 have hc0 : 0 < cos (φ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [o.1, pi_pos], by linarith [o.2]⟩
 have d1 : 1 - γ φ ^ 2 / 4 = cos (φ / 2) ^ 2 := by
  dsimp only [γ]; linear_combination -(cX (φ / 2))
 have hsq : sqrt (1 - γ φ ^ 2 / 4) = cos (φ / 2) := by rw [d1, cF hc0.le]
 have dl : γ φ / 2 = sin (φ / 2) := by dsimp only [γ]; ring
 have g0 : sin φ = γ φ * cos (φ / 2) := by
  simpa [γ, mul_assoc, show 2 * (φ / 2) = φ by ring] using sin_two_mul (φ / 2)
 rw [ax hc0, aw, hsq, dl, d1, g0, bq, ← Real.rpow_ofNat (cos (φ / 2)) 2, ← dn hc0.le,
  show (2 : ℝ) * (((m : ℝ) - 2) / 2) = (m : ℝ) - 2 by ring, ← aR, ← aR]
 congr 1
 rw [show cos (φ / 2) * γ φ ^ (m - 1) * cos (φ / 2) ^ ((m : ℝ) - 2) =
  γ φ ^ (m - 1) * (cos (φ / 2) ^ ((m : ℝ) - 2) * cos (φ / 2)) by ring,
  ← ji hc0.ne', show (m : ℝ) - 2 + 1 = ((m - 1 : ℕ) : ℝ) by
   rw [dK c3]; push_cast; ring, bw]
private lemma iv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
  (∫ s in Ioo (0 : ℝ) 1, s ^ (a - 1) * (1 - s) ^ (b - 1)) = Gamma a * Gamma b / Gamma (a + b) := by
 have hc := a4 Complex.re
  (Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
   (by simpa using ha) (by simpa using hb))
 have o := (intervalIntegrable_iff_integrableOn_Ioo_of_le ci).mp
  (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
   (by simpa using ha) (by simpa using hb))
 rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
  Complex.Gamma_ofReal, ← h9, kR,
  Complex.re_ofReal_mul, Complex.betaIntegral,
  cU ci, j4,
  show (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re =
   ∫ x in Ioo (0 : ℝ) 1, ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re from
   (Complex.reCLM.integral_comp_comm o).symm] at hc
 have r : ∀ s ∈ Ioo (0 : ℝ) 1, ((s : ℂ) ^ ((a : ℂ) - 1) * (1 - (s : ℂ)) ^ ((b : ℂ) - 1)).re =
   s ^ (a - 1) * (1 - s) ^ (b - 1) := fun s hs => by
  have h1 : (s : ℂ) ^ ((a : ℂ) - 1) = ((s ^ (a - 1) : ℝ) : ℂ) := by
   rw [← je, ← go, i8 hs.1.le]
  have h2 : (1 - (s : ℂ)) ^ ((b : ℂ) - 1) = (((1 - s) ^ (b - 1) : ℝ) : ℂ) := by
   rw [← je, ← go, ← go, i8 (by linarith [hs.2])]
  rw [h1, h2, ← h9, kR]
 rw [a0 bi r] at hc; exact (iB (cJ (by linarith)).ne').mpr (by linarith)
private lemma lr {d : ℕ} [NeZero d] (hd : 3 ≤ d) {x : aa d}
  (hx : x ≠ 0) :
  (∫ u in mS (0 : aa d) 1, u 0 * sin (inner ℝ x u) ∂rH (d - 1)) =
   -(ad (d - 1) * (x 0 / ‖x‖) * deriv (ah d) ‖x‖) := by
 obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
 simp only [bN]
 have := bA (show 1 ≤ m by omega)
 obtain ⟨_, _, bt, _, w⟩ := besselAvg_props hd; have ae : 0 < ‖x‖ := cO.mpr hx
 let o : aa (m + 1) := ab 0
 have bv : Hd (fun t : ℝ => ∫ u in mS (0 : aa (m + 1)) 1, cos (inner ℝ (x + t • o) u) ∂rH m)
   (∫ u in mS (0 : aa (m + 1)) 1, -(u 0 * sin (inner ℝ x u)) ∂rH m) 0 :=
  (jM (F := fun t u => cos (inner ℝ (x + t • o) u))
   (F' := fun t u => -(u 0 * sin (inner ℝ (x + t • o) u)))
   (s := mB (0 : ℝ) 1) (bound := fun _ => (1 : ℝ))
   (fs 0 one_pos)
   (au fun _ => (bJ.comp (al.inner bm)).aestronglyMeasurable)
   ((aY (1 : ℝ)).mono' (bJ.comp ((al (y := x + (0 : ℝ) • o)).inner bm)).aestronglyMeasurable
    (au fun u => by
     change ‖cos (inner ℝ (x + (0 : ℝ) • o) u)‖ ≤ 1
     rw [ai]; exact cr _))
   (((cA) 0).mul (bF.comp (al.inner bm))
    |>.neg.aestronglyMeasurable)
   ((aE aq).mono fun u hu _ _ => by
    have c2 : ‖u‖ = 1 := by simpa using hu
    have cd : |u 0| ≤ 1 := by simpa [o, c2] using cz o u
    rw [ai, abs_neg, aF]
    exact bH cd (ay _) (gE _))
   (aY 1)
   ((aE aq).mono fun u _ t _ => by
    have bd : Hd (fun s : ℝ => inner ℝ (x + s • o) u) (u 0) t := by
     have : (fun s : ℝ => inner ℝ (x + s • o) u) = fun s => inner ℝ x u + s * u 0 :=
      funext fun s => by simp [o, inner_add_left, inner_smul_left]
     rw [this]; simpa using ((be t).mul_const (u 0)).const_add (inner ℝ x u)
    exact (de t (h₂ := cos)
     (dg (inner ℝ (x + t • o) u)) bd).congr_deriv (by ring))).2.congr_deriv (by simp)
 have r : Hd (fun t : ℝ => ‖x + t • o‖) (x 0 / ‖x‖) 0 := by
  have hsq : Hd (fun t : ℝ => ‖x + t • o‖ ^ 2) (2 * x 0) 0 := by
   have : (fun t : ℝ => ‖x + t • o‖ ^ 2) = fun t => ‖x‖ ^ 2 + 2 * x 0 * t + t ^ 2 :=
    funext fun t => by
     rw [← am, bR, a7, a7, aN, ar, aN, ar, bk, am, am]; simp [o]; ring
   rw [this]
   exact ((((be (0 : ℝ)).const_mul (2 * x 0)).const_add (‖x‖ ^ 2)).add
    ((be (0 : ℝ)).pow 2)).congr_deriv (by norm_num)
  have z : ‖x + (0 : ℝ) • o‖ ^ 2 = ‖x‖ ^ 2 := by simp
  have cR := de (0 : ℝ) (h₂ := sqrt) (jt (by rw [z]; exact (dj ae 2).ne')) hsq
  exact (cR.congr_of_eventuallyEq (au fun t => (cF (aH (x + t • o))).symm)).congr_deriv
   (by rw [z, cF ae.le]; field_simp [ae.ne'])
 have c0 : ‖x + (0 : ℝ) • o‖ = ‖x‖ := by simp
 have b0 : Hd (ah (m + 1)) (deriv (ah (m + 1)) ‖x‖)
   ‖x + (0 : ℝ) • o‖ := by
  rw [c0]; exact (bt.differentiable (by norm_num) ‖x‖).hasDerivAt
 have cs : Hd (fun t : ℝ => ad m * ah (m + 1) ‖x + t • o‖)
   (ad m * (deriv (ah (m + 1)) ‖x‖ * (x 0 / ‖x‖))) 0 :=
  ((de (0 : ℝ) (h₂ := ah (m + 1)) b0 r).const_mul (ad m)).congr_deriv (by ring)
 simp only [bN] at w; simp_rw [w] at bv; have c1 := bv.unique cs; rw [gK] at c1; linarith
private lemma lL {d : ℕ} (hd : 3 ≤ d) (v : aa (d - 1)) :
  (∫ w in mS (0 : aa (d - 1)) 1, inner ℝ v w ^ 2 ∂rH (d - 2)) =
  (ad (d - 2) / ((d : ℝ) - 1)) * ‖v‖ ^ 2 := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 2 := ⟨d - 2, by omega⟩
 have bd : 1 ≤ k := by omega
 have := bA bd
 have r : ∀ j : Fin (k + 1), (∫ w in mS (0 : aa (k + 1)) 1, w j ^ 2 ∂rH k) =
   ad k / (((k + 2 : ℕ) : ℝ) - 1) := fun j => by
  have z : ∀ i : Fin (k + 1), (∫ w in mS (0 : aa (k + 1)) 1, w i ^ 2 ∂rH k) =
    ∫ w in mS (0 : aa (k + 1)) 1, w 0 ^ 2 ∂rH k := fun i => by
   obtain ⟨R, hR⟩ := cy (aS (k := k + 1) 0) (aS i)
   have hc := ec (d := k) R.symm (f := fun w : aa (k + 1) => w 0 ^ 2) (by fun_prop)
   change (∫ w in mS (0 : aa (k + 1)) 1, (R.symm w) 0 ^ 2
    ∂rH k) = ∫ w in mS (0 : aa (k + 1)) 1, w 0 ^ 2
    ∂rH k at hc
   rw [← hc]; refine a0 aq fun w _ => ?_
   have : (R.symm w) 0 = w i := by
    rw [← bI, ← R.inner_map_map, R.apply_symm_apply, hR, bI]
   dsimp only; rw [this]
  have o : (∑ i : Fin (k + 1), ∫ w in mS (0 : aa (k + 1)) 1, w i ^ 2 ∂rH k) = ad k := by
   rw [← eG (f := fun i (w : aa (k + 1)) => w i ^ 2) _ fun i _ => (aY (1 : ℝ)).mono' (((cA) i).pow
     2).aestronglyMeasurable ((aE aq).mono fun w hw => by
      have ae : ‖w‖ = 1 := by simpa using hw
      change ‖w i ^ 2‖ ≤ 1; rw [ai, cG]
      exact c5 (ay _) (by simpa [ae] using cz (ab i) w))]
   have h1 : ∀ w ∈ mS (0 : aa (k + 1)) 1, (∑ i : Fin (k + 1), w i ^ 2) = 1 := fun w hw => by
    have ae : ‖w‖ = 1 := by simpa using hw
    have := EuclideanSpace.norm_sq_eq w; simp only [ai, aT, ae, bM] at this; exact this.symm
   rw [a0 aq h1, cI, aw, aX, Measure.real, c9 bd]
  simp_rw [z] at o; rw [Finset.sum_const, gx, eL, nsmul_eq_mul] at o
  have bv : ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
  rw [bv] at o; have cd : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  rw [z j, iB cd.ne', aO]; exact o
 by_cases hv0 : v = 0
 · subst hv0; simp
 · have hnv : 0 < ‖v‖ := cO.mpr hv0
   obtain ⟨R, hR⟩ := cy (aS (k := k + 1) 0)
    (show ‖‖v‖⁻¹ • v‖ = 1 by
     rw [aV, ai, ax (eU.mpr hnv), bV hnv.ne'])
   have b0 : v = ‖v‖ • R (ab 0) := by
    rw [hR, c7, dU hnv.ne', dr]
   change (∫ w in mS (0 : aa (k + 1)) 1, inner ℝ v w ^ 2 ∂rH k) =
    ad k / (((k + 2 : ℕ) : ℝ) - 1) * ‖v‖ ^ 2
   rw [b0]; simp_rw [aN, bk, bq, aG]
   have hc := ec (d := k) R (f := fun w : aa (k + 1) => inner ℝ (R (ab 0)) w ^ 2) (by fun_prop)
   change (∫ w in mS (0 : aa (k + 1)) 1, inner ℝ (R (ab 0)) (R w) ^ 2 ∂rH k) =
    ∫ a in mS (0 : aa (k + 1)) 1, inner ℝ (R (ab 0)) a ^ 2 ∂rH k at hc
   rw [← hc]
   have bt : ∀ w : aa (k + 1), inner ℝ (R (ab 0)) (R w) ^ 2 = w 0 ^ 2 :=
    fun w => by rw [R.inner_map_map, bI]
   simp_rw [bt]; rw [r 0, aV, R.norm_map, aS, aX, ai, aT, aO]
private lemma kZ {d : ℕ} (hd : 3 ≤ d) {P : ℝ → ℝ} (cR : Ct P) :
  (∫ r in Ioo (0 : ℝ) 2, r ^ (d - 3) * (1 - r ^ 2 / 4) ^ ((d : ℝ) - 3) * P (r ^ 2 / 4)) =
   (2 : ℝ) ^ (d - 3) * ∫ s in Ioo (0 : ℝ) 1,
    s ^ ((d : ℝ) / 2 - 2) * (1 - s) ^ ((d : ℝ) - 3) * P s := by
 let _ := cR; let w : ℝ → ℝ := fun s => 2 * sqrt s
 have bv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt w ((sqrt s)⁻¹) (Ioo 0 1) s :=
  fun s hs => (((jt hs.1.ne').const_mul 2).congr_deriv
   (by field_simp [(bO.mpr hs.1).ne'])).hasDerivWithinAt
 have z : w '' Ioo (0 : ℝ) 1 = Ioo 0 2 := by
  ext r; refine ⟨fun ⟨s, hs, hr⟩ => ?_, fun hr =>
   ⟨r ^ 2 / 4, ⟨cj (dj hr.1 2) (by norm_num), by nlinarith [hr.1, hr.2]⟩, ?_⟩⟩
  · rw [← hr]; dsimp only [w]
    exact ⟨by have := bO.mpr hs.1; linarith,
     by have := sqrt_lt_sqrt hs.1.le hs.2; rw [sqrt_one] at this; linarith⟩
  · dsimp only [w]; rw [sqrt_div (aj r), cF hr.1.le, show (4 : ℝ) = 2 ^ 2 by norm_num, cF ep]; ring
 have o : Set.InjOn w (Ioo 0 1) := fun cd ae b0 bd h => by
  have hs : sqrt cd = sqrt b0 := by dsimp only [w] at h; linarith
  rw [← sq_sqrt ae.1.le, ← sq_sqrt bd.1.le, hs]
 rw [← z, integral_image_eq_integral_abs_deriv_smul bi bv o, ← aG]
 refine a0 bi fun s hs => ?_
 have cs : 0 < sqrt s := bO.mpr hs.1; have hsq : (w s) ^ 2 / 4 = s := by
  dsimp only [w]; rw [bq, sq_sqrt hs.1.le]; ring
 rw [aw, ax (eU.mpr cs), hsq]; dsimp only [w]
 have bt : (sqrt s)⁻¹ * ((2 * sqrt s) ^ (d - 3) * (1 - s) ^ ((d : ℝ) - 3)) =
   (2 : ℝ) ^ (d - 3) * (s ^ ((d : ℝ) / 2 - 2) * (1 - s) ^ ((d : ℝ) - 3)) := by
  have hsp : (sqrt s)⁻¹ * (sqrt s) ^ (d - 3) = s ^ ((d : ℝ) / 2 - 2) := by
   rw [fV, ← bw (s ^ _) (d - 3), ← dn hs.1.le, ← Real.rpow_neg_one, ← dn hs.1.le, ← cM hs.1]
   congr 1; rw [dK hd]; push_cast; ring
  rw [bq, show (sqrt s)⁻¹ * ((2 : ℝ) ^ (d - 3) * sqrt s ^ (d - 3) *
   (1 - s) ^ ((d : ℝ) - 3)) = (2 : ℝ) ^ (d - 3) *
   (((sqrt s)⁻¹ * sqrt s ^ (d - 3)) * (1 - s) ^ ((d : ℝ) - 3)) by ring, hsp]
 linear_combination P s * bt
private noncomputable def ba (m : ℕ) (o : aa (m + 1)) : ℝ := if 0 < ‖o‖ ∧ ‖o‖ < 2 then
  (ad (m - 1) / ad m ^ 2) * ‖o‖⁻¹ * (1 - ‖o‖ ^ 2 / 4) ^ (((m : ℝ) - 2) / 2)
 else 0
private noncomputable def bS (m : ℕ) (o : aa (m + 1)) : ℝ :=
 ((1 - ‖o‖ ^ 2 / 4) / (m : ℝ)) * (1 - (o 0 / ‖o‖) ^ 2) - (‖o‖ ^ 2 / 4) * (o 0 / ‖o‖) ^ 2
private lemma jD {m : ℕ} (hm : 2 ≤ m) :
  let κ := ad (m - 1) / ad m ^ 2; let w := ba m; let z := fun o => ba m o * bS m o
  (Ms w ∧ (∀ o, w (-o) = w o) ∧ (∀ o, 2 ≤ ‖o‖ → w o = 0) ∧ (∀ o, o ≠ 0 → |w o| ≤ κ / ‖o‖)) ∧
  (Ms z ∧ (∀ o, z (-o) = z o) ∧ (∀ o, 2 ≤ ‖o‖ → z o = 0) ∧ (∀ o, o ≠ 0 → |z o| ≤ κ / ‖o‖)) := by
 have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
 let κ : ℝ := ad (m - 1) / ad m ^ 2; have r : 0 < κ := cj (aI (m - 1)) (dj (aI m) 2)
 have h0 : Ms (ba m) ∧ (∀ o, ba m (-o) = ba m o) ∧
   (∀ o, 2 ≤ ‖o‖ → ba m o = 0) ∧ (∀ o, o ≠ 0 → |ba m o| ≤ κ / ‖o‖) := by
  refine ⟨cZ ((ca al bf).inter (ca bf al)).measurableSet (by fun_prop) aK,
   fun o => by simp [ba], fun o ae => if_neg fun h => by linarith [h.2], fun o _ => ?_⟩
  unfold ba; split_ifs with h
  · have h1 : 0 < 1 - ‖o‖ ^ 2 / 4 ∧ 1 - ‖o‖ ^ 2 / 4 ≤ 1 :=
     ⟨by nlinarith [h.1, h.2], by nlinarith [aj ‖o‖]⟩
    rw [aJ (aW (aW r.le (inv_nonneg.mpr h.1.le)) (dc h1.1.le _)), ek]
    exact ee (aW r.le (inv_nonneg.mpr h.1.le)) (Real.rpow_le_one h1.1.le h1.2 (by linarith))
  · rw [abs_zero]; exact bC r.le (aH o)
 refine ⟨h0, h0.1.mul (by unfold bS; fun_prop), fun o => by simp [h0.2.1, bS, neg_div],
  fun o ae => by simp [h0.2.2.1 o ae], fun o ae => ?_⟩
 by_cases h2 : ‖o‖ < 2
 · have hp := cO.mpr ae
   have hu : 0 ≤ (o 0 / ‖o‖) ^ 2 ∧ (o 0 / ‖o‖) ^ 2 ≤ 1 := ⟨aj _, by
    rw [div_pow, iD (dj hp 2), ← aT]
    exact cf (ay _) (by simpa using cz (ab 0) o) 2⟩
   have hs : 0 < ‖o‖ ^ 2 / 4 ∧ ‖o‖ ^ 2 / 4 < 1 := ⟨by positivity, by nlinarith⟩
   have ha : 0 ≤ ((1 - ‖o‖ ^ 2 / 4) / (m : ℝ)) * (1 - (o 0 / ‖o‖) ^ 2) ∧
     ((1 - ‖o‖ ^ 2 / 4) / (m : ℝ)) * (1 - (o 0 / ‖o‖) ^ 2) ≤ 1 :=
    ⟨aW (bC (by linarith) (by linarith)) (by linarith),
     bH ((iD (by linarith)).mpr (by linarith)) (by linarith) (by linarith)⟩
   have hb : 0 ≤ (‖o‖ ^ 2 / 4) * (o 0 / ‖o‖) ^ 2 ∧ (‖o‖ ^ 2 / 4) * (o 0 / ‖o‖) ^ 2 ≤ 1 :=
    ⟨by positivity, bH hs.2.le hu.1 hu.2⟩
   rw [aF]; exact (ee (ay _)
    (by unfold bS; exact cx.mpr ⟨by linarith, by linarith⟩)).trans (h0.2.2.2 o ae)
 · dsimp only; rw [h0.2.2.1 o (d7.mp h2), ff, abs_zero]; exact bC r.le (aH o)
private lemma kW {m : ℕ} (hm : 2 ≤ m) {q : aa (m + 1) → ℝ} (x : aa (m + 1))
 (bt : Ms q) (c1 : Integrable (fun z => (ba m z * q z) ^ 2) volume) :
 (∫ z, (ba m z * q z) * cos (inner ℝ x z)) = (ad (m - 1) / ad m ^ 2) *
   ∫ r in Ioo (0 : ℝ) 2, r ^ (m - 1) * (1 - r ^ 2 / 4) ^ (((m : ℝ) - 2) / 2) *
    ∫ w in mS (0 : aa (m + 1)) 1, q (r • w) * cos (inner ℝ x (r • w)) ∂rH m := by
  have cd : 1 ≤ m := by omega
  let κ : ℝ := ad (m - 1) / ad m ^ 2; have o := (jD hm).1
  have bd : Ms (fun z : aa (m + 1) => cos (inner ℝ x z)) := (bJ.comp (al.inner bm)).measurable
  have c0 : Integrable (fun z : aa (m + 1) =>
    (mB (0 : aa (m + 1)) 2).indicator (fun _ => (1 : ℝ)) z) volume :=
   (dS (C := (1 : ℝ)) (hs := fu.ne)).integrable_indicator cl
  have b0 : Integrable (fun z => (ba m z * q z) * cos (inner ℝ x z)) volume :=
   (c1.add c0).mono' ((o.1.mul bt).mul bd).aestronglyMeasurable
    (au fun z => by
     dsimp only [Pi.add_apply]; rw [ai, aF]
     refine (ee (ay _) (cr _)).trans ?_
     by_cases h : z ∈ mB (0 : aa (m + 1)) 2
     · rw [bQ h]; nlinarith [aj (|ba m z * q z| - 1), aT (ba m z * q z)]
     · rw [b6 h, o.2.2.1 z (by simpa using h)]; simp)
  rw [h5 cd (f := fun z => (ba m z * q z) * cos (inner ℝ x z)) ((o.1.mul bt).mul bd) b0,
   ← fx a6, ← fx bi,
   ← aG]
  refine a4 (integral _) (funext fun r => ?_)
  by_cases hr : r ∈ Ioo (0 : ℝ) 2
  · rw [bQ (show r ∈ Ioi (0 : ℝ) from hr.1), bQ hr]
    have bv : ∀ w ∈ mS (0 : aa (m + 1)) 1, (ba m (r • w) * q (r • w)) * cos (inner ℝ x (r • w)) =
      (κ * r⁻¹ * (1 - r ^ 2 / 4) ^ (((m : ℝ) - 2) / 2)) *
       (q (r • w) * cos (inner ℝ x (r • w))) := fun w hw => by
     have ae : ‖w‖ = 1 := by simpa using hw
     have cs : ‖r • w‖ = r := by
      rw [aV, ae, aX, ai, ax hr.1]
     have cR : 0 < r ∧ r < 2 := hr; dsimp only [ba]; rw [cs, if_pos cR]; dsimp only [κ]; ring
    rw [a0 aq bv, aG, show r ^ m = r * r ^ (m - 1) by rw [← fZ, show m - 1 + 1 = m by omega]]
    dsimp only [κ]; field_simp [hr.1.ne']
  · rw [b6 hr, bD]; by_cases hp : 0 < r
    · rw [bQ (show r ∈ Ioi (0 : ℝ) from hp)]; have c3 : 2 ≤ r := d7.mp fun h2 => hr ⟨hp, h2⟩
      have h0 : ∀ w ∈ mS (0 : aa (m + 1)) 1,
        (ba m (r • w) * q (r • w)) * cos (inner ℝ x (r • w)) = 0 :=
       fun w hw => by
        have ae : ‖w‖ = 1 := by simpa using hw
        rw [o.2.2.1 _ (by simp [norm_smul, ae, abs_of_pos hp, c3]), ff, ff]
      rw [a0 aq h0, integral_zero, bD]
    · rw [b6 (show r ∉ Ioi (0 : ℝ) from hp)]
private lemma lC {m : ℕ} (o : 1 ≤ m) (x : aa (m + 1)) (r : ℝ) :
  (∫ p : aa (m + 1) × aa (m + 1), cos (r * inner ℝ x p.2) ∂aC m) =
   ∫ p : aa (m + 1) × aa (m + 1), cos (inner ℝ x (r • p.1)) ∂aC m := by
 let φ : ℝ := -(π / 2); have z : Ct (aP (k := m + 1) φ) := by unfold aP; fun_prop
 have w : Ct (fun p : aa (m + 1) × aa (m + 1) => cos (r * inner ℝ x p.2)) :=
  bJ.comp (al.mul (al.inner aU))
 have h1 := dL (μ := aC m) z.measurable.aemeasurable w.stronglyMeasurable.aestronglyMeasurable
 rw [fm (d := m) o φ] at h1
 refine h1.trans (cm (au fun ⟨u, v⟩ => ?_))
 have h2 : (aP φ (u, v)).2 = u := by ext i; simp [aP, φ]
 dsimp only; rw [h2, ar]
private lemma lx {m : ℕ} (hm : 2 ≤ m) {g : aa (m + 1) → ℝ}
  (ae : Ms g) (w : ∃ M, ∀ u, |g u| ≤ M) :
  (∫ p : aa (m + 1) × aa (m + 1), g p.1 ∂aC m) =
   (ad m)⁻¹ * ∫ u in mS (0 : aa (m + 1)) 1, g u ∂rH m := by
 obtain ⟨M, hM⟩ := w
 choose Q hQ using fun u : aa (m + 1) => cy (aS (k := m + 1) 0)
   (show ‖if ‖u‖ = 1 then u else ab 0‖ = 1 by split_ifs with h <;> simp [h])
 have z : ∀ u ∈ sD m, Q u (ab 0) = u := fun u hu => by
  have := hQ u; rwa [if_pos (by simpa [sD, sphere] using hu)] at this
 have r : ((rH (m - 1)) (mS (0 : aa m) 1)).toReal = ad (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact c9 (show 1 ≤ k by omega)
 rw [gi hm (H := fun p => g p.1) (ae.comp cq) ⟨M, fun p _ => hM p.1⟩ Q z]
 have o : ∀ u : aa (m + 1), (∫ _ in mS (0 : aa m) 1, g u ∂rH (m - 1)) =
    ad (m - 1) * g u := fun u => by
  rw [cI, aw, Measure.real, r]
 rw [show sD m = mS (0 : aa (m + 1)) 1 from rfl, a0 aq (fun u _ => o u), aG]
 field_simp [(aI m).ne', (aI (m - 1)).ne']
private lemma l4 {m : ℕ} (hm : 2 ≤ m) (x : aa (m + 1)) (r : ℝ) :
  (∫ p : aa (m + 1) × aa (m + 1), (1 : ℝ) * 1 * cos (r * inner ℝ x p.2)
   ∂aC m) = (ad m)⁻¹ * ∫ w in mS (0 : aa (m + 1)) 1, (1 : ℝ) * cos (inner ℝ x (r • w)) ∂rH m := by
 simp only [b4]
 rw [lC (by omega) x r]
 exact lx hm (g := fun u => cos (inner ℝ x (r • u))) (by fun_prop) ⟨1, fun _ => cr _⟩
private lemma l0 {m : ℕ} (hm : 2 ≤ m) :
  let κ := ad (m - 1) / ad m ^ 2; let ae := ba m; let bd := fun z => ba m z * bS m z
  (Ms ae ∧ (∀ z, ae (-z) = ae z) ∧ (∀ z, 2 ≤ ‖z‖ → ae z = 0) ∧ (∀ z, z ≠ 0 → |ae z| ≤ κ / ‖z‖)) ∧
  (Ms bd ∧ (∀ z, bd (-z) = bd z) ∧ (∀ z, 2 ≤ ‖z‖ → bd z = 0) ∧ (∀ z, z ≠ 0 → |bd z| ≤ κ / ‖z‖)) ∧
  (∀ x : aa (m + 1), (∫ z, ae z * cos (inner ℝ x z)) = ah (m + 1) ‖x‖ ^ 2) := by
 have hd : 3 ≤ m + 1 := by omega
 have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
 have d1 : 1 ≤ m := by omega
 have := bA d1; have := d8 m; obtain ⟨_, _, _, _, bt⟩ := besselAvg_props hd; simp only [bN] at bt
 let κ : ℝ := ad (m - 1) / ad m ^ 2; have b0 : 0 < κ := cj (aI (m - 1)) (dj (aI m) 2)
 let bd : aa (m + 1) → ℝ := fun z => ba m z * bS m z; have c2 : Ms (bS m) := by unfold bS; fun_prop
 obtain ⟨w, o⟩ := jD hm; have bv := (cosine_plancherel hd w.1 w.2.1 w.2.2.1 ⟨κ, b0.le, w.2.2.2⟩).1
 have c3 := (cosine_plancherel hd o.1 o.2.1 o.2.2.1 ⟨κ, b0.le, o.2.2.2⟩).1
 have c0 : ∀ x : aa (m + 1), (∫ z, ba m z * cos (inner ℝ x z)) = ah (m + 1) ‖x‖ ^ 2 := fun x => by
  have hp := sphere_pair_stiefel hm (a := fun _ => (1 : ℝ)) al x
  have cd : (∫ u in mS (0 : aa (m + 1)) 1, sin (inner ℝ x u) ∂rH m) = 0 := by
   have hn := ec (d := m)
    (LinearIsometryEquiv.neg ℝ (E := aa (m + 1)))
    (f := fun u => sin (inner ℝ x u)) (by fun_prop)
   change (∫ u in mS (0 : aa (m + 1)) 1, sin (inner ℝ x (-u)) ∂rH m) =
    ∫ u in mS (0 : aa (m + 1)) 1, sin (inner ℝ x u) ∂rH m at hn
   simp_rw [inner_neg_right, sin_neg] at hn; rw [gK] at hn; linarith
  have cR : (∫ u in mS (0 : aa (m + 1)) 1, (∫ v in mS (0 : aa (m + 1)) 1,
     (1 : ℝ) * 1 * cos (inner ℝ x (u - v)) ∂rH m)
    ∂rH m) = (ad m * ah (m + 1) ‖x‖) ^ 2 := by
   simp_rw [b4, bU, cos_sub]
   have eu : IntegrableOn (fun v : aa (m + 1) => cos (inner ℝ x v))
     (mS 0 1) (rH m) :=
    (aY (1 : ℝ)).mono'
     (bJ.comp (al.inner bm)).aestronglyMeasurable
     (au fun _ => by rw [ai]; exact cr _)
   have dt : IntegrableOn (fun v : aa (m + 1) => sin (inner ℝ x v))
     (mS 0 1) (rH m) :=
    (aY (1 : ℝ)).mono'
     (bF.comp (al.inner bm)).aestronglyMeasurable
     (au fun _ => by rw [ai]; exact gE _)
   have d2 : ∀ u : aa (m + 1), (∫ v in mS (0 : aa (m + 1)) 1,
     (cos (inner ℝ x u) * cos (inner ℝ x v) + sin (inner ℝ x u) * sin (inner ℝ x v)) ∂rH m) =
     cos (inner ℝ x u) * (ad m * ah (m + 1) ‖x‖) := fun u => by
    rw [b9 (eu.const_mul _) (dt.const_mul _), aG, aG, bt x, cd, bD, di]
   simp_rw [d2]; rw [e3, bt x, sq]
  rw [cR, a0 bi fun r _ => by rw [l4 hm x r]] at hp
  have c1 := kW hm (q := fun _ => 1) x aK (by simpa using bv)
  simp only [aX] at c1; rw [c1]; simp only [b4] at hp ⊢
  simp_rw [← aR, aO _ (ad m)⁻¹, aR (ad m)⁻¹, aG] at hp
  field_simp [(aI m).ne', (aI (m - 1)).ne'] at hp ⊢; linarith
 exact ⟨w, o, c0⟩
private lemma l5 {m : ℕ} (hm : 2 ≤ m) {x : aa (m + 1)} (hx : x ≠ 0) :
 (∫ ξ, (ba m ξ * bS m ξ) * cos (inner ℝ x ξ)) = (x 0 / ‖x‖) ^ 2 * deriv (ah (m + 1)) ‖x‖ ^ 2 := by
 have hd : 3 ≤ m + 1 := by omega
 have c1 : 1 ≤ m := by omega
 have := bA c1; have := d8 m; let κ : ℝ := ad (m - 1) / ad m ^ 2
 have dt : 0 < κ := cj (aI (m - 1)) (dj (aI m) 2); have bt : Ms (bS m) := by unfold bS; fun_prop
 have o := (jD hm).2; have bv := (cosine_plancherel hd o.1 o.2.1 o.2.2.1 ⟨κ, dt.le, o.2.2.2⟩).1
 choose Q hQ using fun u : aa (m + 1) => cy (aS (k := m + 1) 0)
   (show ‖if ‖u‖ = 1 then u else ab 0‖ = 1 by split_ifs with h <;> simp [h])
 have dl : ∀ u ∈ sD m, Q u (ab 0) = u := fun u hu => by
  have b0 : ‖u‖ = 1 := by simpa [sD, sphere] using hu
  have := hQ u; rwa [if_pos b0] at this
 have hp := sphere_pair_stiefel hm (a := fun u : aa (m + 1) => u 0) ((cA) 0) x
 have cd : (∫ u in mS (0 : aa (m + 1)) 1, u 0 * cos (inner ℝ x u) ∂rH m) = 0 := by
  have hn := ec (d := m)
   (LinearIsometryEquiv.neg ℝ (E := aa (m + 1)))
   (f := fun u => u 0 * cos (inner ℝ x u)) (by fun_prop)
  change (∫ u in mS (0 : aa (m + 1)) 1, (-u) 0 * cos (inner ℝ x (-u)) ∂rH m) =
   ∫ u in mS (0 : aa (m + 1)) 1, u 0 * cos (inner ℝ x u) ∂rH m at hn
  have gp : (fun u : aa (m + 1) => (-u) 0 * cos (inner ℝ x (-u))) =
    fun u => -(u 0 * cos (inner ℝ x u)) := funext fun u => by
   simp [inner_neg_right, cos_neg]
  simp_rw [gp] at hn; rw [gK] at hn; linarith
 have ae := lr hd hx; simp only [bN] at ae
 have c2 : (∫ u in mS (0 : aa (m + 1)) 1, (∫ v in mS (0 : aa (m + 1)) 1,
    u 0 * v 0 * cos (inner ℝ x (u - v)) ∂rH m)
   ∂rH m) =
   ad m ^ 2 * (x 0 / ‖x‖) ^ 2 * deriv (ah (m + 1)) ‖x‖ ^ 2 := by
  have gn : IntegrableOn (fun v : aa (m + 1) => v 0 * cos (inner ℝ x v))
    (mS 0 1) (rH m) :=
   (aY (1 : ℝ)).mono' (((cA) 0).mul (bJ.comp (al.inner bm))).aestronglyMeasurable
    ((aE aq).mono fun v hv => by
     have cs : ‖v‖ = 1 := by simpa using hv
     change ‖v 0 * cos (inner ℝ x v)‖ ≤ 1; rw [ai, aF]
     exact bH (by simpa [cs] using cz (ab 0) v) (ay _) (cr _))
  have d1 : IntegrableOn (fun v : aa (m + 1) => v 0 * sin (inner ℝ x v))
    (mS 0 1) (rH m) :=
   (aY (1 : ℝ)).mono' (((cA) 0).mul (bF.comp (al.inner bm))).aestronglyMeasurable
    ((aE aq).mono fun v hv => by
     have cs : ‖v‖ = 1 := by simpa using hv
     change ‖v 0 * sin (inner ℝ x v)‖ ≤ 1; rw [ai, aF]
     exact bH (by simpa [cs] using cz (ab 0) v) (ay _) (gE _))
  have f4 : ∀ u : aa (m + 1), (∫ v in mS (0 : aa (m + 1)) 1,
    u 0 * v 0 * cos (inner ℝ x (u - v)) ∂rH m) =
    (u 0 * sin (inner ℝ x u)) * (-(ad m * (x 0 / ‖x‖) * deriv (ah (m + 1)) ‖x‖)) := fun u => by
   have fp : (fun v : aa (m + 1) => u 0 * v 0 * cos (inner ℝ x (u - v))) =
     fun v => (u 0 * cos (inner ℝ x u)) * (v 0 * cos (inner ℝ x v)) +
      (u 0 * sin (inner ℝ x u)) * (v 0 * sin (inner ℝ x v)) :=
    funext fun v => by rw [bU, cos_sub]; ring
   simp_rw [fp]; rw [b9 (gn.const_mul _) (d1.const_mul _), aG, aG, cd, ae, bD, dM]
  simp_rw [f4]; rw [e3, ae]; ring
 have bd : ∀ v : aa m, (∫ w in mS (0 : aa m) 1, inner ℝ v w ^ 2
   ∂rH (m - 1)) = (ad (m - 1) / (m : ℝ)) * ‖v‖ ^ 2 := fun v => by
  simpa [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] using lL hd v
 have c3 : ∀ r ∈ Ioo (0 : ℝ) 2, (∫ p : aa (m + 1) × aa (m + 1),
    (sqrt (1 - r ^ 2 / 4) • p.1 + (r / 2) • p.2) 0 *
    (sqrt (1 - r ^ 2 / 4) • p.1 - (r / 2) • p.2) 0 *
    cos (r * inner ℝ x p.2) ∂aC m) =
   (ad m)⁻¹ * ∫ w in mS (0 : aa (m + 1)) 1, bS m (r • w) * cos (inner ℝ x (r • w)) ∂rH m :=
  fun r hr => by
   have e0 := fm c1 (-(π / 2)); have e1 : Ms (aP (k := m + 1) (-(π / 2))) := by unfold aP; fun_prop
   let Fp : aa (m + 1) × aa (m + 1) → ℝ := fun p => (sqrt (1 - r ^ 2 / 4) • p.1 + (r / 2) • p.2) 0 *
    (sqrt (1 - r ^ 2 / 4) • p.1 - (r / 2) • p.2) 0 *
    cos (r * inner ℝ x p.2)
   have f2 : Ct Fp := by unfold Fp; fun_prop
   have h1 : (∫ p, Fp p ∂(aC m).map (aP (-(π / 2)))) = ∫ p, Fp (aP (-(π / 2)) p) ∂aC m :=
    dL e1.aemeasurable f2.aestronglyMeasurable
   rw [e0] at h1; change (∫ p, Fp p ∂aC m) = _; rw [h1]; dsimp only [Fp]
   have fn : 0 ≤ 1 - r ^ 2 / 4 := by nlinarith [hr.1, hr.2]
   have halg : ∀ p : aa (m + 1) × aa (m + 1), ((sqrt (1 - r ^ 2 / 4) • (aP (-(π / 2)) p).1 +
      (r / 2) • (aP (-(π / 2)) p).2) 0 *
     (sqrt (1 - r ^ 2 / 4) • (aP (-(π / 2)) p).1 - (r / 2) • (aP (-(π / 2)) p).2) 0) *
     cos (r * inner ℝ x (aP (-(π / 2)) p).2) =
     ((1 - r ^ 2 / 4) * p.2 0 ^ 2 - (r ^ 2 / 4) * p.1 0 ^ 2) *
      cos (inner ℝ x (r • p.1)) := fun ⟨u, v⟩ => by
    simp only [aP, cos_neg, sin_neg, cos_pi_div_two,
     sin_pi_div_two, d3, neg_neg, neg_smul, dr, dM, di,
     jw, PiLp.sub_apply, dd, PiLp.neg_apply, aw,
     ar]
    have : (sqrt (1 - r ^ 2 / 4) * -(v 0) + r / 2 * u 0) *
     (sqrt (1 - r ^ 2 / 4) * -(v 0) - r / 2 * u 0) =
     sqrt (1 - r ^ 2 / 4) ^ 2 * v 0 ^ 2 - (r ^ 2 / 4) * u 0 ^ 2 := by ring
    rw [this, sq_sqrt fn]
   simp_rw [halg]
   rw [gi hm
    (H := fun p => ((1 - r ^ 2 / 4) * p.2 0 ^ 2 - (r ^ 2 / 4) * p.1 0 ^ 2) *
     cos (inner ℝ x (r • p.1))) (by fun_prop)
    ⟨2, fun ⟨u, v⟩ ⟨hu, hv, _⟩ => by
     have hu0 : u 0 ^ 2 ≤ 1 := by
      rw [← aT]; exact c5 (ay _) (by simpa [hu] using cz (ab 0) u)
     have hv0 : v 0 ^ 2 ≤ 1 := by
      rw [← aT]; exact c5 (ay _) (by simpa [hv] using cz (ab 0) v)
     have := aj (u 0); have := aj (v 0)
     rw [aF]; exact (ee (ay _) (cr _)).trans (cx.mpr ⟨by nlinarith, by nlinarith⟩)⟩ Q dl]
   have : IsFiniteMeasure ((rH (m - 1)).restrict (mS (0 : aa m) 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact bA (show 1 ≤ k by omega)
   have c0 : ∀ u ∈ mS (0 : aa (m + 1)) 1, (∫ z in mS (0 : aa m) 1,
      ((1 - r ^ 2 / 4) * (Q u (ac 0 z)) 0 ^ 2 - (r ^ 2 / 4) * u 0 ^ 2) *
       cos (inner ℝ x (r • u)) ∂rH (m - 1)) =
     ad (m - 1) * (bS m (r • u) * cos (inner ℝ x (r • u))) :=
    fun u hu => by
     rw [e3, ← aR]; congr 1; let v : aa m := as ((Q u).symm (ab 0))
     have f3 : ∀ z : aa m, (Q u (ac 0 z)) 0 = inner ℝ v z := fun z => by
      rw [← bI, ← (Q u).symm.inner_map_map, (Q u).symm_apply_apply]
      have hc := fL (((Q u).symm (ab 0)) 0) 0 v z; rw [b8] at hc; rw [hc, bD, dM]
     have fc : ‖v‖ ^ 2 = 1 - u 0 ^ 2 := by
      have h1 : ‖(Q u).symm (ab 0)‖ ^ 2 = 1 := by simp
      conv_lhs at h1 => rw [← b8 ((Q u).symm (ab 0)), co]
      have eu : ((Q u).symm (ab 0)) 0 = u 0 := by
       rw [← eX, ← (Q u).inner_map_map, (Q u).apply_symm_apply,
        dl u (by simpa [sD, sphere] using hu), bI]
      rw [eu] at h1; dsimp only [v]; linarith
     simp_rw [f3]
     have fk : IntegrableOn (fun z : aa m => inner ℝ v z ^ 2)
       (mS 0 1) (rH (m - 1)) :=
      (aY (‖v‖ ^ 2)).mono'
       (((al (y := v)).inner bm).pow 2).aestronglyMeasurable
       ((aE aq).mono fun z hz => by
        have d2 : ‖z‖ = 1 := by simpa using hz
        change ‖inner ℝ v z ^ 2‖ ≤ ‖v‖ ^ 2; rw [ai, cG]
        exact cf (ay _) (by simpa [d2] using cz v z) 2)
     have cR : ((rH (m - 1)) (mS (0 : aa m) 1)).toReal = ad (m - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact c9 (show 1 ≤ k by omega)
     rw [bW (fk.const_mul _) (aY _), aG, bd v, fc, cI, aw, Measure.real, cR]
     have b0 : ‖u‖ = 1 := by simpa using hu
     have eF : ‖r • u‖ = r := by
      rw [aV, b0, aX, ai, ax hr.1]
     unfold bS; rw [eF, dd, aw, ft _ hr.1.ne']; field_simp [(show (m : ℝ) ≠ 0 by positivity)]
   rw [show sD m = mS (0 : aa (m + 1)) 1 from rfl, a0 aq c0, aG]
   field_simp [(aI m).ne', (aI (m - 1)).ne']
 rw [c2, a0 bi fun r hr => by rw [c3 r hr]] at hp
 rw [kW hm x bt bv]; simp_rw [← aR, aO _ (ad m)⁻¹, aR (ad m)⁻¹, aG] at hp
 field_simp [(aI m).ne', (aI (m - 1)).ne'] at hp ⊢; linarith
private lemma l2 {m : ℕ} (hm : 2 ≤ m) :
  let κ := ad (m - 1) / ad m ^ 2; let r := ba m; let w := fun o => ba m o * bS m o
  (Ms r ∧ (∀ o, r (-o) = r o) ∧ (∀ o, 2 ≤ ‖o‖ → r o = 0) ∧ (∀ o, o ≠ 0 → |r o| ≤ κ / ‖o‖)) ∧
  (Ms w ∧ (∀ o, w (-o) = w o) ∧ (∀ o, 2 ≤ ‖o‖ → w o = 0) ∧ (∀ o, o ≠ 0 → |w o| ≤ κ / ‖o‖)) ∧
  (∀ x : aa (m + 1), (∫ o, r o * cos (inner ℝ x o)) = ah (m + 1) ‖x‖ ^ 2) ∧
  (∀ x : aa (m + 1), x ≠ 0 → (∫ o, w o * cos (inner ℝ x o)) =
   (x 0 / ‖x‖) ^ 2 * deriv (ah (m + 1)) ‖x‖ ^ 2) := by
 obtain ⟨h0, h1, z⟩ := l0 hm; exact ⟨h0, h1, z, fun _ hx => l5 hm hx⟩
private lemma bessel4_closed {d : ℕ} (hd : 3 ≤ d) :
  cE d = (2 * π) ^ d * (ad (d - 2) ^ 2 / ad (d - 1) ^ 4) * (2 : ℝ) ^ (d - 3) *
   (Gamma ((d : ℝ) / 2 - 1) * Gamma ((d : ℝ) - 2) / Gamma ((3 * (d : ℝ) - 6) / 2)) ∧
  0 < cE d ∧
  fe d = 2 * ((d : ℝ) ^ 2 - (d : ℝ) - 4) / (((d : ℝ) + 2) * (3 * (d : ℝ) - 4)) * cE d := by
 obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
 have hm : 2 ≤ m := by omega
 have cR : 1 ≤ m := by omega
 have hd3 : (3 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hd
 have z : 0 < ((m + 1 : ℕ) : ℝ) / 2 - 1 := by linarith
 have ae : 0 < ((m + 1 : ℕ) : ℝ) - 2 := by linarith
 have c2 := aI m; have := bA cR; obtain ⟨_, _, hg, _, _⟩ := besselAvg_props hd
 have hQ : Ct (ah (m + 1)) := hg.continuous
 have g2 : Ct (deriv (ah (m + 1))) :=
  (cc.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) _ from hg)).2.2.continuous
 obtain ⟨o, cd, h4, hZ⟩ := l2 hm; let κ : ℝ := ad (m - 1) / ad m ^ 2
 have ha : 0 < κ := cj (aI (m - 1)) (dj c2 2)
 obtain ⟨f2, c1⟩ := cosine_plancherel hd o.1 o.2.1 o.2.2.1 ⟨κ, ha.le, o.2.2.2⟩
 obtain ⟨f3, hf⟩ := cosine_plancherel hd cd.1 cd.2.1 cd.2.2.1 ⟨κ, ha.le, cd.2.2.2⟩
 simp_rw [h4, ← cw, show 2 * 2 = 4 by rfl] at c1
 have e0 : (∫ x : aa (m + 1), ah (m + 1) ‖x‖ ^ 4) = ad m * cE (m + 1) := by
  have g1 := eW hd 4 0 rfl; simp only [pow_zero, aX, bN] at g1
  have hj : Ms (fun x : aa (m + 1) => ah (m + 1) ‖x‖ ^ 4) := ((hQ.comp bf).pow 4).measurable
  have hE : Integrable (fun x : aa (m + 1) => ah (m + 1) ‖x‖ ^ 4) volume := by
   refine ⟨hj.aestronglyMeasurable, (ea _).mpr ?_⟩
   rw [lintegral_polar cR (F := fun a => ofReal ‖ah (m + 1) ‖a‖ ^ 4‖)
    (bb.comp (bf.measurable.comp hj))]
   have mh : ∀ r ∈ Ioi (0 : ℝ), ofReal (r ^ m) * (∫⁻ w in mS (0 : aa (m + 1)) 1,
      ofReal ‖ah (m + 1) ‖r • w‖ ^ 4‖ ∂rH m) =
     ofReal (ad m) * ofReal (ah (m + 1) r ^ 4 * r ^ m) := fun r (hr : 0 < r) => by
    have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1, ofReal ‖ah (m + 1) ‖r • w‖ ^ 4‖ =
      ofReal (ah (m + 1) r ^ 4) := fun w hw => by
     have bd : ‖w‖ = 1 := by simpa using hw
     rw [aV, bd, aX, ai r, ax hr, ai, aJ (by positivity)]
    rw [bn aq hw, dV, et, ev cR, ← a8 (by positivity), ← a8 (by positivity),
     ← a8 c2.le]; congr 1; ring
   rw [bn a6 mh, dG (ofReal (ad m)) (f := fun x => ofReal (ah (m + 1) x ^ 4 * x ^ m))
     (bb.comp (((hQ.pow 4).mul (continuous_pow m)).measurable)),
    ← dB g1
     ((aE a6).mono fun r (hr : 0 < r) => by positivity)]
   exact eh b7 b7
  rw [h5 cR (f := fun x => ah (m + 1) ‖x‖ ^ 4) hj hE, cE, bN, ← aG (ad m)]
  refine a0 a6 fun r (hr : 0 < r) => ?_
  have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1, ah (m + 1) ‖r • w‖ ^ 4 = ah (m + 1) r ^ 4 := fun w hw => by
   have bd : ‖w‖ = 1 := by simpa using hw
   rw [aV, bd, aX, ai, ax hr]
  rw [a0 aq hw, cI, aw, Measure.real, c9 cR]; ring
 have dl : ∀ (q : aa (m + 1) → ℝ), Ms q → Integrable (fun ξ => (ba m ξ * q ξ) ^ 2) volume →
   (∫ ξ : aa (m + 1), (ba m ξ * q ξ) ^ 2) = κ ^ 2 * ∫ r in Ioo (0 : ℝ) 2,
    r ^ (m + 1 - 3) * (1 - r ^ 2 / 4) ^ (((m + 1 : ℕ) : ℝ) - 3) *
     ∫ w in mS (0 : aa (m + 1)) 1, q (r • w) ^ 2 ∂rH m :=
  fun q mi l7 => by
   rw [h5 cR (f := fun ξ => (ba m ξ * q ξ) ^ 2) ((o.1.mul mi).pow_const 2) l7, ← fx a6, ← fx bi,
    ← aG]
   refine a4 (integral _) (funext fun r => ?_)
   by_cases hr : r ∈ Ioo (0 : ℝ) 2
   · rw [bQ (show r ∈ Ioi (0 : ℝ) from hr.1), bQ hr]
     have me : 0 < 1 - r ^ 2 / 4 := by nlinarith [hr.1, hr.2]
     have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1, (ba m (r • w) * q (r • w)) ^ 2 =
       (κ ^ 2 * r⁻¹ ^ 2 * (1 - r ^ 2 / 4) ^ (((m + 1 : ℕ) : ℝ) - 3)) * q (r • w) ^ 2 :=
      fun w hw => by
       have bd : ‖w‖ = 1 := by simpa using hw
       have kv : ‖r • w‖ = r := by
        rw [aV, bd, aX, ai, ax hr.1]
       have mc : 0 < r ∧ r < 2 := hr; dsimp only [ba]; rw [kv, if_pos mc]; dsimp only [κ]
       rw [bq, bq, bq, ← bw ((1 - r ^ 2 / 4) ^ _) 2, ← dn me.le]; congr 2; push_cast; ring
     rw [a0 aq hw, aG, show r ^ m = r ^ 2 * r ^ (m + 1 - 3) by
       rw [← pow_add, show 2 + (m + 1 - 3) = m by omega]]
     field_simp [hr.1.ne']
   · rw [b6 hr, bD]; by_cases hp : 0 < r
     · rw [bQ (show r ∈ Ioi (0 : ℝ) from hp)]; have ma : 2 ≤ r := d7.mp fun h2 => hr ⟨hp, h2⟩
       have h0 : ∀ w ∈ mS (0 : aa (m + 1)) 1, (ba m (r • w) * q (r • w)) ^ 2 = 0 := fun w hw => by
        have bd : ‖w‖ = 1 := by simpa using hw
        rw [o.2.2.1 _ (by simp [norm_smul, bd, abs_of_pos hp, ma]), ff, zero_pow fY]
       rw [a0 aq h0, integral_zero, bD]
     · rw [b6 (show r ∉ Ioi (0 : ℝ) from hp)]
 set D : ℝ := ((m + 1 : ℕ) : ℝ)
 have eF : (∫ ξ : aa (m + 1), ba m ξ ^ 2) = κ ^ 2 * ad m * (2 : ℝ) ^ (m + 1 - 3) *
   (Gamma (D / 2 - 1) * Gamma (D - 2) / Gamma ((3 * D - 6) / 2)) := by
  have h1 := dl (fun _ => 1) aK (by simpa using f2); simp only [aX, bM, cI, aw, Measure.real, c9 cR] at h1
  have h2 := kZ hd (P := fun _ => ad m) al; rw [e3, e3] at h2; have hb := iv z ae
  rw [show D / 2 - 1 - 1 = D / 2 - 2 by ring, show D - 2 - 1 = D - 3 by ring,
   show D / 2 - 1 + (D - 2) = (3 * D - 6) / 2 by ring] at hb
  dsimp only [D] at h1 hb; rw [h1, e3, h2, hb]; ring
 simp only [bN, show m + 1 - 2 = m - 1 by omega]
 have c3 : cE (m + 1) = (2 * π) ^ (m + 1) * (ad (m - 1) ^ 2 / ad m ^ 4) * (2 : ℝ) ^ (m + 1 - 3) *
   (Gamma (D / 2 - 1) * Gamma (D - 2) / Gamma ((3 * D - 6) / 2)) := by
  rw [e0, eF] at c1; dsimp only [κ] at c1; field_simp [c2.ne'] at c1 ⊢; linarith
 have d2 : 0 < cE (m + 1) := by
  rw [c3]; have := cJ z; have := cJ ae; have := cJ (show 0 < (3 * D - 6) / 2 by linarith)
  have := aI (m - 1); have : 0 < 2 * π := by positivity
  positivity
 have eE : ∀ᵐ x : aa (m + 1), x ≠ 0 := by
  exact compl_mem_ae_iff.mpr (ig (0 : aa (m + 1)))
 have ho : (∫ x : aa (m + 1), (∫ ξ, (ba m ξ * bS m ξ) * cos (inner ℝ x ξ)) ^ 2) =
   (3 * ad m / (D * (D + 2))) * iA (m + 1) := by
  rw [cm (eE.mono fun x hx => by
   rw [hZ x hx, bq, ← cw, ← cw])]
  have fp := eW hd 0 4 rfl; simp only [pow_zero, b4, bN] at fp; have gp := iT hd (aS (k := m + 1) 0)
  simp only [bI, bN] at gp
  let fn : aa (m + 1) → ℝ := fun x => (x 0 / ‖x‖) ^ 4 * deriv (ah (m + 1)) ‖x‖ ^ 4
  have hl : Ms fn := ((((cA) 0).measurable.div bf.measurable).pow_const
    4).mul ((g2.comp bf).pow 4).measurable
  have hE : Integrable fn volume := by
   refine ⟨hl.aestronglyMeasurable, (ea _).mpr ?_⟩
   rw [lintegral_polar cR (F := fun a => ofReal ‖fn a‖) (bb.comp (bf.measurable.comp hl))]
   refine b2 (fw a6 fun r (hr : 0 < r) => show _ ≤ ofReal (ad m) *
     ofReal (deriv (ah (m + 1)) r ^ 4 * r ^ m) from ?_) ?_
   · have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1, ofReal ‖fn (r • w)‖ ≤
      ofReal (deriv (ah (m + 1)) r ^ 4) := fun w hw => by
      have bd : ‖w‖ = 1 := by simpa using hw
      have j0 : |w 0| ≤ 1 := by simpa [bd] using cz (ab 0) w
      change ofReal ‖((r • w) 0 / ‖r • w‖) ^ 4 * deriv (ah (m + 1)) ‖r • w‖ ^ 4‖ ≤ _
      rw [aV, bd, aX, ai r, ax hr, dd, aw, ft _ hr.ne', ai, aJ (by positivity)]
      exact dk (gh (by positivity)
       (by rw [← aJ (by positivity : 0 ≤ w 0 ^ 4), cG]
           exact c5 (ay _) j0))
     refine (fz (fw aq hw) _).trans_eq ?_
     rw [dV, et, ev cR, ← a8 (by positivity), ← a8 (by positivity), ← a8 c2.le]; congr 1; ring
   · rw [dG (ofReal (ad m)) (f := fun x => ofReal (deriv (ah (m + 1)) x ^ 4 * x ^ m))
      (bb.comp (((g2.pow 4).mul (continuous_pow m)).measurable)),
      ← dB fp
       ((aE a6).mono fun r (hr : 0 < r) => by positivity)]
     exact eh b7 b7
  rw [h5 cR (f := fn) hl hE, iA, bN, ← aG (3 * ad m / (D * (D + 2)))]
  refine a0 a6 fun r (hr : 0 < r) => ?_
  have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1,
    fn (r • w) = deriv (ah (m + 1)) r ^ 4 * w 0 ^ 4 := fun w hw => by
   have bd : ‖w‖ = 1 := by simpa using hw
   change ((r • w) 0 / ‖r • w‖) ^ 4 * deriv (ah (m + 1)) ‖r • w‖ ^ 4 = _
   rw [aV, bd, aX, ai, ax hr, dd, aw, ft _ hr.ne', aO]
  rw [a0 aq hw, aG, gp]; ring
 have hu : (∫ ξ : aa (m + 1), (ba m ξ * bS m ξ) ^ 2) =
   (D + 4) / (D * (D + 2) * (3 * D - 4)) * ∫ ξ : aa (m + 1), ba m ξ ^ 2 := by
  let bv : ℝ := 3 / (D * (D + 2)); let b0 : ℝ := -2 / (D * (D + 2))
  let bt : ℝ := (D + 1) / (D * (D + 2) * (D - 1)); have h1 := dl (bS m) (by unfold bS; fun_prop) f3
  have e2 := iW hd (aS (k := m + 1) 0); have eu := iT hd (aS (k := m + 1) 0)
  simp only [bI, bN] at e2 eu; have ih : (m : ℝ) = D - 1 := by simp [D]
  have f4 : ∀ r ∈ Ioo (0 : ℝ) 2, (∫ w in mS (0 : aa (m + 1)) 1, bS m (r • w) ^ 2 ∂rH m) =
    ad m * (bv * (r ^ 2 / 4) ^ 2 +
     b0 * ((r ^ 2 / 4) * (1 - r ^ 2 / 4)) + bt * (1 - r ^ 2 / 4) ^ 2) := fun r hr => by
   let s : ℝ := r ^ 2 / 4; let A : ℝ := (1 - s) / (D - 1); let B : ℝ := s + A
   have hw : ∀ w ∈ mS (0 : aa (m + 1)) 1,
     bS m (r • w) ^ 2 = (A ^ 2 - 2 * A * B * w 0 ^ 2) + B ^ 2 * w 0 ^ 4 :=
    fun w hw => by
     have bd : ‖w‖ = 1 := by simpa using hw
     unfold bS; dsimp only [A, B, s]; rw [aV, bd, aX, ai, ax hr.1, dd, aw, ft _ hr.1.ne', ih]; ring
   have hA : ∀ k : ℕ, IntegrableOn (fun w : aa (m + 1) => w 0 ^ k) (mS 0 1)
     (rH m) := fun k =>
    (aY (1 : ℝ)).mono'
     (((cA) 0).pow k).aestronglyMeasurable
     ((aE aq).mono fun w hw => by
      have bd : ‖w‖ = 1 := by simpa using hw
      change ‖w 0 ^ k‖ ≤ 1; rw [ai, cG]
      exact c5 (ay _) (by simpa [bd] using cz (ab 0) w))
   rw [a0 aq hw, b9 (f := fun w : aa (m + 1) => A ^ 2 - 2 * A * B * w 0 ^ 2)
     (g := fun w => B ^ 2 * w 0 ^ 4)
     ((aY _).sub ((hA 2).const_mul _)) ((hA 4).const_mul _),
    bW (aY _) ((hA 2).const_mul _),
    aG, aG, cI, aw, Measure.real,
    c9 cR, e2, eu]
   dsimp only [A, B, s, bv, b0, bt]
   field_simp [(show D ≠ 0 by linarith), (show D + 2 ≠ 0 by linarith),
    (show D - 1 ≠ 0 by linarith)]; ring
  have l8 : (∫ ξ : aa (m + 1), (ba m ξ * bS m ξ) ^ 2) = κ ^ 2 * ad m * (2 : ℝ) ^ (m + 1 - 3) *
    ∫ s in Ioo (0 : ℝ) 1, s ^ (D / 2 - 2) * (1 - s) ^ (D - 3) *
     (bv * s ^ 2 + b0 * (s * (1 - s)) + bt * (1 - s) ^ 2) := by
   rw [h1, a0 bi fun r hr => by rw [f4 r hr]]
   have h2 := kZ hd (P := fun s => ad m *
    (bv * s ^ 2 + b0 * (s * (1 - s)) + bt * (1 - s) ^ 2)) (by fun_prop)
   rw [h2]; simp_rw [← aR _ (ad m), aO _ (ad m), aR (ad m), aG]; ring
  have hC : ∀ p q : ℝ, 0 < p → 0 < q →
    IntegrableOn (fun s : ℝ => s ^ (p - 1) * (1 - s) ^ (q - 1)) (Ioo 0 1) volume :=
   fun p q hp hq => by
    have hc := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ci).mp
     (Complex.betaIntegral_convergent (u := (p : ℂ)) (v := (q : ℂ))
      (by simpa using hp) (by simpa using hq))).re
    exact hc.congr ((aE bi).mono fun s hs => by
     change ((((s : ℂ) ^ ((p : ℂ) - 1)) * ((1 - (s : ℂ)) ^ ((q : ℂ) - 1))).re) = _
     have h1 : (s : ℂ) ^ ((p : ℂ) - 1) = ((s ^ (p - 1) : ℝ) : ℂ) := by
      rw [← je, ← go, i8 hs.1.le]
     have h2 : (1 - (s : ℂ)) ^ ((q : ℂ) - 1) = (((1 - s) ^ (q - 1) : ℝ) : ℂ) := by
      rw [← je, ← go, ← go, i8 (by linarith [hs.2])]
     rw [h1, h2, ← h9, kR])
  set a : ℝ := D / 2 - 1; set b : ℝ := D - 2; have hy : 0 < a + 1 := by linarith
  have h8 : 0 < a + 2 := by linarith
  have hi : 0 < b + 1 := by linarith
  have hS : 0 < b + 2 := by linarith
  have hz : 0 < a + b := by linarith
  have he : 0 < a + b + 1 := by linarith
  have dt : (∫ s in Ioo (0 : ℝ) 1, s ^ (D / 2 - 2) * (1 - s) ^ (D - 3) *
    (bv * s ^ 2 + b0 * (s * (1 - s)) + bt * (1 - s) ^ 2)) =
    bv * (Gamma (a + 2) * Gamma b / Gamma (a + 2 + b)) +
    b0 * (Gamma (a + 1) * Gamma (b + 1) / Gamma (a + 1 + (b + 1))) +
    bt * (Gamma a * Gamma (b + 2) / Gamma (a + (b + 2))) := by
   have hp : ∀ s ∈ Ioo (0 : ℝ) 1, s ^ (D / 2 - 2) * (1 - s) ^ (D - 3) *
     (bv * s ^ 2 + b0 * (s * (1 - s)) + bt * (1 - s) ^ 2) =
     (bv * (s ^ (a + 2 - 1) * (1 - s) ^ (b - 1)) + b0 * (s ^ (a + 1 - 1) * (1 - s) ^ (b + 1 - 1))) +
      bt * (s ^ (a - 1) * (1 - s) ^ (b + 2 - 1)) := fun s hs => by
    have hU : 0 < 1 - s := by linarith [hs.2]
    have l9 : s ^ (a - 1) * s = s ^ (a + 1 - 1) := by
     rw [← ji hs.1.ne']; congr 1; ring
    have mj : s ^ (a - 1) * s ^ 2 = s ^ (a + 2 - 1) := by
     rw [← bw s 2, ← cM hs.1]; congr 1; push_cast; ring
    have mb : (1 - s) ^ (b - 1) * (1 - s) = (1 - s) ^ (b + 1 - 1) := by
     rw [← ji hU.ne']; congr 1; ring
    have mf : (1 - s) ^ (b - 1) * (1 - s) ^ 2 = (1 - s) ^ (b + 2 - 1) := by
     rw [← bw (1 - s) 2, ← cM hU]; congr 1; push_cast; ring
    rw [show D / 2 - 2 = a - 1 by ring, show D - 3 = b - 1 by ring, ← l9, ← mj, ← mb, ← mf]; ring
   have h6 := (hC (a + 2) b h8 ae).const_mul bv; have hP := (hC (a + 1) (b + 1) hy hi).const_mul b0
   have md := (hC a (b + 2) z hS).const_mul bt
   have e1 := b9 (h6.add hP) md; dsimp only [Pi.add_apply] at e1
   rw [a0 bi hp, e1, b9 h6 hP, aG, aG, aG, iv h8 ae, iv hy hi, iv z hS]
  have hK : Gamma (a + 2) = (a + 1) * a * Gamma a := by
   rw [show a + 2 = (a + 1) + 1 by ring, dp hy.ne', dp z.ne']; ring
  have h3 : Gamma (b + 2) = (b + 1) * b * Gamma b := by
   rw [show b + 2 = (b + 1) + 1 by ring, dp hi.ne', dp ae.ne']; ring
  have hv : Gamma (a + b + 2) = (a + b + 1) * (a + b) * Gamma (a + b) := by
   rw [show a + b + 2 = (a + b + 1) + 1 by ring, dp he.ne', dp hz.ne']; ring
  rw [show a + 2 + b = a + b + 2 by ring, show a + 1 + (b + 1) = a + b + 2 by ring,
   show a + (b + 2) = a + b + 2 by ring, hK, h3,
   dp z.ne', dp ae.ne', hv] at dt
  have hN : Gamma (a + b) ≠ 0 := (cJ hz).ne'
  have hk : bv * ((a + 1) * a * Gamma a * Gamma b / ((a + b + 1) * (a + b) * Gamma (a + b))) +
    b0 * (a * Gamma a * (b * Gamma b) / ((a + b + 1) * (a + b) * Gamma (a + b))) +
    bt * (Gamma a * ((b + 1) * b * Gamma b) / ((a + b + 1) * (a + b) * Gamma (a + b))) =
    (D + 4) / (D * (D + 2) * (3 * D - 4)) * (Gamma a * Gamma b / Gamma (a + b)) := by
   have ht : bv * ((a + 1) * a) + b0 * (a * b) + bt * ((b + 1) * b) =
     ((D + 4) / (D * (D + 2) * (3 * D - 4))) * ((a + b + 1) * (a + b)) := by
    simp only [bv, b0, bt, a, b]
    field_simp [(show D ≠ 0 by linarith), (show D + 2 ≠ 0 by linarith),
     (show D - 1 ≠ 0 by linarith), (show 3 * D - 4 ≠ 0 by linarith)]; ring
   calc bv * ((a + 1) * a * Gamma a * Gamma b /
         ((a + b + 1) * (a + b) * Gamma (a + b))) +
         b0 * (a * Gamma a * (b * Gamma b) / ((a + b + 1) * (a + b) * Gamma (a + b))) +
         bt * (Gamma a * ((b + 1) * b * Gamma b) / ((a + b + 1) * (a + b) * Gamma (a + b)))
         = (bv * ((a + 1) * a) + b0 * (a * b) + bt * ((b + 1) * b)) * (Gamma a * Gamma b) /
          ((a + b + 1) * (a + b) * Gamma (a + b)) := by
          simp_rw [← mul_div_assoc]; rw [← add_div, ← add_div]; congr 1; ring
    _ = (D + 4) / (D * (D + 2) * (3 * D - 4)) *
     (Gamma a * Gamma b / Gamma (a + b)) := by
     rw [ht, aR, mul_div_assoc, mul_div_mul_left _ _ (bE he hz).ne']
  rw [l8, dt, hk, eF, show a + b = (3 * D - 6) / 2 by ring]; ring
 have d1 : iA (m + 1) = (D + 4) / (3 * (3 * D - 4)) * cE (m + 1) := by
  rw [ho, hu, gG ((2 * π) ^ (m + 1)), ← c1, e0] at hf
  field_simp [c2.ne', (show D ≠ 0 by linarith), (show D + 2 ≠ 0 by linarith),
   (show 3 * D - 4 ≠ 0 by linarith)] at hf ⊢; linarith
 refine ⟨c3, d2, ?_⟩
 have fk := eW hd 4 0 rfl; have fc := eW hd 2 2 rfl; have g0 := eW hd 0 4 rfl
 simp only [pow_zero, aX, b4, bN] at fk fc g0
 have hR : (fun t : ℝ => (3 * ah (m + 1) t ^ 4 - 6 * ah (m + 1) t ^ 2 * deriv (ah (m + 1)) t ^ 2 -
   (3 * D / (D + 2)) * deriv (ah (m + 1)) t ^ 4) * t ^ m) =
   fun t => (3 * (ah (m + 1) t ^ 4 * t ^ m) -
    6 * (ah (m + 1) t ^ 2 * deriv (ah (m + 1)) t ^ 2 * t ^ m)) -
    (3 * D / (D + 2)) * (deriv (ah (m + 1)) t ^ 4 * t ^ m) :=
  funext fun _ => by ring
 unfold fe; simp only [bN]; change (∫ t in Ioi 0, (3 * ah (m + 1) t ^ 4 - 6 * ah (m + 1) t ^ 2 *
   deriv (ah (m + 1)) t ^ 2 - 3 * D / (D + 2) *
   deriv (ah (m + 1)) t ^ 4) * t ^ m) = _
 simp_rw [hR]
 refine (bW ((fk.const_mul 3).sub (fc.const_mul 6)) (g0.const_mul _)).trans ?_
 refine (a4 (· - _) (bW (fk.const_mul 3) (fc.const_mul 6))).trans ?_
 rw [aG, aG, aG]; have hh := l6 hd; simp only [bN] at hh; rw [hh]
 change 3 * cE (m + 1) - 6 * (1 / 3 * cE (m + 1)) - 3 * D / (D + 2) * iA (m + 1) = _; rw [d1]
 field_simp [(show D + 2 ≠ 0 by linarith), (show 3 * D - 4 ≠ 0 by linarith)]; ring
/-! ### Passing from the limiting integrals to a positive variance bound -/

private theorem riemannianLowerBound (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, 0 < L ∧
      ∀ ℓ : ℕ, L ≤ ℓ → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d,
        isHarmonicBasis ℓ Y →
          c / (ℓ : ℝ) ^ (d - 2) ≤ variance (riemannianNodalVolume Y) (gaussianCoefficients n) := by
  obtain ⟨_, hBesselVar, hBesselCov⟩ := bessel4_closed hd
  have hdReal : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hCovPos : 0 < fe d := by
    rw [hBesselCov]
    exact mul_pos (div_pos (by nlinarith) (mul_pos (by linarith) (by linarith))) hBesselVar
  obtain ⟨L, hL, hlim⟩ := gegenbauer_bessel hd (lt_min hBesselVar hCovPos)
  let K : ℝ := ad (d - 1) ^ 3 / (24 * (d : ℝ) * ad d)
  have hK : 0 < K := by
    dsimp only [K]
    exact div_pos (pow_pos (aI _) _) (mul_pos (mul_pos (by norm_num) (by linarith)) (aI _))
  refine ⟨(K * (fe d ^ 2 / (3 * cE d))) / (2 : ℝ) ^ (d - 2), by positivity,
    max L d, by omega, ?_⟩
  intro ℓ hℓ n hn Y hY
  have hLℓ : L ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ1 : 1 ≤ ℓ := hL.trans hLℓ
  have hℓpos : 0 < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hdℓ : (d : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (le_max_right _ _).trans hℓ
  let s := ap d ℓ
  have hs : 0 < s := el (by omega) hℓ1
  have hscale : s ≤ 2 * (ℓ : ℝ) := by
    dsimp only [s, ap]
    calc
      _ ≤ Real.sqrt ((2 * (ℓ : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by
        calc
          _ ≤ (ℓ : ℝ) * (4 * (ℓ : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hℓpos.le
          _ = _ := by ring)
      _ = _ := Real.sqrt_sq (by positivity)
  let varI := ∫ θ in (0 : ℝ)..Real.pi, af Y θ ^ 4 * Real.sin θ ^ (d - 1)
  let covI := ∫ θ in (0 : ℝ)..Real.pi,
    (3 * af Y θ ^ 4 - 6 * af Y θ ^ 2 * (deriv (af Y) θ / s) ^ 2 -
      (3 * (d : ℝ) / ((d : ℝ) + 2)) * (deriv (af Y) θ / s) ^ 4) * Real.sin θ ^ (d - 1)
  obtain ⟨hV, hC⟩ := hlim ℓ hLℓ n hn Y hY
  change |s ^ d * varI - 2 * cE d| < min (cE d) (fe d) at hV
  change |s ^ d * covI - 2 * fe d| < min (cE d) (fe d) at hC
  have hVhi : s ^ d * varI ≤ 3 * cE d := by
    linarith [(abs_lt.mp hV).2, min_le_left (cE d) (fe d)]
  have hClo : fe d ≤ s ^ d * covI := by
    linarith [(abs_lt.mp hC).1, min_le_right (cE d) (fe d)]
  have hvarI : 0 < varI := by
    obtain ⟨_, _, _, _, hTvar, hTpos⟩ := trispectrum_props hd hn hY
    rw [hTvar] at hTpos
    change 0 < 24 * ad d * ad (d - 1) * varI at hTpos
    by_contra! hnp
    have hnonneg : 0 ≤ 24 * ad d * ad (d - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (aI _).le) (aI _).le
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hnonneg hnp)) hTpos
  have hslope : Real.sqrt (a9 d ℓ) ^ 2 = s ^ 2 / (d : ℝ) := by
    rw [Real.sq_sqrt (gL (by omega) hℓ1).le, a9, fP (by omega)]
  refine (NodalVolumeEstimate.scaledRatio_le hs hscale hK.le hCovPos.le
    (mul_pos (pow_pos hs d) hvarI) hClo hVhi (m := d - 2)).trans ?_
  dsimp only [K]
  rw [NodalVolumeEstimate.scaledRatio_eq (by omega : 2 ≤ d) hs (by linarith : (0 : ℝ) < d)
    (aI (d - 1)) (aI d) hvarI hslope]
  exact var_ge_trispectrum hd hℓ1 hn hY

end

private theorem lowerBound :
    ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, 0 < L ∧
      ∀ ℓ : ℕ, L ≤ ℓ → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d,
        isHarmonicBasis ℓ Y →
          c / (ℓ : ℝ) ^ (d - 2) ≤ variance (nodalVolume Y) (gaussianCoefficients n) := by
  intro d hd
  obtain ⟨c, hc, L, hL, hBound⟩ := riemannianLowerBound d hd
  let α : ℝ := ((cK (d - 1) : ℝ))⁻¹
  have hα : 0 < α := inv_pos.mpr (NNReal.coe_pos.mpr (gk (d - 1)))
  refine ⟨α ^ 2 * c, by positivity, L, hL, fun ℓ hℓ n hn Y hY => ?_⟩
  have hnv : nodalVolume Y = fun a => α * riemannianNodalVolume Y a := funext fun a => by
    unfold nodalVolume riemannianNodalVolume
    rw [iK (d - 1), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]
  rw [hnv, ProbabilityTheory.variance_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hBound ℓ hℓ n hn Y hY) (sq_nonneg α)

end Arxiv231209962

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_09962.main := by
  exact Arxiv231209962.lowerBound
