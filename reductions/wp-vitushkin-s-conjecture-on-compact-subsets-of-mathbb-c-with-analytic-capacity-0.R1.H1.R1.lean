import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1
import Mathlib

/-!
# Vitushkin's conjecture, finite length case: the flat case and a Calderón–Besicovitch split

Target: `OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1.H1`, i.e. compact sets `K ⊆ ℂ` of zero analytic capacity with
`μH[1] K < ⊤` (and empty interior, uncountable) have zero Favard length.

Proved unconditionally here:

1. **Sets on a line** (`favardLength_eq_zero_of_line`). If `K` is contained in a line
   `t ↦ z₀ + t e^{iα}` and has zero analytic capacity, then its arc-length preimage `T ⊆ ℝ` is
   Lebesgue-null, hence every projection of `K` is null and `favardLength K = 0`.
   Proof (a Pommerenke-type lower bound for analytic capacity on a line): if `|T| > 0`, let
   `G(z) = ∫_T dt / (ē(z - z₀) - t)` be the Cauchy transform of arc length. It is holomorphic
   off `K` (differentiation under the integral), `|Im G| ≤ π` everywhere (Poisson kernel,
   `∫_ℝ c / ((t - ξ)² + c²) dt = π`), `G → 0` and `z G(z) → e |T|` at infinity. The function
   `F = tanh(G / 16) = (e^{G/8} - 1)/(e^{G/8} + 1)` maps into the unit disc because
   `Re e^{G/8} > 0`, vanishes at infinity, and `z F(z) → e |T| / 16 ≠ 0` (from
   `tanh'(0) = 1` via a little-o estimate), contradicting zero analytic capacity.
2. **Sets of zero length** (`favardLength_eq_zero_of_hausdorff_eq_zero`): every projection is
   `1`-Lipschitz, so `μH[1] K = 0` forces all projections to be null.

Remaining hypotheses (both classical theorems; together they give the general finite-length
case through the standard route "zero capacity ⇒ purely unrectifiable ⇒ null projections"):

* `H1` (Calderón's theorem, curved case): a compact set of zero analytic capacity that is not
  contained in a line meets every rectifiable curve (Lipschitz image of `[0,1]`) in a
  `μH[1]`-null set.
* `H2` (Besicovitch projection theorem): a compact purely `1`-unrectifiable set with
  `0 < μH[1] K < ⊤` has zero Favard length.
-/

namespace OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H1_R1

open Filter MeasureTheory Set OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0
open scoped ENNReal Topology

/-- The bounded test function: `hfun w = tanh (w / 2)`. -/
private noncomputable def hfun (w : ℂ) : ℂ := (Complex.exp w - 1) / (Complex.exp w + 1)

private lemma exp_re_pos {w : ℂ} (hw : |w.im| ≤ Real.pi / 4) : 0 < (Complex.exp w).re := by
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have := abs_le.mp hw
  constructor <;> linarith [Real.pi_pos]

private lemma exp_add_one_ne {w : ℂ} (hw : |w.im| ≤ Real.pi / 4) : Complex.exp w + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
  linarith [exp_re_pos hw]

private lemma norm_hfun_le {w : ℂ} (hw : |w.im| ≤ Real.pi / 4) : ‖hfun w‖ ≤ 1 := by
  have hne := exp_add_one_ne hw
  have hre := exp_re_pos hw
  unfold hfun
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  set u := Complex.exp w
  have h1 : ‖u - 1‖ ^ 2 ≤ ‖u + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

private lemma hfun_hasDerivAt_zero : HasDerivAt hfun (1 / 2) 0 := by
  have hne : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have := ((Complex.hasDerivAt_exp 0).sub_const 1).div ((Complex.hasDerivAt_exp 0).add_const 1) hne
  simp only [Complex.exp_zero] at this
  norm_num at this
  exact this

private lemma hfun_zero : hfun 0 = 0 := by simp [hfun]

private lemma hfun_differentiableAt {w : ℂ} (hw : |w.im| ≤ Real.pi / 4) : DifferentiableAt ℂ hfun w :=
  ((Complex.differentiableAt_exp).sub_const 1).div ((Complex.differentiableAt_exp).add_const 1)
    (exp_add_one_ne hw)

/-- The Poisson kernel bound for the imaginary part of the Cauchy transform of a set of reals. -/
private lemma im_cauchy_le (T : Set ℝ) (ζ : ℂ) :
    |(∫ t in T, (ζ - (t : ℂ))⁻¹).im| ≤ Real.pi := by
  by_cases hint : IntegrableOn (fun t : ℝ => (ζ - (t : ℂ))⁻¹) T
  swap
  · rw [integral_undef hint]; simp [Real.pi_pos.le]
  have him : (∫ t in T, (ζ - (t : ℂ))⁻¹).im = ∫ t in T, ((ζ - (t : ℂ))⁻¹).im := by
    have := integral_im (𝕜 := ℂ) hint
    simpa using this.symm
  rw [him]
  have hpt : ∀ t : ℝ, |((ζ - (t : ℂ))⁻¹).im| = |ζ.im| / ((t - ζ.re) ^ 2 + ζ.im ^ 2) := by
    intro t
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [abs_div, abs_neg]
    congr 1
    · rw [abs_of_nonneg (by nlinarith)]; ring
  refine (abs_integral_le_integral_abs).trans ?_
  simp only [hpt]
  rcases eq_or_ne ζ.im 0 with h0 | h0
  · simp [h0, Real.pi_pos.le]
  set c := |ζ.im| with hc
  have hcpos : 0 < c := abs_pos.mpr h0
  have hP : ∀ t : ℝ, c / ((t - ζ.re) ^ 2 + ζ.im ^ 2) =
      (1 / c) * (1 + ((t - ζ.re) / c) ^ 2)⁻¹ := by
    intro t
    have hc2 : c ^ 2 = ζ.im ^ 2 := by rw [hc, sq_abs]
    field_simp
    rw [hc2]
    ring
  simp only [hP]
  have hint2 : Integrable (fun t : ℝ => (1 / c) * (1 + ((t - ζ.re) / c) ^ 2)⁻¹) := by
    have := ((integrable_inv_one_add_sq.comp_div hcpos.ne').comp_sub_right ζ.re).const_mul (1 / c)
    simpa using this
  refine (setIntegral_le_integral hint2 (Eventually.of_forall fun t => by positivity)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]
  have h1 : ∫ t : ℝ, (1 + ((t - ζ.re) / c) ^ 2)⁻¹ = ∫ t : ℝ, (1 + (t / c) ^ 2)⁻¹ :=
    integral_sub_right_eq_self (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) ζ.re
  rw [h1, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) c, integral_univ_inv_one_add_sq,
    abs_of_pos hcpos, smul_eq_mul]
  field_simp

private lemma norm_sub_ofReal_ge {T : Set ℝ} {R : ℝ} (hR : ∀ t ∈ T, |t| ≤ R) (ζ : ℂ) {t : ℝ} (ht : t ∈ T) :
    ‖ζ‖ - R ≤ ‖ζ - (t : ℂ)‖ := by
  have h1 := norm_sub_norm_le ζ (t : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [hR t ht]

private lemma integrableOn_of_bound {T : Set ℝ} (hTm : MeasurableSet T) (hT : volume T < ⊤) {f : ℝ → ℂ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ t ∈ T, ‖f t‖ ≤ M) : IntegrableOn f T :=
  Measure.integrableOn_of_bounded hT.ne hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem hTm hM)

private lemma cauchy_norm_le {T : Set ℝ} (hT : volume T < ⊤) {R : ℝ} (hR : ∀ t ∈ T, |t| ≤ R) {ζ : ℂ}
    (hζ : R < ‖ζ‖) :
    ‖∫ t in T, (ζ - (t : ℂ))⁻¹‖ ≤ (‖ζ‖ - R)⁻¹ * volume.real T := by
  apply norm_setIntegral_le_of_norm_le_const hT
  intro t ht
  rw [norm_inv]
  exact inv_anti₀ (by linarith) (norm_sub_ofReal_ge hR ζ ht)

private lemma cauchy_mul_sub_le {T : Set ℝ} (hTm : MeasurableSet T) (hT : volume T < ⊤) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ t ∈ T, |t| ≤ R) {ζ : ℂ} (hζ : R < ‖ζ‖) :
    ‖ζ * (∫ t in T, (ζ - (t : ℂ))⁻¹) - (volume.real T : ℂ)‖ ≤
      (R * (‖ζ‖ - R)⁻¹) * volume.real T := by
  have hpos : 0 < ‖ζ‖ - R := by linarith
  have hne : ∀ t ∈ T, ζ - (t : ℂ) ≠ 0 := fun t ht h => by
    have := norm_sub_ofReal_ge hR ζ ht
    rw [h, norm_zero] at this; linarith
  have hi1 : IntegrableOn (fun t : ℝ => ζ * (ζ - (t : ℂ))⁻¹) T :=
    integrableOn_of_bound hTm hT (by fun_prop) (M := ‖ζ‖ * (‖ζ‖ - R)⁻¹) (fun t ht => by
      rw [norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos (norm_sub_ofReal_ge hR ζ ht))
        (norm_nonneg _))
  have hi2 : IntegrableOn (fun _ : ℝ => (1 : ℂ)) T := integrableOn_const hT.ne
  have heq : ζ * (∫ t in T, (ζ - (t : ℂ))⁻¹) - (volume.real T : ℂ) =
      ∫ t in T, (ζ * (ζ - (t : ℂ))⁻¹ - 1) := by
    rw [integral_sub hi1 hi2, integral_const_mul, setIntegral_const]
    simp
  rw [heq]
  apply norm_setIntegral_le_of_norm_le_const hT
  intro t ht
  have h := hne t ht
  have : ζ * (ζ - (t : ℂ))⁻¹ - 1 = (t : ℂ) * (ζ - (t : ℂ))⁻¹ := by
    field_simp
    ring
  rw [this, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hR t ht) (inv_anti₀ hpos (norm_sub_ofReal_ge hR ζ ht)) (by positivity) hR0

private lemma tendsto_norm_sub_atTop (R : ℝ) :
    Tendsto (fun ζ : ℂ => ‖ζ‖ - R) (cocompact ℂ) atTop :=
  tendsto_atTop_add_const_right _ (-R) tendsto_norm_cocompact_atTop |>.congr (fun ζ => by ring)

private lemma cauchy_tendsto_zero {T : Set ℝ} (hT : volume T < ⊤) {R : ℝ} (hR : ∀ t ∈ T, |t| ≤ R) :
    Tendsto (fun ζ : ℂ => ∫ t in T, (ζ - (t : ℂ))⁻¹) (cocompact ℂ) (𝓝 0) := by
  have hb : Tendsto (fun ζ : ℂ => (‖ζ‖ - R)⁻¹ * volume.real T) (cocompact ℂ) (𝓝 0) := by
    simpa using ((tendsto_norm_sub_atTop R).inv_tendsto_atTop).mul_const (volume.real T)
  apply squeeze_zero_norm' _ hb
  filter_upwards [(tendsto_norm_sub_atTop R).eventually_gt_atTop 0] with ζ hζ
  exact cauchy_norm_le hT hR (by linarith)

private lemma cauchy_mul_tendsto {T : Set ℝ} (hTm : MeasurableSet T) (hT : volume T < ⊤) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ t ∈ T, |t| ≤ R) :
    Tendsto (fun ζ : ℂ => ζ * ∫ t in T, (ζ - (t : ℂ))⁻¹) (cocompact ℂ)
      (𝓝 (volume.real T : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun ζ : ℂ => (R * (‖ζ‖ - R)⁻¹) * volume.real T) (cocompact ℂ) (𝓝 0) := by
    simpa using (((tendsto_norm_sub_atTop R).inv_tendsto_atTop).const_mul R).mul_const
      (volume.real T)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [(tendsto_norm_sub_atTop R).eventually_gt_atTop 0] with ζ hζ
  exact cauchy_mul_sub_le hTm hT hR0 hR (by linarith)

private lemma cauchy_differentiableAt {T : Set ℝ} (hTc : IsCompact T) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∉ (Complex.ofReal '' T)) :
    DifferentiableAt ℂ (fun ζ : ℂ => ∫ t in T, (ζ - (t : ℂ))⁻¹) ζ₀ := by
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · subst hTe; simp
  have hTm : MeasurableSet T := hTc.isClosed.measurableSet
  have hT : volume T < ⊤ := hTc.measure_lt_top
  have hSc : IsCompact (Complex.ofReal '' T) := hTc.image Complex.continuous_ofReal
  have hδ : 0 < Metric.infDist ζ₀ (Complex.ofReal '' T) :=
    (hSc.isClosed.notMem_iff_infDist_pos (hTn.image _)).mp hζ₀
  set δ := Metric.infDist ζ₀ (Complex.ofReal '' T)
  have hfar : ∀ t ∈ T, ∀ ζ ∈ Metric.ball ζ₀ (δ / 2), δ / 2 ≤ ‖ζ - (t : ℂ)‖ := by
    intro t ht ζ hζ
    have h1 : δ ≤ dist ζ₀ (t : ℂ) := Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ht)
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    rw [dist_eq_norm] at h1
    have h2 : ‖ζ₀ - (t : ℂ)‖ ≤ ‖ζ - (t : ℂ)‖ + ‖ζ - ζ₀‖ := by
      calc ‖ζ₀ - (t : ℂ)‖ = ‖(ζ - (t : ℂ)) - (ζ - ζ₀)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hball : Metric.ball ζ₀ (δ / 2) ∈ 𝓝 ζ₀ := Metric.ball_mem_nhds _ (by linarith)
  have hmem : ζ₀ ∈ Metric.ball ζ₀ (δ / 2) := Metric.mem_ball_self (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict T)
    (F := fun ζ (t : ℝ) => (ζ - (t : ℂ))⁻¹) (F' := fun ζ (t : ℝ) => -((ζ - (t : ℂ)) ^ 2)⁻¹)
    (bound := fun _ => ((δ / 2) ^ 2)⁻¹) (x₀ := ζ₀) hball
    (Eventually.of_forall fun ζ => (by fun_prop : Measurable fun t : ℝ => (ζ - (t : ℂ))⁻¹).aestronglyMeasurable)
    (integrableOn_of_bound hTm hT (by fun_prop) (M := (δ / 2)⁻¹) (fun t ht => by
      rw [norm_inv]; exact inv_anti₀ (by linarith) (hfar t ht ζ₀ hmem)))
    ((by fun_prop : Measurable fun t : ℝ => -((ζ₀ - (t : ℂ)) ^ 2)⁻¹).aestronglyMeasurable)
    (ae_restrict_of_forall_mem hTm fun t ht ζ hζ => by
      rw [norm_neg, norm_inv, norm_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (hfar t ht ζ hζ) 2))
    (integrableOn_const (C := ((δ / 2) ^ 2)⁻¹) hT.ne)
    (ae_restrict_of_forall_mem hTm fun t ht ζ hζ => by
      have hne : ζ - (t : ℂ) ≠ 0 := fun h => by
        have := hfar t ht ζ hζ; rw [h, norm_zero] at this; linarith
      have := ((hasDerivAt_id ζ).sub_const (t : ℂ)).inv hne
      rw [show -(1 : ℂ) / (id ζ - (t : ℂ)) ^ 2 = -((ζ - (t : ℂ)) ^ 2)⁻¹ by simp [div_eq_mul_inv]] at this
      exact this)
  exact key.2.differentiableAt

private lemma projection_eq (θ : ℝ) (z : ℂ) :
    projection θ z = (z * Complex.exp (-(θ * Complex.I))).re := by
  have h : Complex.exp (-(θ * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h, projection]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma projection_lipschitz (θ : ℝ) : LipschitzWith 1 (projection θ) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [projection_eq, projection_eq, Real.dist_eq, ← Complex.sub_re, ← sub_mul, NNReal.coe_one,
    one_mul, dist_eq_norm]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_exp]
  simp

private lemma favardLength_eq_zero_of {K : Set ℂ}
    (h : ∀ θ : ℝ, μH[1] (projection θ '' K) = 0) : favardLength K = 0 := by
  have h' : ∀ θ : ℝ, volume (projection θ '' K) = 0 := fun θ => by
    rw [← hausdorffMeasure_real]; exact h θ
  simp [favardLength, h']

/-- Zero length forces zero Favard length: projections are `1`-Lipschitz. -/
private lemma favardLength_eq_zero_of_hausdorff_eq_zero {K : Set ℂ} (h : μH[1] K = 0) :
    favardLength K = 0 := by
  apply favardLength_eq_zero_of
  intro θ
  have := (projection_lipschitz θ).hausdorffMeasure_image_le (d := 1) zero_le_one K
  rw [h, mul_zero] at this
  exact le_antisymm this (zero_le)

private lemma tendsto_affine_cocompact (z₀ c : ℂ) (hc : ‖c‖ = 1) :
    Tendsto (fun z : ℂ => (z - z₀) * c) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff,
    comap_norm_atTop, Metric.cobounded_eq_cocompact]
  have h : (norm ∘ fun z : ℂ => (z - z₀) * c) = fun z => ‖z - z₀‖ := by
    funext z; simp [hc]
  rw [h]
  refine tendsto_atTop_mono (fun z => ?_) (tendsto_norm_sub_atTop ‖z₀‖)
  exact norm_sub_norm_le z z₀

/-- A compact subset of a line with zero analytic capacity has zero length along the line.
The test function is `tanh (G / 16)` for the Cauchy transform `G` of the arc-length measure:
`Im G` is a Poisson integral, so `|Im G| ≤ π`, and `z G(z) → e · length`. -/
private lemma line_null {K : Set ℂ} (hKc : IsCompact K) (hcap : ZeroAnalyticCapacity K)
    (z₀ e : ℂ) (he : ‖e‖ = 1) :
    volume ((fun t : ℝ => z₀ + t * e) ⁻¹' K) = 0 := by
  set φ : ℝ → ℂ := fun t => z₀ + t * e with hφ
  set T := φ ⁻¹' K with hTdef
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
  have hTclosed : IsClosed T := hKc.isClosed.preimage (by fun_prop)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  set R := max 0 (M + ‖z₀‖) with hRdef
  have hR0 : 0 ≤ R := le_max_left _ _
  have hR : ∀ t ∈ T, |t| ≤ R := by
    intro t ht
    have h1 : ‖φ t‖ ≤ M := hM _ ht
    have h2 : |t| = ‖φ t - z₀‖ := by
      simp only [hφ, add_sub_cancel_left, norm_mul, he, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have h3 : ‖φ t - z₀‖ ≤ ‖φ t‖ + ‖z₀‖ := norm_sub_le _ _
    have h4 : M + ‖z₀‖ ≤ R := le_max_right _ _
    linarith
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded hTclosed ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun t ht => ?_⟩
    rw [Real.norm_eq_abs]; exact hR t ht
  have hTm : MeasurableSet T := hTclosed.measurableSet
  have hTfin : volume T < ⊤ := hTc.measure_lt_top
  by_contra hV
  have hVpos : 0 < volume.real T := ENNReal.toReal_pos hV hTfin.ne
  set eb : ℂ := e⁻¹ with hebdef
  have heb : ‖eb‖ = 1 := by rw [hebdef, norm_inv, he, inv_one]
  set ψ : ℂ → ℂ := fun z => (z - z₀) * eb with hψdef
  set G : ℂ → ℂ := fun z => ∫ t in T, (ψ z - (t : ℂ))⁻¹ with hGdef
  set F : ℂ → ℂ := fun z => hfun (G z / 8) with hFdef
  have hGim : ∀ z, |(G z / 8).im| ≤ Real.pi / 4 := by
    intro z
    have h1 := im_cauchy_le T (ψ z)
    have h2 : (G z / 8).im = (G z).im / 8 := by simp
    rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have : |(G z).im| ≤ Real.pi := h1
    linarith [Real.pi_pos]
  have hψK : ∀ z ∉ K, ψ z ∉ Complex.ofReal '' T := by
    rintro z hz ⟨t, ht, hteq⟩
    apply hz
    have : z = φ t := by
      simp only [hφ]
      rw [hteq]
      simp only [hψdef, hebdef]
      field_simp
      ring
    rw [this]; exact ht
  have hψd : Differentiable ℂ ψ := by fun_prop
  have hFan : AnalyticOnNhd ℂ F Kᶜ := by
    apply DifferentiableOn.analyticOnNhd _ hKc.isClosed.isOpen_compl
    intro z hz
    have h1 : DifferentiableAt ℂ G z :=
      (cauchy_differentiableAt hTc (hψK z hz)).comp z (hψd z)
    exact ((hfun_differentiableAt (hGim z)).comp z (h1.div_const 8)).differentiableWithinAt
  have hFb : ∀ z ∉ K, ‖F z‖ ≤ 1 := fun z _ => norm_hfun_le (hGim z)
  have hψt : Tendsto ψ (cocompact ℂ) (cocompact ℂ) := tendsto_affine_cocompact z₀ eb heb
  have hG0 : Tendsto G (cocompact ℂ) (𝓝 0) := (cauchy_tendsto_zero hTfin hR).comp hψt
  have hk : Tendsto (fun z => G z / 8) (cocompact ℂ) (𝓝 0) := by
    simpa using hG0.div_const 8
  have hF0 : Tendsto F (cocompact ℂ) (𝓝 0) := by
    have := hfun_hasDerivAt_zero.continuousAt.tendsto.comp hk
    rw [hfun_zero] at this
    exact this
  have hzG : Tendsto (fun z => z * G z) (cocompact ℂ) (𝓝 (e * (volume.real T : ℂ))) := by
    have h1 := (cauchy_mul_tendsto hTm hTfin hR0 hR).comp hψt
    have h2 := (hG0.const_mul z₀).add (h1.const_mul e)
    rw [mul_zero, zero_add] at h2
    refine h2.congr' (Eventually.of_forall fun z => ?_)
    have hez : e * ψ z = z - z₀ := by
      simp only [hψdef, hebdef]; field_simp
    simp only [Function.comp_apply]
    change z₀ * G z + e * (ψ z * G z) = z * G z
    linear_combination (G z) * hez
  have hlim : Tendsto (fun z => z * F z) (cocompact ℂ) (𝓝 (e * (volume.real T : ℂ) / 16)) := by
    have hd := hfun_hasDerivAt_zero
    rw [hasDerivAt_iff_isLittleO] at hd
    have ho := hd.comp_tendsto hk
    have ho2 := (Asymptotics.isBigO_refl (fun z : ℂ => z) (cocompact ℂ)).mul_isLittleO ho
    have hzk : Tendsto (fun z => z * (G z / 8 - 0)) (cocompact ℂ)
        (𝓝 (e * (volume.real T : ℂ) / 8)) := by
      refine (hzG.div_const 8).congr' (Eventually.of_forall fun z => ?_)
      simp only [sub_zero]; ring
    have h3 := (Asymptotics.isLittleO_one_iff ℂ).mp (ho2.trans_isBigO (hzk.isBigO_one ℂ))
    have h4 := h3.add (hzk.const_mul (1 / 2 : ℂ))
    rw [zero_add] at h4
    refine (h4.congr' (Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
    · simp only [Function.comp_apply, hfun_zero, sub_zero, smul_eq_mul, hFdef]
      ring
    · congr 1; ring
  have huniq := tendsto_nhds_unique (hcap F hFan hFb hF0) hlim
  have hne : e * (volume.real T : ℂ) / 16 ≠ 0 :=
    div_ne_zero (mul_ne_zero he0 (Complex.ofReal_ne_zero.mpr hVpos.ne')) (by norm_num)
  exact hne huniq.symm

/-- Vitushkin's implication for compact subsets of a line. -/
private lemma favardLength_eq_zero_of_line {K : Set ℂ} (hKc : IsCompact K)
    (hcap : ZeroAnalyticCapacity K) (z₀ : ℂ) (α : ℝ)
    (hK : K ⊆ Set.range (fun t : ℝ => z₀ + t * Complex.exp (α * Complex.I))) :
    favardLength K = 0 := by
  set e := Complex.exp (α * Complex.I) with hedef
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hT := line_null hKc hcap z₀ e he
  apply favardLength_eq_zero_of
  intro θ
  set φ : ℝ → ℂ := fun t => z₀ + t * e with hφ
  have hsub : projection θ '' K ⊆ (projection θ ∘ φ) '' (φ ⁻¹' K) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := hK hz
    exact ⟨t, hz, rfl⟩
  have hφl : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun s t => by
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul]
    simp only [hφ, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, he, mul_one]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlip : LipschitzWith 1 (projection θ ∘ φ) := by
    simpa using (projection_lipschitz θ).comp hφl
  have := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one (φ ⁻¹' K)
  rw [hausdorffMeasure_real, hT, mul_zero] at this
  rw [hausdorffMeasure_real]
  exact measure_mono_null hsub (le_antisymm this zero_le)

/-- Calderón's theorem away from the flat case: zero analytic capacity forces pure
unrectifiability for compact sets not contained in a line. -/
def H1 : Prop :=
  ∀ K : Set ℂ, IsCompact K → ZeroAnalyticCapacity K → μH[1] K < ⊤ →
    (¬ ∃ (z₀ : ℂ) (α : ℝ),
      K ⊆ Set.range (fun t : ℝ => z₀ + (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) →
    ∀ (C : NNReal) (γ : ℝ → ℂ), LipschitzWith C γ → μH[1] (K ∩ γ '' Set.Icc 0 1) = 0

/-- Besicovitch's projection theorem for compact purely unrectifiable sets of positive finite
length. -/
def H2 : Prop :=
  ∀ K : Set ℂ, IsCompact K → 0 < μH[1] K → μH[1] K < ⊤ →
    (∀ (C : NNReal) (γ : ℝ → ℂ), LipschitzWith C γ → μH[1] (K ∩ γ '' Set.Icc 0 1) = 0) →
    favardLength K = 0

theorem main : H1 → H2 → OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1.H1 := by
  intro h1 h2 K hKc hcap _ _ _ hfin
  by_cases hline : ∃ (z₀ : ℂ) (α : ℝ),
      K ⊆ Set.range (fun t : ℝ => z₀ + (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
  · obtain ⟨z₀, α, hK⟩ := hline
    exact favardLength_eq_zero_of_line hKc hcap z₀ α hK
  rcases eq_or_ne (μH[1] K) 0 with h0 | h0
  · exact favardLength_eq_zero_of_hausdorff_eq_zero h0
  · exact h2 K hKc (pos_iff_ne_zero.mpr h0) hfin (h1 K hKc hcap hfin hline)

end OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H1_R1
