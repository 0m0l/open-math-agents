import OMAStatements.S_mo_190581

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

/-! On two disjoint circles, rescale the lengths by \(2+t\) and \(2-t\).
The total length is constant, and the larger component diameter determines \(t\). -/

open OMA.S_mo_190581
open Bundle Manifold Bornology Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology InnerProductSpace

noncomputable section

namespace OMA.P_mo_190581

private abbrev V₁ := Model 1
private abbrev I₁ : ModelWithCorners ℝ V₁ V₁ := 𝓡 1
private abbrev Iℂ : ModelWithCorners ℝ ℂ ℂ := 𝓘(ℝ, ℂ)

private abbrev TwoCircles := Circle ⊕ Circle

private theorem scalar_one (g : ChartMetric 1) (x : V₁) : scalar g x = 0 := by
  simp [scalar, ricci, curvature]

section Pullback

variable {X : Type} [TopologicalSpace X] [ChartedSpace V₁ X] [IsManifold I₁ ∞ X]

private def pullForm (A : V₁ →L[ℝ] ℂ) : V₁ →L[ℝ] V₁ →L[ℝ] ℝ :=
  ((innerSL ℝ (E := ℂ)).precompL V₁ A).comp A

private def inducedForm (f : X → ℂ) (x : X) : TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x →L[ℝ] ℝ :=
  pullForm (mfderiv I₁ Iℂ f x)

omit [IsManifold I₁ ∞ X] in
private lemma inducedForm_apply (f : X → ℂ) (x : X) (v w : TangentSpace I₁ x) :
    inducedForm f x v w = ⟪mfderiv I₁ Iℂ f x v, mfderiv I₁ Iℂ f x w⟫_ℝ := by
  let A : V₁ →L[ℝ] ℂ := mfderiv I₁ Iℂ f x
  change pullForm A v w = inner ℝ (A v) (A w)
  exact real_inner_comm (A v) (A w)

/- In the tangent trivialization, the induced form is the Euclidean inner product
of the two coordinate derivatives. The bilinear coordinate calculation is adapted from
`pullback_metric_exists` in
`Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.H1.lean`. -/
set_option synthInstance.maxHeartbeats 100000 in
private lemma inducedForm_smooth {f : X → ℂ} (hf : ContMDiff I₁ Iℂ ∞ f) :
    ContMDiff I₁ ((I₁).prod 𝓘(ℝ, V₁ →L[ℝ] V₁ →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (V₁ →L[ℝ] V₁ →L[ℝ] ℝ) x (inducedForm f x)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  let A : X → V₁ →L[ℝ] ℂ := inTangentCoordinates I₁ Iℂ id f (mfderiv I₁ Iℂ f) p
  have hA : ContMDiffAt I₁ 𝓘(ℝ, V₁ →L[ℝ] ℂ) ∞ A p :=
    (hf p).mfderiv_const (by simp)
  let B : (V₁ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] V₁ →L[ℝ] ℝ := (innerSL ℝ (E := ℂ)).precompL V₁
  have hB : ContMDiffAt I₁ 𝓘(ℝ, ℂ →L[ℝ] V₁ →L[ℝ] ℝ) ∞ (fun x ↦ B (A x)) p :=
    by
      have h : ContMDiff 𝓘(ℝ, V₁ →L[ℝ] ℂ) 𝓘(ℝ, ℂ →L[ℝ] V₁ →L[ℝ] ℝ) ∞ B :=
        ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := V₁ →L[ℝ] ℂ) (F := ℂ →L[ℝ] V₁ →L[ℝ] ℝ) B
      exact (h (A p)).comp p hA
  apply (hB.clm_comp hA).congr_of_eventuallyEq
  filter_upwards [(chartAt V₁ p).open_source.mem_nhds (mem_chart_source V₁ p)] with x hx
  have hbase : x ∈ (trivializationAt V₁ (TangentSpace I₁) p).baseSet := by simpa using hx
  ext v w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hbase hbase
    (show x ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) p).baseSet from by simp)]
  let e := trivializationAt V₁ (TangentSpace I₁) p
  have hv := Bundle.Trivialization.symmL_apply (R := ℝ) e hbase v
  have hw := Bundle.Trivialization.symmL_apply (R := ℝ) e hbase w
  simp only [A, B, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompL_apply,
    TangentBundle.continuousLinearMapAt_model_space, inducedForm_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  change inner ℝ (mfderiv I₁ Iℂ f x (e.symm x v)) (mfderiv I₁ Iℂ f x (e.symm x w)) =
    inner ℝ (mfderiv I₁ Iℂ f x (e.symmL ℝ x w)) (mfderiv I₁ Iℂ f x (e.symmL ℝ x v))
  rw [hv, hw, real_inner_comm]

private def inducedMetric (f : X → ℂ) (hf : ContMDiff I₁ Iℂ ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I₁ Iℂ f x)) : SmoothMetric 1 X where
  inner := inducedForm f
  symm x v w := by rw [inducedForm_apply, inducedForm_apply, real_inner_comm]
  pos x v hv := by
    rw [inducedForm_apply]
    exact real_inner_self_pos.mpr (fun h ↦ hv (hinj x (h.trans (map_zero _).symm)))
  isVonNBounded x := by
    let A : V₁ →L[ℝ] ℂ := mfderiv I₁ Iℂ f x
    have hAi : Function.Injective (A : V₁ → ℂ) := hinj x
    obtain ⟨K, hK, hA⟩ := (LinearMap.injective_iff_antilipschitz A.toLinearMap).mp hAi
    change IsVonNBounded ℝ {v : V₁ | inducedForm f x v v < 1}
    apply (NormedSpace.isVonNBounded_ball ℝ V₁ (K : ℝ)).subset
    intro v hv
    rw [Metric.mem_ball, dist_zero_right]
    have hv' : ⟪A v, A v⟫_ℝ < 1 := hv
    have : ‖A v‖ < 1 := by
      rw [norm_eq_sqrt_real_inner, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (real_inner_self_nonneg) hv'
    exact (A.bound_of_antilipschitz hA v).trans_lt
      (by simpa using mul_lt_mul_of_pos_left this (show 0 < (K : ℝ) from hK))
  contMDiff := inducedForm_smooth hf

end Pullback

private def circleInclusion (x : Circle) : ℂ := x

private lemma circle_coe_smooth : ContMDiff I₁ Iℂ ∞ circleInclusion := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere (n := 1) (E := ℂ)

private lemma circle_coe_injective (x : Circle) :
    Function.Injective (mfderiv I₁ Iℂ circleInclusion x) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  intro v w h
  apply injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) x
  exact congrArg (NormedSpace.fromTangentSpace (circleInclusion x)) h

private def circleMetric : SmoothMetric 1 Circle :=
  inducedMetric circleInclusion circle_coe_smooth circle_coe_injective


private abbrev inLeft : Circle → TwoCircles := Sum.inl
private abbrev inRight : Circle → TwoCircles := Sum.inr

private lemma inLeft_smooth : ContMDiff I₁ I₁ ∞ inLeft := ContMDiff.inl
private lemma inRight_smooth : ContMDiff I₁ I₁ ∞ inRight := ContMDiff.inr

section SumDeriv

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J' : ModelWithCorners ℝ F H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
    {f g : Circle → Y} (hf : ContMDiff I₁ J' ∞ f) (hg : ContMDiff I₁ J' ∞ g)

include hf hg

private lemma sum_deriv_left (x : Circle) :
    mfderiv I₁ J' (Sum.elim f g) (inLeft x) = mfderiv I₁ J' f x := by
  have h := mfderiv_comp (I := I₁) (I' := I₁) (I'' := J') x (((hf.sumElim hg) (inLeft x)).mdifferentiableAt (by simp))
    ((inLeft_smooth x).mdifferentiableAt (by simp))
  erw [mfderiv_sumInl (I := I₁) (q := x) (M' := Circle) (p := inLeft x), ContinuousLinearMap.comp_id] at h
  exact h.symm

private lemma sum_deriv_right (x : Circle) :
    mfderiv I₁ J' (Sum.elim f g) (inRight x) = mfderiv I₁ J' g x := by
  have h := mfderiv_comp (I := I₁) (I' := I₁) (I'' := J') x (((hf.sumElim hg) (inRight x)).mdifferentiableAt (by simp))
    ((inRight_smooth x).mdifferentiableAt (by simp))
  erw [mfderiv_sumInr (I := I₁) (q' := x) (M := Circle), ContinuousLinearMap.comp_id] at h
  exact h.symm

end SumDeriv

open scoped NNReal

private def scaledInclusion (a : ℝ≥0) (x : Circle) : ℂ :=
  (a : ℝ) • circleInclusion x

private lemma scaled_smooth (a : ℝ≥0) : ContMDiff I₁ Iℂ ∞ (scaledInclusion a) := by
  let L : ℂ →L[ℝ] ℂ := (a : ℝ) • ContinuousLinearMap.id ℝ ℂ
  change ContMDiff I₁ Iℂ ∞ (L ∘ circleInclusion)
  exact L.contMDiff.comp circle_coe_smooth

private lemma scaled_deriv (a : ℝ≥0) (x : Circle) :
    mfderiv I₁ Iℂ (scaledInclusion a) x = (a : ℝ) • mfderiv I₁ Iℂ circleInclusion x := by
  let L : ℂ →L[ℝ] ℂ := (a : ℝ) • ContinuousLinearMap.id ℝ ℂ
  change mfderiv I₁ Iℂ (L ∘ circleInclusion) x = _
  rw [mfderiv_comp x (((L.contMDiff (n := ∞)) _).mdifferentiableAt (by simp))
    ((circle_coe_smooth x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  ext v
  rfl

private def twoInclusion (a b : ℝ≥0) : TwoCircles → ℂ :=
  Sum.elim (scaledInclusion a) (scaledInclusion b)

private lemma two_smooth (a b : ℝ≥0) : ContMDiff I₁ Iℂ ∞ (twoInclusion a b) :=
  (scaled_smooth a).sumElim (scaled_smooth b)

private lemma two_deriv_left (a b : ℝ≥0) (x : Circle) :
    mfderiv I₁ Iℂ (twoInclusion a b) (inLeft x) =
      (a : ℝ) • mfderiv I₁ Iℂ circleInclusion x := by
  rw [twoInclusion, sum_deriv_left (scaled_smooth a) (scaled_smooth b), scaled_deriv]

private lemma two_deriv_right (a b : ℝ≥0) (x : Circle) :
    mfderiv I₁ Iℂ (twoInclusion a b) (inRight x) =
      (b : ℝ) • mfderiv I₁ Iℂ circleInclusion x := by
  rw [twoInclusion, sum_deriv_right (scaled_smooth a) (scaled_smooth b), scaled_deriv]

private lemma two_deriv_injective {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p : TwoCircles) :
    Function.Injective (mfderiv I₁ Iℂ (twoInclusion a b) p) := by
  cases p with
  | inl x =>
    rw [two_deriv_left a b x]
    intro v w h
    exact circle_coe_injective x (smul_right_injective ℂ (by exact_mod_cast ha)
      (show (a : ℝ) • _ = (a : ℝ) • _ from h))
  | inr x =>
    rw [two_deriv_right a b x]
    intro v w h
    exact circle_coe_injective x (smul_right_injective ℂ (by exact_mod_cast hb)
      (show (b : ℝ) • _ = (b : ℝ) • _ from h))

private def doubleMetric {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) : SmoothMetric 1 TwoCircles :=
  inducedMetric (twoInclusion a b) (two_smooth a b) (two_deriv_injective ha hb)

private lemma double_inner_left {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p : Circle)
    (v w : TangentSpace I₁ (inLeft p)) :
    (doubleMetric ha hb).inner (inLeft p) v w = (a : ℝ)^2 * circleMetric.inner p v w := by
  change inducedForm (twoInclusion a b) (inLeft p) v w = (a : ℝ)^2 * inducedForm circleInclusion p v w
  erw [inducedForm_apply, inducedForm_apply, two_deriv_left]
  let D : V₁ →L[ℝ] ℂ := mfderiv I₁ Iℂ circleInclusion p
  let v₀ : V₁ := v
  let w₀ : V₁ := w
  change inner ℝ ((a : ℝ) • D v₀) ((a : ℝ) • D w₀) =
    (a : ℝ)^2 * inner ℝ (D v₀) (D w₀)
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private lemma double_inner_right {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p : Circle)
    (v w : TangentSpace I₁ (inRight p)) :
    (doubleMetric ha hb).inner (inRight p) v w = (b : ℝ)^2 * circleMetric.inner p v w := by
  change inducedForm (twoInclusion a b) (inRight p) v w = (b : ℝ)^2 * inducedForm circleInclusion p v w
  erw [inducedForm_apply, inducedForm_apply, two_deriv_right]
  let D : V₁ →L[ℝ] ℂ := mfderiv I₁ Iℂ circleInclusion p
  let v₀ : V₁ := v
  let w₀ : V₁ := w
  change inner ℝ ((b : ℝ) • D v₀) ((b : ℝ) • D w₀) =
    (b : ℝ)^2 * inner ℝ (D v₀) (D w₀)
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private def leftScale (t : Time) : ℝ≥0 :=
  ⟨2 + (t : ℝ), by linarith [t.property.1]⟩

private def rightScale (t : Time) : ℝ≥0 :=
  ⟨2 - (t : ℝ), by linarith [t.property.2]⟩

private lemma leftScale_pos (t : Time) : 0 < leftScale t := by
  change 0 < (2 : ℝ) + (t : ℝ)
  linarith [t.property.1]

private lemma rightScale_pos (t : Time) : 0 < rightScale t := by
  change 0 < (2 : ℝ) - (t : ℝ)
  linarith [t.property.2]

private def family (t : Time) : SmoothMetric 1 TwoCircles :=
  doubleMetric (leftScale_pos t).ne' (rightScale_pos t).ne'

private lemma family_conformal (s t : Time) :
    ∃ u : TwoCircles → ℝ, ContMDiff I₁ 𝓘(ℝ, ℝ) ∞ u ∧ ∀ p, 0 < u p ∧ ∀ v w,
      (family t).inner p v w = u p * (family s).inner p v w := by
  let a := (leftScale t : ℝ)^2 / (leftScale s : ℝ)^2
  let b := (rightScale t : ℝ)^2 / (rightScale s : ℝ)^2
  refine ⟨Sum.elim (fun _ ↦ a) (fun _ ↦ b), contMDiff_const.sumElim contMDiff_const, ?_⟩
  rintro (p | p)
  · have hs : 0 < (leftScale s : ℝ) := leftScale_pos s
    have ht : 0 < (leftScale t : ℝ) := leftScale_pos t
    refine ⟨by change 0 < a; dsimp [a]; positivity, fun v w ↦ ?_⟩
    simp only [family, double_inner_left, Sum.elim_inl, a]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
  · have hs : 0 < (rightScale s : ℝ) := rightScale_pos s
    have ht : 0 < (rightScale t : ℝ) := rightScale_pos t
    refine ⟨by change 0 < b; dsimp [b]; positivity, fun v w ↦ ?_⟩
    simp only [family, double_inner_right, Sum.elim_inr, b]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]


section Distances

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V₁ X] [ChartedSpace V₁ Y] [IsManifold I₁ ∞ X] [IsManifold I₁ ∞ Y]

private abbrev metricBundle (g : SmoothMetric 1 X) : RiemannianBundle (TangentSpace I₁ (M := X)) :=
  ⟨g.toRiemannianMetric⟩

private def metricSpeed (g : SmoothMetric 1 X) (x : X) (v : TangentSpace I₁ x) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (g.inner x v v))

private lemma enorm_eq_speed (g : SmoothMetric 1 X) (x : X) (v : TangentSpace I₁ x) :
    letI := metricBundle g
    ‖v‖ₑ = metricSpeed g x v := by
  let bg : RiemannianBundle (TangentSpace I₁ (M := _)) := metricBundle g
  change ‖v‖ₑ = _
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

private lemma speed_zero (g : SmoothMetric 1 X) (x : X) : metricSpeed g x 0 = 0 := by
  simp [metricSpeed]

private abbrev metricDistance (g : SmoothMetric 1 X) (x y : X) : ℝ≥0∞ :=
  letI := metricBundle g
  riemannianEDist I₁ x y

private abbrev metricEMetric [T3Space X] (g : SmoothMetric 1 X) : EMetricSpace X :=
  letI := metricBundle g
  letI : IsContinuousRiemannianBundle V₁ (TangentSpace I₁ (M := X)) :=
    ⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩
  EMetricSpace.ofRiemannianMetric I₁ X

/-- A differential bound between the two metrics bounds the lengths of all smooth paths. -/
private lemma metricDistance_le (g : SmoothMetric 1 X) (h : SmoothMetric 1 Y)
    {f : X → Y} (hf : ContMDiff I₁ I₁ ∞ f) {K : ℝ≥0∞} (hK : K ≠ 0) (hKfin : K ≠ ⊤)
    (hD : ∀ x v, metricSpeed h (f x) (mfderiv I₁ I₁ f x v) ≤ K * metricSpeed g x v)
    (x y : X) : metricDistance h (f x) (f y) ≤ K * metricDistance g x y := by
  let bg : RiemannianBundle (TangentSpace I₁ (M := _)) := metricBundle g
  let bh : RiemannianBundle (TangentSpace I₁ (M := _)) := metricBundle h
  change riemannianEDist I₁ (f x) (f y) ≤ K * riemannianEDist I₁ x y
  conv_rhs => rw [riemannianEDist]
  rw [ENNReal.mul_iInf_of_ne hK hKfin, le_iInf_iff]
  intro γ
  rw [ENNReal.mul_iInf_of_ne hK hKfin, le_iInf_iff]
  intro hγ
  let δ := γ.map hf.continuous
  have hδ : ContMDiff (𝓡∂ 1) I₁ 1 δ := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hγ
  calc
    riemannianEDist I₁ (f x) (f y) ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) I₁ δ t 1‖ₑ := by
      rw [riemannianEDist]
      exact biInf_le _ hδ
    _ ≤ K * ∫⁻ t, ‖mfderiv (𝓡∂ 1) I₁ γ t 1‖ₑ := by
      rw [← lintegral_const_mul' _ _ hKfin]
      apply lintegral_mono
      intro t
      change ‖mfderiv (𝓡∂ 1) I₁ (f ∘ γ) t 1‖ₑ ≤ _
      rw [mfderiv_comp t ((hf (γ t)).mdifferentiableAt (by simp))
        ((hγ t).mdifferentiableAt one_ne_zero)]
      change ‖mfderiv I₁ I₁ f (γ t) (mfderiv (𝓡∂ 1) I₁ γ t 1)‖ₑ ≤
        K * ‖mfderiv (𝓡∂ 1) I₁ γ t 1‖ₑ
      rw [enorm_eq_speed h, enorm_eq_speed g]
      exact hD _ _

private lemma isometry_of_preservesMetric (g : SmoothMetric 1 X) (h : SmoothMetric 1 Y)
    (e : X ≃ₜ Y) (he : ContMDiff I₁ I₁ ∞ e) (hei : ContMDiff I₁ I₁ ∞ e.symm)
    (hh : ∀ x v w, g.inner x v w = h.inner (e x) (mfderiv I₁ I₁ e x v) (mfderiv I₁ I₁ e x w))
    (x y : X) : metricDistance h (e x) (e y) = metricDistance g x y := by
  refine le_antisymm ?_ ?_
  · have hs : ∀ x v, metricSpeed h (e x) (mfderiv I₁ I₁ e x v) ≤ 1 * metricSpeed g x v := by
      intro x v
      rw [one_mul]
      exact (congrArg (fun u ↦ ENNReal.ofReal (Real.sqrt u)) (hh x v v)).symm.le
    simpa only [one_mul] using metricDistance_le g h he one_ne_zero ENNReal.one_ne_top hs x y
  · have hs : ∀ p v, metricSpeed g (e.symm p) (mfderiv I₁ I₁ e.symm p v) ≤ 1 * metricSpeed h p v := by
      intro p v
      have hcomp : (mfderiv I₁ I₁ e (e.symm p)) (mfderiv I₁ I₁ e.symm p v) = v := by
        have h := mfderiv_comp_apply p ((he (e.symm p)).mdifferentiableAt (by simp))
          ((hei p).mdifferentiableAt (by simp)) v
        have heq : (e : X → Y) ∘ (e.symm : Y → X) = id := funext e.apply_symm_apply
        rw [heq, mfderiv_id] at h
        exact h.symm
      rw [one_mul, metricSpeed, metricSpeed,
        hh (e.symm p) (mfderiv I₁ I₁ e.symm p v) (mfderiv I₁ I₁ e.symm p v),
        hcomp, e.apply_symm_apply]
    simpa using metricDistance_le h g hei one_ne_zero ENNReal.one_ne_top hs (e x) (e y)

end Distances

private lemma speed_left {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p : Circle)
    (v : TangentSpace I₁ (inLeft p)) :
    metricSpeed (doubleMetric ha hb) (inLeft p) v = a * metricSpeed circleMetric p v := by
  unfold metricSpeed
  rw [double_inner_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq a.coe_nonneg,
    ENNReal.ofReal_mul a.coe_nonneg, ENNReal.coe_nnreal_eq]

private lemma speed_right {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p : Circle)
    (v : TangentSpace I₁ (inRight p)) :
    metricSpeed (doubleMetric ha hb) (inRight p) v = b * metricSpeed circleMetric p v := by
  unfold metricSpeed
  rw [double_inner_right, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq b.coe_nonneg,
    ENNReal.ofReal_mul b.coe_nonneg, ENNReal.coe_nnreal_eq]

private def retractLeft : TwoCircles → Circle := Sum.elim id (fun _ ↦ 1)
private def retractRight : TwoCircles → Circle := Sum.elim (fun _ ↦ 1) id

private lemma retractLeft_smooth : ContMDiff I₁ I₁ ∞ retractLeft :=
  contMDiff_id.sumElim contMDiff_const

private lemma retractRight_smooth : ContMDiff I₁ I₁ ∞ retractRight :=
  contMDiff_const.sumElim contMDiff_id

private lemma distance_left {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p q : Circle) :
    metricDistance (doubleMetric ha hb) (inLeft p) (inLeft q) =
      a * metricDistance circleMetric p q := by
  have ha' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  refine le_antisymm (metricDistance_le circleMetric (doubleMetric ha hb) inLeft_smooth
    ha' ENNReal.coe_ne_top (fun x v ↦ ?_) p q) ?_
  · rw [mfderiv_sumInl (I := I₁) (q := x) (p := inLeft x)]
    exact (speed_left ha hb x v).le
  have hD : ∀ x v, metricSpeed circleMetric (retractLeft x) (mfderiv I₁ I₁ retractLeft x v) ≤
      (a : ℝ≥0∞)⁻¹ * metricSpeed (doubleMetric ha hb) x v := by
    rintro (x | x) v
    · have he := sum_deriv_left (J' := I₁) (f := id) (g := fun _ ↦ (1 : Circle))
        contMDiff_id contMDiff_const x
      change metricSpeed circleMetric x (mfderiv I₁ I₁ retractLeft (inLeft x) v) ≤ _
      rw [retractLeft, he, mfderiv_id]
      change metricSpeed circleMetric x v ≤ _
      rw [speed_left, ← mul_assoc, ENNReal.inv_mul_cancel ha' ENNReal.coe_ne_top, one_mul]
    · have he := sum_deriv_right (J' := I₁) (f := id) (g := fun _ ↦ (1 : Circle))
        contMDiff_id contMDiff_const x
      change metricSpeed circleMetric 1 (mfderiv I₁ I₁ retractLeft (inRight x) v) ≤ _
      rw [retractLeft, he, mfderiv_const]
      change metricSpeed circleMetric 1 0 ≤ _
      rw [speed_zero]
      exact bot_le
  have hr := metricDistance_le (doubleMetric ha hb) circleMetric retractLeft_smooth
    (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (ENNReal.inv_ne_top.mpr ha') hD
    (inLeft p) (inLeft q)
  change metricDistance circleMetric p q ≤ _ at hr
  calc
    (a : ℝ≥0∞) * metricDistance circleMetric p q ≤
        a * ((a : ℝ≥0∞)⁻¹ * metricDistance (doubleMetric ha hb) (inLeft p) (inLeft q)) :=
      mul_le_mul_right hr _
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel ha' ENNReal.coe_ne_top, one_mul]

private lemma distance_right {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (p q : Circle) :
    metricDistance (doubleMetric ha hb) (inRight p) (inRight q) =
      b * metricDistance circleMetric p q := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  refine le_antisymm (metricDistance_le circleMetric (doubleMetric ha hb) inRight_smooth
    hb' ENNReal.coe_ne_top (fun x v ↦ ?_) p q) ?_
  · rw [mfderiv_sumInr (I := I₁) (q' := x)]
    exact (speed_right ha hb x v).le
  have hD : ∀ x v, metricSpeed circleMetric (retractRight x) (mfderiv I₁ I₁ retractRight x v) ≤
      (b : ℝ≥0∞)⁻¹ * metricSpeed (doubleMetric ha hb) x v := by
    rintro (x | x) v
    · have he := sum_deriv_left (J' := I₁) (f := fun _ ↦ (1 : Circle)) (g := id)
        contMDiff_const contMDiff_id x
      change metricSpeed circleMetric 1 (mfderiv I₁ I₁ retractRight (inLeft x) v) ≤ _
      rw [retractRight, he, mfderiv_const]
      change metricSpeed circleMetric 1 0 ≤ _
      rw [speed_zero]
      exact bot_le
    · have he := sum_deriv_right (J' := I₁) (f := fun _ ↦ (1 : Circle)) (g := id)
        contMDiff_const contMDiff_id x
      change metricSpeed circleMetric x (mfderiv I₁ I₁ retractRight (inRight x) v) ≤ _
      rw [retractRight, he, mfderiv_id]
      change metricSpeed circleMetric x v ≤ _
      rw [speed_right, ← mul_assoc, ENNReal.inv_mul_cancel hb' ENNReal.coe_ne_top, one_mul]
  have hr := metricDistance_le (doubleMetric ha hb) circleMetric retractRight_smooth
    (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (ENNReal.inv_ne_top.mpr hb') hD
    (inRight p) (inRight q)
  change metricDistance circleMetric p q ≤ _ at hr
  calc
    (b : ℝ≥0∞) * metricDistance circleMetric p q ≤
        b * ((b : ℝ≥0∞)⁻¹ * metricDistance (doubleMetric ha hb) (inRight p) (inRight q)) :=
      mul_le_mul_right hr _
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hb' ENNReal.coe_ne_top, one_mul]


section Charts

variable {X : Type} [TopologicalSpace X] [ChartedSpace V₁ X] [IsManifold I₁ ∞ X]

private lemma induced_coeff_smooth {f : X → ℂ} (hf : ContMDiff I₁ Iℂ ∞ f)
    (hD : ∀ p, Function.Injective (mfderiv I₁ Iℂ f p))
    (p : X) (i j : Fin 1) :
    ContDiffOn ℝ ∞ (fun x ↦ chartMetric (inducedMetric f hf hD) p x i j) (chartAt V₁ p).target := by
  let c := chartAt V₁ p
  let F : V₁ → ℂ := f ∘ c.symm
  have hc : ContMDiffOn I₁ I₁ ∞ c.symm c.target := by
    simpa [extChartAt_target, c] using (contMDiffOn_extChartAt_symm (I := I₁) (n := ∞) p)
  have hF : ContDiffOn ℝ ∞ F c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hc)
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) c.target := hF.fderiv_of_isOpen c.open_target (by simp)
  have h (k : Fin 1) : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ F x (EuclideanSpace.single k 1)) c.target :=
    hDF.clm_apply contDiffOn_const
  apply ((h i).inner ℝ (h j)).congr
  intro x hx
  have hcomp : fderiv ℝ F x =
      (mfderiv I₁ Iℂ f (c.symm x)).comp (mfderiv I₁ I₁ c.symm x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x ((hf (c.symm x)).mdifferentiableAt (by simp))
      (((hc x hx).contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  change inducedForm f (c.symm x) (mfderiv I₁ I₁ c.symm x (EuclideanSpace.single i 1))
    (mfderiv I₁ I₁ c.symm x (EuclideanSpace.single j 1)) = _
  erw [inducedForm_apply, hcomp]
  rfl

end Charts

private def unitMetric : SmoothMetric 1 TwoCircles :=
  doubleMetric (a := 1) (b := 1) one_ne_zero one_ne_zero

private def lengthFactor (t : Time) : TwoCircles → ℝ :=
  Sum.elim (fun _ ↦ (leftScale t : ℝ)) (fun _ ↦ (rightScale t : ℝ))

private lemma continuous_lengthFactor (p : TwoCircles) : Continuous fun t : Time ↦ lengthFactor t p := by
  cases p
  · exact continuous_const.add continuous_subtype_val
  · exact continuous_const.sub continuous_subtype_val

private lemma lengthFactor_chart (t : Time) (p : TwoCircles) {x : V₁}
    (hx : x ∈ (chartAt V₁ p).target) :
    lengthFactor t ((chartAt V₁ p).symm x) = lengthFactor t p := by
  have hs := (chartAt V₁ p).map_target hx
  cases p with
  | inl p =>
    rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source] at hs
    obtain ⟨q, _, heq⟩ := hs
    rw [ChartedSpace.sum_chartAt_inl, ← heq]
    rfl
  | inr p =>
    rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source] at hs
    obtain ⟨q, _, heq⟩ := hs
    rw [ChartedSpace.sum_chartAt_inr, ← heq]
    rfl

private lemma family_inner (t : Time) (p : TwoCircles) (v w : TangentSpace I₁ p) :
    (family t).inner p v w = (lengthFactor t p)^2 * unitMetric.inner p v w := by
  cases p <;>
    simp only [family, unitMetric, lengthFactor, double_inner_left, double_inner_right,
      Sum.elim_inl, Sum.elim_inr, NNReal.coe_one, one_pow, one_mul]

private lemma family_smooth : smoothTopologyPath family := by
  intro p i j k
  let U := (chartAt V₁ p).target
  let F : V₁ → ℝ := fun x ↦ chartMetric unitMetric p x i j
  have hU : IsOpen U := (chartAt V₁ p).open_target
  have hF : ContDiffOn ℝ ∞ F U :=
    induced_coeff_smooth (two_smooth 1 1) (two_deriv_injective one_ne_zero one_ne_zero) p i j
  have hk : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hFD : ContinuousOn (iteratedFDeriv ℝ k F) U :=
    (hF.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).congr
      (fun _ hx ↦ (iteratedFDerivWithin_of_isOpen k hU hx).symm)
  have hScale : Continuous (fun z : Time × V₁ ↦ (lengthFactor z.1 p)^2) :=
    ((continuous_lengthFactor p).comp continuous_fst).pow 2
  have hDeriv : ContinuousOn (fun z : Time × V₁ ↦ iteratedFDeriv ℝ k F z.2) (univ ×ˢ U) :=
    hFD.comp continuous_snd.continuousOn (fun _ hz ↦ hz.2)
  apply (hScale.continuousOn.smul hDeriv).congr
  intro z hz
  let G : V₁ → ℝ := fun x ↦ chartMetric (family z.1) p x i j
  have hEq : EqOn G ((lengthFactor z.1 p)^2 • F) U := by
    intro x hx
    dsimp [G, F, chartMetric]
    rw [family_inner, lengthFactor_chart _ _ hx]
  have hFx : ContDiffAt ℝ (k : ℕ∞ω) F z.2 :=
    ((hU.contDiffOn_iff.mp hF) hz.2).of_le hk
  change iteratedFDeriv ℝ k G z.2 = (lengthFactor z.1 p)^2 • iteratedFDeriv ℝ k F z.2
  rw [← iteratedFDeriv_const_smul_apply hFx, ← iteratedFDerivWithin_of_isOpen k hU hz.2,
    ← iteratedFDerivWithin_of_isOpen k hU hz.2]
  exact iteratedFDerivWithin_congr hEq hz.2 k


private lemma hausdorffRange_dilation {X Y : Type} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} {K : ℝ≥0} (hK : K ≠ 0)
    (hf : ∀ x y, edist (f x) (f y) = K * edist x y) :
    Measure.hausdorffMeasure 1 (range f) = (K : ℝ≥0∞) * Measure.hausdorffMeasure 1 (univ : Set X) := by
  have hL : LipschitzWith K f := fun x y ↦ (hf x y).le
  have hA : AntilipschitzWith K⁻¹ f := by
    intro x y
    rw [hf, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hK, ENNReal.coe_one, one_mul]
  refine le_antisymm ?_ ?_
  · simpa using hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (univ : Set X)
  · have h := hA.le_hausdorffMeasure_image (by norm_num : (0 : ℝ) ≤ 1) (univ : Set X)
    simp only [image_univ, ENNReal.rpow_one] at h
    calc
      (K : ℝ≥0∞) * Measure.hausdorffMeasure 1 (univ : Set X) ≤
          K * ((↑(K⁻¹) : ℝ≥0∞) * Measure.hausdorffMeasure 1 (range f)) :=
        mul_le_mul_right h _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hK, ENNReal.coe_one, one_mul]

private def circleVolume : ℝ≥0∞ :=
  letI := metricEMetric circleMetric
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  Measure.hausdorffMeasure 1 (univ : Set Circle)

/- One-dimensional Hausdorff measure scales by the length factor on each component. -/
set_option maxHeartbeats 800000 in
private lemma double_volume {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) :
    metricVolume (doubleMetric ha hb) = (↑(a + b) : ℝ≥0∞) * circleVolume := by
  let : EMetricSpace Circle := metricEMetric circleMetric
  let : EMetricSpace TwoCircles := metricEMetric (doubleMetric ha hb)
  let : MeasurableSpace Circle := borel Circle
  let : MeasurableSpace TwoCircles := borel TwoCircles
  let : BorelSpace Circle := ⟨rfl⟩
  let : BorelSpace TwoCircles := ⟨rfl⟩
  simp only [metricVolume, Nat.cast_one]
  have hU : range inLeft ∪ range inRight = (univ : Set TwoCircles) := range_inl_union_range_inr
  rw [← hU, measure_union isCompl_range_inl_range_inr.disjoint isClosed_range_inr.measurableSet,
    hausdorffRange_dilation ha (distance_left ha hb),
    hausdorffRange_dilation hb (distance_right ha hb), ENNReal.coe_add, add_mul]
  rfl

private lemma family_volume (t : Time) : metricVolume (family t) = 4 * circleVolume := by
  have h : leftScale t + rightScale t = 4 := by
    apply Subtype.ext
    change (2 : ℝ) + (t : ℝ) + (2 - (t : ℝ)) = 4
    ring
  rw [family, double_volume, h]
  norm_cast

private lemma circle_distance_ne_top (p q : Circle) : metricDistance circleMetric p q ≠ ⊤ := by
  let : EMetricSpace Circle := metricEMetric circleMetric
  have hc : IsClopen (Metric.eball q (⊤ : ℝ≥0∞)) :=
    ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hU := hc.eq_univ ⟨q, Metric.mem_eball_self (by simp)⟩
  have hp : p ∈ Metric.eball q (⊤ : ℝ≥0∞) := hU ▸ mem_univ p
  exact ne_of_lt hp

private def circleDiameter : ℝ≥0∞ :=
  ⨆ p : Circle, ⨆ q : Circle, metricDistance circleMetric p q

private lemma circleDiameter_ne_top : circleDiameter ≠ ⊤ := by
  let : EMetricSpace Circle := metricEMetric circleMetric
  obtain ⟨p, _, hp⟩ := (isCompact_univ (X := Circle × Circle)).exists_isMaxOn
    (univ_nonempty : (univ : Set (Circle × Circle)).Nonempty) continuous_edist.continuousOn
  refine ne_top_of_le_ne_top (circle_distance_ne_top p.1 p.2) ?_
  unfold circleDiameter
  refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
  exact hp (mem_univ (x, y))

private lemma circleDiameter_ne_zero : circleDiameter ≠ 0 := by
  let : EMetricSpace Circle := metricEMetric circleMetric
  let p : Circle := 1
  let q : Circle := -1
  have hpq : p ≠ q := by
    intro h
    have h' := congrArg circleInclusion h
    change (1 : ℂ) = -1 at h'
    norm_num at h'
  have hd : 0 < metricDistance circleMetric p q := (show 0 < edist p q from edist_pos.mpr hpq)
  exact (hd.trans_le (le_iSup_of_le p (le_iSup (metricDistance circleMetric p) q))).ne'

private lemma distance_cross (g : SmoothMetric 1 TwoCircles) (p q : Circle) :
    metricDistance g (inLeft p) (inRight q) = ⊤ := by
  have h : IsEmpty (Path (inLeft p) (inRight q)) := ⟨fun γ ↦ by
    have hL : range γ ⊆ range inLeft :=
      (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inl
        ⟨inLeft p, ⟨0, γ.source⟩, mem_range_self p⟩
    obtain ⟨z, hz⟩ := hL (show inRight q ∈ range γ from ⟨1, γ.target⟩)
    exact Sum.inl_ne_inr hz⟩
  let bg : RiemannianBundle (TangentSpace I₁ (M := _)) := metricBundle g
  change riemannianEDist I₁ (inLeft p) (inRight q) = ⊤
  simp [riemannianEDist]

private lemma distance_cross_rev (g : SmoothMetric 1 TwoCircles) (p q : Circle) :
    metricDistance g (inRight p) (inLeft q) = ⊤ := by
  let bg : RiemannianBundle (TangentSpace I₁ (M := _)) := metricBundle g
  change riemannianEDist I₁ (inRight p) (inLeft q) = ⊤
  rw [riemannianEDist_comm]
  exact distance_cross g q p

private def largestFiniteDistance (g : SmoothMetric 1 TwoCircles) : ℝ≥0∞ :=
  ⨆ p : TwoCircles, ⨆ q : TwoCircles, ⨆ (_ : metricDistance g p q ≠ ⊤), metricDistance g p q

private lemma largestFiniteDistance_eq (t : Time) :
    largestFiniteDistance (family t) = (leftScale t : ℝ≥0∞) * circleDiameter := by
  have hScale : (rightScale t : ℝ≥0∞) ≤ leftScale t := by
    exact_mod_cast (show (rightScale t : ℝ) ≤ (leftScale t : ℝ) by
      change (2 : ℝ) - (t : ℝ) ≤ 2 + (t : ℝ)
      linarith [t.property.1])
  have hleft := distance_left (leftScale_pos t).ne' (rightScale_pos t).ne'
  have hright := distance_right (leftScale_pos t).ne' (rightScale_pos t).ne'
  change (⨆ p : TwoCircles, ⨆ q : TwoCircles, ⨆ (_ : metricDistance (family t) p q ≠ ⊤),
    metricDistance (family t) p q) = _
  refine le_antisymm (iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun hfin ↦ ?_) ?_
  · rcases p with p | p <;> rcases q with q | q
    · rw [family, hleft]
      exact mul_le_mul_right (le_iSup_of_le p (le_iSup (metricDistance circleMetric p) q)) _
    · exact (hfin (distance_cross (family t) p q)).elim
    · exact (hfin (distance_cross_rev (family t) p q)).elim
    · rw [family, hright]
      exact mul_le_mul' hScale (le_iSup_of_le p (le_iSup (metricDistance circleMetric p) q))
  · simp only [circleDiameter, ENNReal.mul_iSup]
    refine iSup_le fun p ↦ iSup_le fun q ↦ ?_
    have he : metricDistance (family t) (inLeft p) (inLeft q) =
        (leftScale t : ℝ≥0∞) * metricDistance circleMetric p q := hleft p q
    rw [← he]
    have hfin : metricDistance (family t) (inLeft p) (inLeft q) ≠ ⊤ := by
      rw [he]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (circle_distance_ne_top p q)
    refine le_iSup_of_le (inLeft p) (le_iSup_of_le (inLeft q) ?_)
    exact le_iSup (fun _ : metricDistance (family t) (inLeft p) (inLeft q) ≠ ⊤ ↦
      metricDistance (family t) (inLeft p) (inLeft q)) hfin

private lemma family_nonisometric (s t : Time) (hst : s ≠ t) :
    ¬ isometricMetrics (family s) (family t) := by
  rintro ⟨e, he, hei, hmetric⟩
  have h := isometry_of_preservesMetric (family s) (family t) e he hei hmetric
  have hD : largestFiniteDistance (family s) = largestFiniteDistance (family t) := calc
    largestFiniteDistance (family s) =
        ⨆ p : TwoCircles, ⨆ q : TwoCircles, ⨆ (_ : metricDistance (family t) (e p) (e q) ≠ ⊤),
          metricDistance (family t) (e p) (e q) := by simp only [largestFiniteDistance, h]
    _ = largestFiniteDistance (family t) := by
      unfold largestFiniteDistance
      change (⨆ p, (fun x : TwoCircles ↦ ⨆ q, ⨆ (_ : metricDistance (family t) x (e q) ≠ ⊤),
        metricDistance (family t) x (e q)) (e p)) = _
      refine (e.surjective.iSup_comp (fun x : TwoCircles ↦
        ⨆ q, ⨆ (_ : metricDistance (family t) x (e q) ≠ ⊤),
          metricDistance (family t) x (e q))).trans ?_
      refine iSup_congr fun x ↦ ?_
      exact e.surjective.iSup_comp (fun y : TwoCircles ↦
        ⨆ (_ : metricDistance (family t) x y ≠ ⊤), metricDistance (family t) x y)
  rw [largestFiniteDistance_eq, largestFiniteDistance_eq] at hD
  have hL := (ENNReal.mul_left_inj circleDiameter_ne_zero circleDiameter_ne_top).1 hD
  have heq : (leftScale s : ℝ) = (leftScale t : ℝ) := by exact_mod_cast hL
  apply hst
  apply Subtype.ext
  change (2 : ℝ) + (s : ℝ) = 2 + (t : ℝ) at heq
  linarith

end OMA.P_mo_190581

open OMA.P_mo_190581 in
theorem OMA.solution : type_of% @OMA.S_mo_190581.main := by
  refine ⟨1, TwoCircles, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    family, family_smooth, ⟨0, fun _ _ ↦ scalar_one _ _⟩, family_conformal,
    fun s t ↦ (family_volume s).trans (family_volume t).symm, family_nonisometric⟩
