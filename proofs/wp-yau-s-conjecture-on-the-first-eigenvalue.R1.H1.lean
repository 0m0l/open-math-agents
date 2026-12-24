import OMAReductions.R_wp_yau_s_conjecture_on_the_first_eigenvalue_R1
import Mathlib

/-!
Green's identity on a compact embedded submanifold of Euclidean space, with respect to the
Hausdorff measure.

Outline. (1) Each chart germ of the hypothesis is shrunk to a good chart: an open coordinate
domain on which the parametrisation is twice continuously differentiable with injective
derivative, whose image is relatively open in the set, with an ambient continuously
differentiable left inverse (inverse function theorem). (2) The area formula: the normalised
Hausdorff measure of the image of a measurable piece of the chart domain is the integral of the
volume density. It is proved for injective linear maps through an isometry of the range with the
model space, and for immersions by Besicovitch differentiation of the pulled back measure, using
bi-Lipschitz comparison with the derivative on small balls. (3) In a chart the Laplacian is a
divergence, so integration by parts gives its weak form against test functions supported in the
chart. (4) The tangential gradient is chart independent (linear algebra of the Gram matrix); the
weak form then makes the chart Laplacian chart independent as well, by testing against ambient
bump functions. (5) A smooth partition of unity subordinate to the chart images globalises the
weak form into the symmetric identity. The cut-off terms cancel because the tangential derivative
of the constant function one vanishes. (6) The statement follows by taking the second function to
be a constant or a coordinate; positivity of the squared norm uses Lipschitz bounds for the
Hausdorff measure.
-/

namespace YauGreen

open OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue
open MeasureTheory Topology
open scoped ContDiff ENNReal NNReal Manifold

/-! Linear algebra of the induced metric -/

lemma inducedMetric_eq_gram {n : ℕ} (p : Coordinates n → Coordinates (n + 2))
    (y : Coordinates n) :
    inducedMetric p y = Matrix.gram ℝ (fun i => fderiv ℝ p y (EuclideanSpace.single i 1)) := rfl

lemma det_inducedMetric_pos {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {y : Coordinates n} (h : Function.Injective (fderiv ℝ p y)) :
    0 < (inducedMetric p y).det := by
  rw [inducedMetric_eq_gram]
  apply Matrix.PosDef.det_pos
  apply Matrix.posDef_gram_of_linearIndependent
  have hli : LinearIndependent ℝ
      (fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : Coordinates n)) := by
    have h1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent
    have h2 : (fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : Coordinates n)) =
        ⇑(EuclideanSpace.basisFun (Fin n) ℝ) := by
      funext i
      simp
    rw [h2]
    exact h1
  exact hli.map' (fderiv ℝ p y).toLinearMap (LinearMap.ker_eq_bot.mpr h)

lemma volumeDensity_pos {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {y : Coordinates n} (h : Function.Injective (fderiv ℝ p y)) :
    0 < volumeDensity p y :=
  Real.sqrt_pos.mpr (det_inducedMetric_pos h)

/-- The coordinate vector of the Riemannian gradient. -/
noncomputable def gradC {n : ℕ} (p : Coordinates n → Coordinates (n + 2))
    (u : Coordinates n → ℝ) (y : Coordinates n) : Coordinates n :=
  ∑ i : Fin n, (∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
    fderiv ℝ u y (EuclideanSpace.single j 1)) • (EuclideanSpace.single i (1 : ℝ) : Coordinates n)

lemma gradC_inner {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {u : Coordinates n → ℝ} {y : Coordinates n}
    (h : Function.Injective (fderiv ℝ p y)) (v : Coordinates n) :
    inner ℝ (fderiv ℝ p y (gradC p u y)) (fderiv ℝ p y v) = fderiv ℝ u y v := by
  have key : ∀ k : Fin n, inner ℝ (fderiv ℝ p y (gradC p u y))
      (fderiv ℝ p y (EuclideanSpace.single k 1)) = fderiv ℝ u y (EuclideanSpace.single k 1) := by
    intro k
    have hdet : IsUnit (inducedMetric p y).det := (det_inducedMetric_pos h).ne'.isUnit
    have h1 : inner ℝ (fderiv ℝ p y (gradC p u y)) (fderiv ℝ p y (EuclideanSpace.single k 1)) =
        ∑ i, ((inducedMetric p y)⁻¹.mulVec
          (fun j => fderiv ℝ u y (EuclideanSpace.single j 1))) i * inducedMetric p y i k := by
      unfold gradC
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, real_inner_smul_left]
      rfl
    have h2 : ∑ i, ((inducedMetric p y)⁻¹.mulVec
          (fun j => fderiv ℝ u y (EuclideanSpace.single j 1))) i * inducedMetric p y i k =
        ((inducedMetric p y).mulVec ((inducedMetric p y)⁻¹.mulVec
          (fun j => fderiv ℝ u y (EuclideanSpace.single j 1)))) k := by
      conv_rhs => rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 1
      exact real_inner_comm _ _
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hlin : ((innerSL ℝ (fderiv ℝ p y (gradC p u y))).comp (fderiv ℝ p y)).toLinearMap =
      (fderiv ℝ u y).toLinearMap :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext (fun k => by simpa using key k)
  simpa using LinearMap.congr_fun hlin v

lemma eq_of_inner_eq {n : ℕ} {P : Coordinates n →L[ℝ] Coordinates (n + 2)}
    (h : Function.Injective P) {w w' : Coordinates n}
    (hw : ∀ v, inner ℝ (P w) (P v) = inner ℝ (P w') (P v)) : w = w' := by
  apply h
  have h1 := hw (w - w')
  rw [← sub_eq_zero, ← inner_sub_left, ← map_sub] at h1
  have h2 : P (w - w') = 0 := inner_self_eq_zero.mp h1
  rw [map_sub] at h2
  exact sub_eq_zero.mp h2

/-! Regularity in a chart -/

lemma contDiffOn_det {n m : ℕ} {U : Set (Coordinates n)}
    {M : Coordinates n → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun y => M y i j) U) :
    ContDiffOn ℝ 1 (fun y => (M y).det) U := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

lemma contDiffOn_inducedMetric {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun y => inducedMetric p y i j) U := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ p) U := hp.fderiv_of_isOpen hU (by norm_num)
  have h1 : ∀ k : Fin n, ContDiffOn ℝ 1
      (fun y => fderiv ℝ p y (EuclideanSpace.single k 1)) U :=
    fun k => hd.clm_apply contDiffOn_const
  exact (h1 i).inner ℝ (h1 j)

lemma contDiffOn_det_inducedMetric {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U) :
    ContDiffOn ℝ 1 (fun y => (inducedMetric p y).det) U :=
  contDiffOn_det (fun i j => contDiffOn_inducedMetric hU hp i j)

lemma contDiffOn_volumeDensity {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hinj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y)) :
    ContDiffOn ℝ 1 (volumeDensity p) U :=
  (contDiffOn_det_inducedMetric hU hp).sqrt
    (fun y hy => (det_inducedMetric_pos (hinj y hy)).ne')

lemma contDiffOn_inv_inducedMetric {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hinj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y)) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun y => ((inducedMetric p y)⁻¹) i j) U := by
  have hdet := contDiffOn_det_inducedMetric hU hp
  have hadj : ContDiffOn ℝ 1 (fun y => (inducedMetric p y).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    by_cases hab : a = j
    · simp only [hab, if_true]
      exact contDiffOn_const
    · simp only [hab, if_false]
      exact contDiffOn_inducedMetric hU hp a b
  have heq : ∀ y ∈ U, ((inducedMetric p y)⁻¹) i j =
      ((inducedMetric p y).det)⁻¹ * (inducedMetric p y).adjugate i j := by
    intro y _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  exact ((hdet.inv (fun y hy => (det_inducedMetric_pos (hinj y hy)).ne')).mul hadj).congr heq

lemma contDiffOn_flux {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hinj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y))
    {u : Coordinates n → ℝ} (hu : ContDiffOn ℝ 2 u U) (i : Fin n) :
    ContDiffOn ℝ 1 (fun y => volumeDensity p y * ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) U := by
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  refine (contDiffOn_volumeDensity hU hp hinj).mul (ContDiffOn.sum fun j _ => ?_)
  exact (contDiffOn_inv_inducedMetric hU hp hinj i j).mul (hdu.clm_apply contDiffOn_const)

lemma continuousOn_laplace {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hinj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y))
    {u : Coordinates n → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun y => laplaceInCoordinates p u y) U := by
  unfold laplaceInCoordinates
  have hJ := (contDiffOn_volumeDensity hU hp hinj).continuousOn
  have hJ0 : ∀ y ∈ U, volumeDensity p y ≠ 0 := fun y hy => (volumeDensity_pos (hinj y hy)).ne'
  refine (hJ.inv₀ hJ0).neg.mul (continuousOn_finsetSum _ fun i _ => ?_)
  exact ((contDiffOn_flux hU hp hinj hu i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
    continuousOn_const

lemma continuousOn_gradC {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {U : Set (Coordinates n)} (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hinj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y))
    {u : Coordinates n → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun y => gradC p u y) U := by
  unfold gradC
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hc : ContinuousOn (fun y => ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) U :=
    continuousOn_finsetSum _ fun j _ =>
      (contDiffOn_inv_inducedMetric hU hp hinj i j).continuousOn.mul
        (hdu.continuousOn.clm_apply continuousOn_const)
  exact hc.smul continuousOn_const


/-! Positivity and finiteness for the Hausdorff measure -/


/-- A function whose pull-backs along the charts are continuous is continuous on the set. -/
lemma continuousOn_of_charts {n : ℕ} {S : Set (Coordinates (n + 2))}
    {f : Coordinates (n + 2) → ℝ}
    (h : ∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
      p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContinuousAt (f ∘ p) z) :
    ContinuousOn f S := by
  intro x hx
  obtain ⟨p, z, rfl, hmap, hc⟩ := h x hx
  unfold ContinuousWithinAt
  rw [← hmap]
  exact Filter.tendsto_map'_iff.mpr hc

/-- The Hausdorff measure is finite near a point covered by a chart. -/
lemma finiteAtFilter_of_chart {n : ℕ} {S : Set (Coordinates (n + 2))} {x : Coordinates (n + 2)}
    {p : Coordinates n → Coordinates (n + 2)} {z : Coordinates n}
    (hmap : Filter.map p (𝓝 z) = 𝓝[S] x) (hp : ContDiffAt ℝ ∞ p z) :
    (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))).FiniteAtFilter (𝓝[S] x) := by
  have hp1 : ContDiffAt ℝ 1 p z := hp.of_le (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := hp1.exists_lipschitzOnWith
  refine ⟨p '' (t ∩ Metric.closedBall z 1), ?_, ?_⟩
  · rw [← hmap]
    exact Filter.image_mem_map (Filter.inter_mem ht (Metric.closedBall_mem_nhds z one_pos))
  · have h1 := (hK.mono (Set.inter_subset_left (t := Metric.closedBall z 1))).hausdorffMeasure_image_le
      (d := (n : ℝ)) (by positivity)
    have h2 : (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates n))
        (t ∩ Metric.closedBall z 1) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top
    exact h1.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) h2)

/-- The image of a neighbourhood under an immersion germ has positive Hausdorff measure. -/
lemma hausdorff_pos_of_chart {n : ℕ} {p : Coordinates n → Coordinates (n + 2)} {z : Coordinates n}
    (hp : ContDiffAt ℝ ∞ p z) (hinj : Function.Injective (fderiv ℝ p z))
    {V : Set (Coordinates n)} (hV : V ∈ 𝓝 z) :
    0 < (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))) (p '' V) := by
  obtain ⟨g, hg⟩ := (fderiv ℝ p z).toLinearMap.exists_leftInverse_of_injective
    ((fderiv ℝ p z).ker_eq_bot_of_injective hinj)
  let Λ : Coordinates (n + 2) →L[ℝ] Coordinates n := LinearMap.toContinuousLinearMap g
  have hΛ : Λ.comp (fderiv ℝ p z) = ContinuousLinearMap.id ℝ (Coordinates n) := by
    ext1 v
    have := LinearMap.congr_fun hg v
    simpa [Λ] using this
  have hd : HasStrictFDerivAt p (fderiv ℝ p z) z := hp.hasStrictFDerivAt (by simp)
  have hq : HasStrictFDerivAt (Λ ∘ p) (ContinuousLinearMap.id ℝ (Coordinates n)) z := by
    have := Λ.hasStrictFDerivAt.comp z hd
    rwa [hΛ] at this
  have hnhds : Λ '' (p '' V) ∈ 𝓝 (Λ (p z)) := by
    rw [← Set.image_comp]
    have hmap := hq.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr Function.surjective_id)
    have : (Λ ∘ p) '' V ∈ Filter.map (Λ ∘ p) (𝓝 z) := Filter.image_mem_map hV
    rw [hmap] at this
    exact this
  have hpos : 0 < (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates n)) (Λ '' (p '' V)) :=
    Measure.measure_pos_of_mem_nhds _ hnhds
  have hle := Λ.lipschitz.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity) (p '' V)
  by_contra h0
  have h00 : (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))) (p '' V) = 0 :=
    le_antisymm (not_lt.mp h0) bot_le
  rw [h00, mul_zero] at hle
  exact absurd hpos (not_lt.mpr hle)

/-- Finiteness of the Hausdorff measure of a compact set covered by charts. -/
lemma hausdorff_lt_top_of_charts {n : ℕ} {S : Set (Coordinates (n + 2))} (hS : IsCompact S)
    (h : ∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
      p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContDiffAt ℝ ∞ p z) :
    (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))) S < ⊤ := by
  refine hS.measure_lt_top_of_nhdsWithin fun x hx => ?_
  obtain ⟨p, z, -, hmap, hp⟩ := h x hx
  exact finiteAtFilter_of_chart hmap hp

/-- Positivity of the squared norm. -/
theorem pos_part (n : ℕ) (S : Set (Coordinates (n + 2))) (hS : IsCompact S)
    (f : Coordinates (n + 2) → ℝ) (hne : ∃ x ∈ S, f x ≠ 0)
    (hch : ∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
      p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContDiffAt ℝ ∞ p z ∧
      Function.Injective (fderiv ℝ p z) ∧ ContDiffAt ℝ ∞ (f ∘ p) z) :
    0 < ∫ x, f x * f x ∂((Measure.hausdorffMeasure (n : ℝ)).restrict S) := by
  have hcont : ContinuousOn f S := by
    refine continuousOn_of_charts fun x hx => ?_
    obtain ⟨p, z, h1, h2, -, -, h5⟩ := hch x hx
    exact ⟨p, z, h1, h2, h5.continuousAt⟩
  have hfin : (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))) S < ⊤ := by
    refine hausdorff_lt_top_of_charts hS fun x hx => ?_
    obtain ⟨p, z, h1, h2, h3, -, -⟩ := hch x hx
    exact ⟨p, z, h1, h2, h3⟩
  have : IsFiniteMeasure ((Measure.hausdorffMeasure (n : ℝ) :
      Measure (Coordinates (n + 2))).restrict S) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hcont2 : ContinuousOn (fun x => f x * f x) S := hcont.mul hcont
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcont2
  have hint : Integrable (fun x => f x * f x)
      ((Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))).restrict S) := by
    refine Integrable.mono' (integrable_const C)
      (hcont2.aestronglyMeasurable hS.measurableSet) ?_
    exact (ae_restrict_iff' hS.measurableSet).mpr (Filter.Eventually.of_forall fun x hx => hC x hx)
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_self_nonneg (f x)) hint]
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  obtain ⟨p, z, rfl, hmap, hp, hinj, hfp⟩ := hch x₀ hx₀
  have hV1 : ∀ᶠ y in 𝓝 z, (f ∘ p) y ≠ 0 := hfp.continuousAt.eventually_ne hfx₀
  have hV2 : p ⁻¹' S ∈ 𝓝 z := by
    have : S ∈ Filter.map p (𝓝 z) := by
      rw [hmap]
      exact self_mem_nhdsWithin
    exact this
  have hV : {y | (f ∘ p) y ≠ 0} ∩ p ⁻¹' S ∈ 𝓝 z := Filter.inter_mem hV1 hV2
  refine (hausdorff_pos_of_chart hp hinj hV).trans_le ?_
  rw [Measure.restrict_apply' hS.measurableSet]
  refine measure_mono ?_
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
  refine ⟨?_, hy2⟩
  simp only [Function.mem_support, ne_eq, mul_self_eq_zero]
  exact hy1


/-! Integration by parts in a chart -/

lemma ibp_scalar {n : ℕ} {U K : Set (Coordinates n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {θ X : Coordinates n → ℝ} (hθ : ContDiffOn ℝ 1 θ U) (hX : ContDiffOn ℝ 1 X U)
    (h0 : ∀ y ∈ U, y ∉ K → θ y = 0) (v : Coordinates n) :
    IntegrableOn (fun y => θ y * fderiv ℝ X y v) U ∧
    IntegrableOn (fun y => fderiv ℝ θ y v * X y) U ∧
    ∫ y in U, θ y * fderiv ℝ X y v = - ∫ y in U, fderiv ℝ θ y v * X y := by
  classical
  have hθd : ∀ y ∈ U, DifferentiableAt ℝ θ y := fun y hy =>
    (hθ.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hXd : ∀ y ∈ U, DifferentiableAt ℝ X y := fun y hy =>
    (hX.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hdθ0 : ∀ y ∈ U, y ∉ K → fderiv ℝ θ y = 0 := by
    intro y hy hyK
    have hev : θ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(hU.inter hK.isClosed.isOpen_compl).mem_nhds ⟨hy, hyK⟩] with y' hy'
      exact h0 y' hy'.1 hy'.2
    rw [hev.fderiv_eq]
    simp
  have hc1 : ContinuousOn (fun y => θ y * fderiv ℝ X y v) U :=
    hθ.continuousOn.mul ((hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have hc2 : ContinuousOn (fun y => fderiv ℝ θ y v * X y) U :=
    ((hθ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mul hX.continuousOn
  have hi1 : IntegrableOn (fun y => θ y * fderiv ℝ X y v) U := by
    refine IntegrableOn.of_forall_sdiff_eq_zero ((hc1.mono hKU).integrableOn_compact hK)
      hU.measurableSet ?_
    rintro y ⟨hy, hyK⟩
    simp [h0 y hy hyK]
  have hi2 : IntegrableOn (fun y => fderiv ℝ θ y v * X y) U := by
    refine IntegrableOn.of_forall_sdiff_eq_zero ((hc2.mono hKU).integrableOn_compact hK)
      hU.measurableSet ?_
    rintro y ⟨hy, hyK⟩
    simp [hdθ0 y hy hyK]
  refine ⟨hi1, hi2, ?_⟩
  set Y : Coordinates n → ℝ := U.indicator (fun y => θ y * X y) with hY
  have hYK : ∀ y, y ∉ K → Y y = 0 := by
    intro y hyK
    by_cases hy : y ∈ U
    · simp [hY, Set.indicator_of_mem hy, h0 y hy hyK]
    · simp [hY, Set.indicator_of_notMem hy]
  have hev1 : ∀ y ∈ U, Y =ᶠ[𝓝 y] fun y => θ y * X y := by
    intro y hy
    filter_upwards [hU.mem_nhds hy] with y' hy'
    simp [hY, Set.indicator_of_mem hy']
  have hev2 : ∀ y, y ∉ U → Y =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    intro y hy
    have hyK : y ∉ K := fun h => hy (hKU h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with y' hy'
    exact hYK y' hy'
  have hYd : ∀ y, DifferentiableAt ℝ Y y := by
    intro y
    by_cases hy : y ∈ U
    · exact ((hθd y hy).mul (hXd y hy)).congr_of_eventuallyEq (hev1 y hy)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hev2 y hy)
  have hYf : ∀ y, fderiv ℝ Y y v =
      U.indicator (fun y => θ y * fderiv ℝ X y v + fderiv ℝ θ y v * X y) y := by
    intro y
    by_cases hy : y ∈ U
    · rw [(hev1 y hy).fderiv_eq, Set.indicator_of_mem hy, fderiv_fun_mul (hθd y hy) (hXd y hy)]
      simp [mul_comm]
    · rw [(hev2 y hy).fderiv_eq, Set.indicator_of_notMem hy]
      simp
  have hint : Integrable (fun y => fderiv ℝ Y y v) := by
    have : (fun y => fderiv ℝ Y y v) =
        U.indicator (fun y => θ y * fderiv ℝ X y v + fderiv ℝ θ y v * X y) := funext hYf
    rw [this, integrable_indicator_iff hU.measurableSet]
    exact hi1.add hi2
  have hYint : Integrable Y := by
    rw [hY, integrable_indicator_iff hU.measurableSet]
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (((hθ.continuousOn.mul hX.continuousOn).mono hKU).integrableOn_compact hK)
      hU.measurableSet ?_
    rintro y ⟨hy, hyK⟩
    simp [h0 y hy hyK]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := Y)
    (g := fun _ => (1 : ℝ)) (v := v) (by simpa using hint) (by simp) (by simpa using hYint)
    (fun y _ => hYd y) (fun y _ => differentiableAt_const _)
  have hzero : ∫ y, fderiv ℝ Y y v = 0 := by
    have h1 : ∫ y, Y y * fderiv ℝ (fun _ : Coordinates n => (1 : ℝ)) y v = 0 := by simp
    rw [h1] at hibp
    have h2 : ∫ y, fderiv ℝ Y y v * (fun _ : Coordinates n => (1 : ℝ)) y = 0 := by linarith
    simpa using h2
  have h3 : (fun y => fderiv ℝ Y y v) =
      U.indicator (fun y => θ y * fderiv ℝ X y v + fderiv ℝ θ y v * X y) := funext hYf
  rw [h3, integral_indicator hU.measurableSet, integral_add hi1 hi2] at hzero
  linarith

lemma chart_green {n : ℕ} {p : Coordinates n → Coordinates (n + 2)} {U K : Set (Coordinates n)}
    (hU : IsOpen U) (hp : ContDiffOn ℝ 2 p U)
    (hinj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y))
    {u : Coordinates n → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hK : IsCompact K) (hKU : K ⊆ U) {θ : Coordinates n → ℝ} (hθ : ContDiffOn ℝ 1 θ U)
    (h0 : ∀ y ∈ U, y ∉ K → θ y = 0) :
    IntegrableOn (fun y => volumeDensity p y * (θ y * laplaceInCoordinates p u y)) U ∧
    IntegrableOn (fun y => volumeDensity p y * fderiv ℝ θ y (gradC p u y)) U ∧
    ∫ y in U, volumeDensity p y * (θ y * laplaceInCoordinates p u y) =
      ∫ y in U, volumeDensity p y * fderiv ℝ θ y (gradC p u y) := by
  have hibp := fun i : Fin n => ibp_scalar hU hK hKU hθ (contDiffOn_flux hU hp hinj hu i) h0
    (EuclideanSpace.single i (1 : ℝ))
  have e1 : Set.EqOn (fun y => ∑ i : Fin n, -(θ y * fderiv ℝ (fun y => volumeDensity p y *
      ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j * fderiv ℝ u y (EuclideanSpace.single j 1)) y
      (EuclideanSpace.single i 1)))
      (fun y => volumeDensity p y * (θ y * laplaceInCoordinates p u y)) U := by
    intro y hy
    have hJ := (volumeDensity_pos (hinj y hy)).ne'
    simp only [laplaceInCoordinates]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    field_simp
  have e2 : Set.EqOn (fun y => ∑ i : Fin n, fderiv ℝ θ y (EuclideanSpace.single i 1) *
      (volumeDensity p y * ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
        fderiv ℝ u y (EuclideanSpace.single j 1)))
      (fun y => volumeDensity p y * fderiv ℝ θ y (gradC p u y)) U := by
    intro y _
    simp only [gradC]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  have i1 : IntegrableOn (fun y => ∑ i : Fin n, -(θ y * fderiv ℝ (fun y => volumeDensity p y *
      ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j * fderiv ℝ u y (EuclideanSpace.single j 1)) y
      (EuclideanSpace.single i 1))) U :=
    integrable_finsetSum _ fun i _ => (hibp i).1.neg
  have i2 : IntegrableOn (fun y => ∑ i : Fin n, fderiv ℝ θ y (EuclideanSpace.single i 1) *
      (volumeDensity p y * ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
        fderiv ℝ u y (EuclideanSpace.single j 1))) U :=
    integrable_finsetSum _ fun i _ => (hibp i).2.1
  refine ⟨i1.congr_fun e1 hU.measurableSet, i2.congr_fun e2 hU.measurableSet, ?_⟩
  have s1 : ∫ y in U, ∑ i : Fin n, -(θ y * fderiv ℝ (fun y => volumeDensity p y *
      ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j * fderiv ℝ u y (EuclideanSpace.single j 1)) y
      (EuclideanSpace.single i 1)) = ∑ i : Fin n, ∫ y in U, -(θ y * fderiv ℝ (fun y =>
      volumeDensity p y * ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1)) :=
    integral_finsetSum _ fun i _ => (hibp i).1.neg
  have s2 : ∫ y in U, ∑ i : Fin n, fderiv ℝ θ y (EuclideanSpace.single i 1) *
      (volumeDensity p y * ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
        fderiv ℝ u y (EuclideanSpace.single j 1)) = ∑ i : Fin n, ∫ y in U,
      fderiv ℝ θ y (EuclideanSpace.single i 1) *
      (volumeDensity p y * ∑ j : Fin n, ((inducedMetric p y)⁻¹) i j *
        fderiv ℝ u y (EuclideanSpace.single j 1)) :=
    integral_finsetSum _ fun i _ => (hibp i).2.1
  rw [← setIntegral_congr_fun hU.measurableSet e1, ← setIntegral_congr_fun hU.measurableSet e2,
    s1, s2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_neg, (hibp i).2.2, neg_neg]

/-! Good charts and the transfer of integrals -/

/-- A chart of S together with an ambient left inverse, for a measure having the
chart density property. -/
structure GoodChart {n : ℕ} (S : Set (Coordinates (n + 2))) (μ : Measure (Coordinates (n + 2)))
    (p : Coordinates n → Coordinates (n + 2)) (U : Set (Coordinates n))
    (W : Set (Coordinates (n + 2))) (π : Coordinates (n + 2) → Coordinates n) : Prop where
  isOpenU : IsOpen U
  isOpenW : IsOpen W
  contp : ContDiffOn ℝ 2 p U
  inj : ∀ y ∈ U, Function.Injective (fderiv ℝ p y)
  img : p '' U = S ∩ W
  contπ : ContDiffOn ℝ 1 π W
  left : ∀ y ∈ U, π (p y) = y
  area : ∀ A, MeasurableSet A → A ⊆ U →
    μ (p '' A) = ∫⁻ y in A, ENNReal.ofReal (volumeDensity p y)

namespace GoodChart

variable {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
  {p : Coordinates n → Coordinates (n + 2)} {U : Set (Coordinates n)}
  {W : Set (Coordinates (n + 2))} {π : Coordinates (n + 2) → Coordinates n}

lemma map_mem (h : GoodChart S μ p U W π) {y : Coordinates n} (hy : y ∈ U) : p y ∈ S ∩ W := by
  rw [← h.img]
  exact Set.mem_image_of_mem p hy

lemma right (h : GoodChart S μ p U W π) {x : Coordinates (n + 2)} (hx : x ∈ S ∩ W) :
    π x ∈ U ∧ p (π x) = x := by
  rw [← h.img] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [h.left y hy]
  exact ⟨hy, rfl⟩

lemma image_mem_nhdsWithin (h : GoodChart S μ p U W π) {x : Coordinates (n + 2)}
    (hx : x ∈ S ∩ W) {V : Set (Coordinates n)} (hV : V ∈ 𝓝 (π x)) : p '' V ∈ 𝓝[S] x := by
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine mem_nhdsWithin.mpr ⟨W ∩ π ⁻¹' O,
    h.contπ.continuousOn.isOpen_inter_preimage h.isOpenW hO, ⟨hx.2, hxO⟩, ?_⟩
  rintro x' ⟨⟨hx'W, hx'O⟩, hx'S⟩
  obtain ⟨-, hpπ⟩ := h.right ⟨hx'S, hx'W⟩
  exact ⟨π x', hOV hx'O, hpπ⟩

lemma map_eq (h : GoodChart S μ p U W π) :
    Measure.map p ((volume.restrict U).withDensity
      (fun y => ENNReal.ofReal (volumeDensity p y))) = μ.restrict (S ∩ W) := by
  classical
  have hpm : AEMeasurable p ((volume.restrict U).withDensity
      (fun y => ENNReal.ofReal (volumeDensity p y))) :=
    (h.contp.continuousOn.aemeasurable h.isOpenU.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hpm hB, withDensity_apply' _ _,
    Measure.restrict_restrict' h.isOpenU.measurableSet, Measure.restrict_apply hB]
  have hmeas : MeasurableSet (p ⁻¹' B ∩ U) := by
    have hpw : Measurable (U.piecewise p (fun _ => (0 : Coordinates (n + 2)))) :=
      h.contp.continuousOn.measurable_piecewise continuousOn_const h.isOpenU.measurableSet
    have heq : p ⁻¹' B ∩ U = (U.piecewise p (fun _ => (0 : Coordinates (n + 2)))) ⁻¹' B ∩ U := by
      ext y
      constructor
      · rintro ⟨hy1, hy2⟩
        exact ⟨by simpa [Set.piecewise_eq_of_mem _ _ _ hy2] using hy1, hy2⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨by simpa [Set.piecewise_eq_of_mem _ _ _ hy2] using hy1, hy2⟩
    rw [heq]
    exact (hpw hB).inter h.isOpenU.measurableSet
  rw [← h.area _ hmeas Set.inter_subset_right, Set.image_preimage_inter, h.img]

lemma transfer (h : GoodChart S μ p U W π) (hS : MeasurableSet S)
    {φ : Coordinates (n + 2) → ℝ} (hφ : ContinuousOn φ (S ∩ W)) :
    ∫ x in S ∩ W, φ x ∂μ = ∫ y in U, volumeDensity p y * φ (p y) := by
  have hpm : AEMeasurable p ((volume.restrict U).withDensity
      (fun y => ENNReal.ofReal (volumeDensity p y))) :=
    (h.contp.continuousOn.aemeasurable h.isOpenU.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hφm : AEStronglyMeasurable φ (Measure.map p ((volume.restrict U).withDensity
      (fun y => ENNReal.ofReal (volumeDensity p y)))) := by
    rw [h.map_eq]
    exact hφ.aestronglyMeasurable (hS.inter h.isOpenW.measurableSet)
  have hJm : AEMeasurable (fun y => ENNReal.ofReal (volumeDensity p y)) (volume.restrict U) :=
    ((contDiffOn_volumeDensity h.isOpenU h.contp h.inj).continuousOn.aemeasurable
      h.isOpenU.measurableSet).ennreal_ofReal
  calc ∫ x in S ∩ W, φ x ∂μ
      = ∫ x, φ x ∂(Measure.map p ((volume.restrict U).withDensity
          (fun y => ENNReal.ofReal (volumeDensity p y)))) := by rw [h.map_eq]
    _ = ∫ y, φ (p y) ∂((volume.restrict U).withDensity
          (fun y => ENNReal.ofReal (volumeDensity p y))) := integral_map hpm hφm
    _ = ∫ y in U, (ENNReal.ofReal (volumeDensity p y)).toReal • φ (p y) :=
        integral_withDensity_eq_integral_toReal_smul₀ hJm
          (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top) _
    _ = ∫ y in U, volumeDensity p y * φ (p y) :=
        setIntegral_congr_fun h.isOpenU.measurableSet fun y hy => by
          simp [ENNReal.toReal_ofReal (volumeDensity_pos (h.inj y hy)).le]

lemma measure_image_lt_top (h : GoodChart S μ p U W π) {K : Set (Coordinates n)}
    (hK : IsCompact K) (hKU : K ⊆ U) : μ (p '' K) < ⊤ := by
  rw [h.area K hK.measurableSet hKU]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_volumeDensity h.isOpenU h.contp h.inj).continuousOn.mono hKU)
  calc ∫⁻ y in K, ENNReal.ofReal (volumeDensity p y)
      ≤ ∫⁻ _ in K, ENNReal.ofReal C := setLIntegral_mono' hK.measurableSet fun y hy =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy))
    _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

lemma measure_image_pos (h : GoodChart S μ p U W π) {y : Coordinates n} (hy : y ∈ U)
    {V : Set (Coordinates n)} (hV : V ∈ 𝓝 y) : 0 < μ (p '' V) := by
  have hJc : ContinuousAt (volumeDensity p) y :=
    (contDiffOn_volumeDensity h.isOpenU h.contp h.inj).continuousOn.continuousAt
      (h.isOpenU.mem_nhds hy)
  have hJpos := volumeDensity_pos (h.inj y hy)
  have hev : volumeDensity p ⁻¹' Set.Ioi (volumeDensity p y / 2) ∈ 𝓝 y :=
    hJc (Ioi_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hV (h.isOpenU.mem_nhds hy)) hev)
  have hsub : Metric.ball y r ⊆ U := fun y' hy' => (hball hy').1.2
  calc 0 < ENNReal.ofReal (volumeDensity p y / 2) * volume (Metric.ball y r) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hJpos)).ne'
          (Metric.measure_ball_pos volume y hr).ne'
    _ = ∫⁻ _ in Metric.ball y r, ENNReal.ofReal (volumeDensity p y / 2) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y' in Metric.ball y r, ENNReal.ofReal (volumeDensity p y') :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y' hy' =>
          ENNReal.ofReal_le_ofReal (le_of_lt (hball hy').2)
    _ = μ (p '' Metric.ball y r) := (h.area _ Metric.isOpen_ball.measurableSet hsub).symm
    _ ≤ μ (p '' V) := measure_mono (Set.image_mono fun y' hy' => (hball hy').1.1)

lemma finiteAtFilter (h : GoodChart S μ p U W π) {x : Coordinates (n + 2)} (hx : x ∈ S ∩ W) :
    μ.FiniteAtFilter (𝓝[S] x) := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset h.isOpenU (h.right hx).1
  exact ⟨p '' K, h.image_mem_nhdsWithin hx (mem_interior_iff_mem_nhds.mp hxK),
    h.measure_image_lt_top hK hKU⟩

lemma measure_inter_pos (h : GoodChart S μ p U W π) {x : Coordinates (n + 2)} (hx : x ∈ S ∩ W)
    {B : Set (Coordinates (n + 2))} (hB : IsOpen B) (hxB : x ∈ B) : 0 < μ (S ∩ B) := by
  have hV : U ∩ p ⁻¹' B ∈ 𝓝 (π x) :=
    (h.contp.continuousOn.isOpen_inter_preimage h.isOpenU hB).mem_nhds
      ⟨(h.right hx).1, by simpa [(h.right hx).2] using hxB⟩
  refine (h.measure_image_pos (h.right hx).1 hV).trans_le (measure_mono ?_)
  rintro _ ⟨y, ⟨hyU, hyB⟩, rfl⟩
  exact ⟨(h.map_mem hyU).1, hyB⟩

end GoodChart

/-! First order chart independence -/

lemma tangentGrad_eq {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
    {p₁ p₂ : Coordinates n → Coordinates (n + 2)} {U₁ U₂ : Set (Coordinates n)}
    {W₁ W₂ : Set (Coordinates (n + 2))} {π₁ π₂ : Coordinates (n + 2) → Coordinates n}
    (h₁ : GoodChart S μ p₁ U₁ W₁ π₁) (h₂ : GoodChart S μ p₂ U₂ W₂ π₂)
    {a : Coordinates (n + 2) → ℝ} {y₁ y₂ : Coordinates n} (hy₁ : y₁ ∈ U₁) (hy₂ : y₂ ∈ U₂)
    (ha₂ : DifferentiableAt ℝ (a ∘ p₂) y₂) (hyy : p₁ y₁ = p₂ y₂) :
    fderiv ℝ p₁ y₁ (gradC p₁ (a ∘ p₁) y₁) = fderiv ℝ p₂ y₂ (gradC p₂ (a ∘ p₂) y₂) := by
  have hx : p₁ y₁ ∈ S ∩ W₂ := hyy ▸ h₂.map_mem hy₂
  have hφy : π₂ (p₁ y₁) = y₂ := by rw [hyy, h₂.left y₂ hy₂]
  have hev : ∀ᶠ y in 𝓝 y₁, p₂ (π₂ (p₁ y)) = p₁ y := by
    filter_upwards [(h₁.contp.continuousOn.isOpen_inter_preimage h₁.isOpenU h₂.isOpenW).mem_nhds
      ⟨hy₁, hx.2⟩] with y hy
    exact (h₂.right ⟨(h₁.map_mem hy.1).1, hy.2⟩).2
  have hp₁d : DifferentiableAt ℝ p₁ y₁ :=
    (h₁.contp.contDiffAt (h₁.isOpenU.mem_nhds hy₁)).differentiableAt (by norm_num)
  have hp₂d : DifferentiableAt ℝ p₂ ((π₂ ∘ p₁) y₁) := by
    rw [Function.comp_apply, hφy]
    exact (h₂.contp.contDiffAt (h₂.isOpenU.mem_nhds hy₂)).differentiableAt (by norm_num)
  have hπd : DifferentiableAt ℝ π₂ (p₁ y₁) :=
    (h₂.contπ.contDiffAt (h₂.isOpenW.mem_nhds hx.2)).differentiableAt one_ne_zero
  have hφd : DifferentiableAt ℝ (π₂ ∘ p₁) y₁ := hπd.comp y₁ hp₁d
  have hP : fderiv ℝ p₁ y₁ = (fderiv ℝ p₂ y₂).comp (fderiv ℝ (π₂ ∘ p₁) y₁) := by
    have he : p₁ =ᶠ[𝓝 y₁] p₂ ∘ (π₂ ∘ p₁) := hev.mono fun y hy => hy.symm
    rw [he.fderiv_eq, fderiv_comp y₁ hp₂d hφd, Function.comp_apply, hφy]
  have hα : fderiv ℝ (a ∘ p₁) y₁ =
      (fderiv ℝ (a ∘ p₂) y₂).comp (fderiv ℝ (π₂ ∘ p₁) y₁) := by
    have he : (a ∘ p₁) =ᶠ[𝓝 y₁] (a ∘ p₂) ∘ (π₂ ∘ p₁) :=
      hev.mono fun y hy => by simp [Function.comp, hy]
    have ha₂' : DifferentiableAt ℝ (a ∘ p₂) ((π₂ ∘ p₁) y₁) := by
      rw [Function.comp_apply, hφy]
      exact ha₂
    rw [he.fderiv_eq, fderiv_comp y₁ ha₂' hφd, Function.comp_apply, hφy]
  have hAinj : Function.Injective (fderiv ℝ (π₂ ∘ p₁) y₁) := by
    have h3 := h₁.inj y₁ hy₁
    rw [hP] at h3
    exact Function.Injective.of_comp (f := fderiv ℝ p₂ y₂) h3
  have hAsurj : Function.Surjective (fderiv ℝ (π₂ ∘ p₁) y₁) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ (π₂ ∘ p₁) y₁).toLinearMap)).mp hAinj
  rw [hP, ContinuousLinearMap.comp_apply]
  refine congrArg _ (eq_of_inner_eq (h₂.inj y₂ hy₂) fun v => ?_)
  obtain ⟨v', rfl⟩ := hAsurj v
  rw [gradC_inner (h₂.inj y₂ hy₂)]
  have h3 := gradC_inner (u := a ∘ p₁) (h₁.inj y₁ hy₁) v'
  rw [hP, hα] at h3
  simpa using h3

/-! The weak form of the Laplacian in a chart -/

/-- The chart Laplacian of a, as a function on the ambient space. -/
noncomputable def lapS {n : ℕ} (p : Coordinates n → Coordinates (n + 2))
    (π : Coordinates (n + 2) → Coordinates n) (a : Coordinates (n + 2) → ℝ)
    (x : Coordinates (n + 2)) : ℝ :=
  laplaceInCoordinates p (a ∘ p) (π x)

/-- The tangential gradient of a computed in a chart, as a function on the ambient space. -/
noncomputable def gradS {n : ℕ} (p : Coordinates n → Coordinates (n + 2))
    (π : Coordinates (n + 2) → Coordinates n) (a : Coordinates (n + 2) → ℝ)
    (x : Coordinates (n + 2)) : Coordinates (n + 2) :=
  fderiv ℝ p (π x) (gradC p (a ∘ p) (π x))

namespace GoodChart

variable {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
  {p : Coordinates n → Coordinates (n + 2)} {U : Set (Coordinates n)}
  {W : Set (Coordinates (n + 2))} {π : Coordinates (n + 2) → Coordinates n}

lemma green_chart (h : GoodChart S μ p U W π) (hS : IsCompact S)
    {a : Coordinates (n + 2) → ℝ} (ha : ContDiffOn ℝ 2 (a ∘ p) U)
    {Θ : Coordinates (n + 2) → ℝ} (hΘ : ContDiffOn ℝ 1 (Θ ∘ p) U)
    {T : Set (Coordinates (n + 2))} (hT : IsClosed T) (hTW : T ⊆ W)
    (hΘT : ∀ x ∈ S, x ∉ T → Θ x = 0) :
    IntegrableOn (fun y => volumeDensity p y * fderiv ℝ (Θ ∘ p) y (gradC p (a ∘ p) y)) U ∧
    ∫ x in S ∩ W, Θ x * laplaceInCoordinates p (a ∘ p) (π x) ∂μ =
      ∫ y in U, volumeDensity p y * fderiv ℝ (Θ ∘ p) y (gradC p (a ∘ p) y) := by
  have hK : IsCompact (π '' (S ∩ T)) := (hS.inter_right hT).image_of_continuousOn
    (h.contπ.continuousOn.mono (fun x hx => hTW hx.2))
  have hKU : π '' (S ∩ T) ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h.right ⟨hx.1, hTW hx.2⟩).1
  have h0 : ∀ y ∈ U, y ∉ π '' (S ∩ T) → (Θ ∘ p) y = 0 := by
    intro y hy hyK
    exact hΘT (p y) (h.map_mem hy).1 fun hpT => hyK ⟨p y, ⟨(h.map_mem hy).1, hpT⟩, h.left y hy⟩
  obtain ⟨-, hi, heq⟩ := chart_green h.isOpenU h.contp h.inj ha hK hKU hΘ h0
  refine ⟨hi, ?_⟩
  have hπc : ContinuousOn π (S ∩ W) := h.contπ.continuousOn.mono Set.inter_subset_right
  have hmaps : Set.MapsTo π (S ∩ W) U := fun x hx => (h.right hx).1
  have hc : ContinuousOn (fun x => Θ x * laplaceInCoordinates p (a ∘ p) (π x)) (S ∩ W) := by
    have h1 : ContinuousOn (fun x => (Θ ∘ p) (π x)) (S ∩ W) := hΘ.continuousOn.comp hπc hmaps
    have h2 : ContinuousOn (fun x => laplaceInCoordinates p (a ∘ p) (π x)) (S ∩ W) :=
      (continuousOn_laplace h.isOpenU h.contp h.inj ha).comp hπc hmaps
    exact (h1.mul h2).congr fun x hx => by simp [Function.comp, (h.right hx).2]
  rw [h.transfer hS.measurableSet hc, ← heq]
  refine setIntegral_congr_fun h.isOpenU.measurableSet fun y hy => ?_
  simp [Function.comp, h.left y hy]

lemma continuousOn_tangentGrad (h : GoodChart S μ p U W π)
    {a : Coordinates (n + 2) → ℝ} (ha : ContDiffOn ℝ 2 (a ∘ p) U) :
    ContinuousOn (fun y => fderiv ℝ p y (gradC p (a ∘ p) y)) U :=
  (h.contp.continuousOn_fderiv_of_isOpen h.isOpenU (by norm_num)).clm_apply
    (continuousOn_gradC h.isOpenU h.contp h.inj ha)

lemma green_ambient (h : GoodChart S μ p U W π) (hS : IsCompact S)
    {a : Coordinates (n + 2) → ℝ} (ha : ContDiffOn ℝ 2 (a ∘ p) U)
    {η : Coordinates (n + 2) → ℝ} (hη : ContDiff ℝ 1 η) (hηW : tsupport η ⊆ W) :
    ∫ x in S ∩ W, η x * lapS p π a x ∂μ =
      ∫ x in S ∩ W, fderiv ℝ η x (gradS p π a x) ∂μ := by
  unfold lapS gradS
  have hηp : ContDiffOn ℝ 1 (η ∘ p) U := hη.comp_contDiffOn (h.contp.of_le (by norm_num))
  obtain ⟨-, heq⟩ := h.green_chart hS ha hηp (isClosed_tsupport η) hηW
    (fun x _ hx => image_eq_zero_of_notMem_tsupport hx)
  rw [heq]
  have hπc : ContinuousOn π (S ∩ W) := h.contπ.continuousOn.mono Set.inter_subset_right
  have hmaps : Set.MapsTo π (S ∩ W) U := fun x hx => (h.right hx).1
  have hc : ContinuousOn
      (fun x => fderiv ℝ η x (fderiv ℝ p (π x) (gradC p (a ∘ p) (π x)))) (S ∩ W) := by
    have h1 : ContinuousOn (fun x => fderiv ℝ η x) (S ∩ W) :=
      (hη.continuous_fderiv one_ne_zero).continuousOn
    exact h1.clm_apply ((h.continuousOn_tangentGrad ha).comp hπc hmaps)
  rw [h.transfer hS.measurableSet hc]
  refine setIntegral_congr_fun h.isOpenU.measurableSet fun y hy => ?_
  have hpd : DifferentiableAt ℝ p y :=
    (h.contp.contDiffAt (h.isOpenU.mem_nhds hy)).differentiableAt (by norm_num)
  have hηd : DifferentiableAt ℝ η (p y) := (hη.differentiable one_ne_zero).differentiableAt
  simp only [fderiv_comp y hηd hpd, h.left y hy, ContinuousLinearMap.comp_apply]

end GoodChart

lemma integrableOn_compact_of_finite {n : ℕ} {μ : Measure (Coordinates (n + 2))}
    {K : Set (Coordinates (n + 2))} (hK : IsCompact K) (hμ : μ K < ⊤)
    {φ : Coordinates (n + 2) → ℝ} (hφ : ContinuousOn φ K) : IntegrableOn φ K μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact Integrable.mono' (integrable_const C) (hφ.aestronglyMeasurable hK.measurableSet)
    ((ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall fun x hx => hC x hx))

namespace GoodChart

variable {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
  {p : Coordinates n → Coordinates (n + 2)} {U : Set (Coordinates n)}
  {W : Set (Coordinates (n + 2))} {π : Coordinates (n + 2) → Coordinates n}

lemma continuousOn_lapS (h : GoodChart S μ p U W π) {a : Coordinates (n + 2) → ℝ}
    (ha : ContDiffOn ℝ 2 (a ∘ p) U) : ContinuousOn (lapS p π a) (S ∩ W) :=
  (continuousOn_laplace h.isOpenU h.contp h.inj ha).comp
    (h.contπ.continuousOn.mono Set.inter_subset_right) (fun _ hx => (h.right hx).1)

lemma continuousOn_gradS (h : GoodChart S μ p U W π) {a : Coordinates (n + 2) → ℝ}
    (ha : ContDiffOn ℝ 2 (a ∘ p) U) : ContinuousOn (gradS p π a) (S ∩ W) :=
  (h.continuousOn_tangentGrad ha).comp
    (h.contπ.continuousOn.mono Set.inter_subset_right) (fun _ hx => (h.right hx).1)

end GoodChart

/-! Second order chart independence -/

lemma lapS_not_lt {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
    {p₁ p₂ : Coordinates n → Coordinates (n + 2)} {U₁ U₂ : Set (Coordinates n)}
    {W₁ W₂ : Set (Coordinates (n + 2))} {π₁ π₂ : Coordinates (n + 2) → Coordinates n}
    (hS : IsCompact S) (hμS : μ S < ⊤)
    (h₁ : GoodChart S μ p₁ U₁ W₁ π₁) (h₂ : GoodChart S μ p₂ U₂ W₂ π₂)
    {a : Coordinates (n + 2) → ℝ} (ha₁ : ContDiffOn ℝ 2 (a ∘ p₁) U₁)
    (ha₂ : ContDiffOn ℝ 2 (a ∘ p₂) U₂) {x₀ : Coordinates (n + 2)}
    (hx₁ : x₀ ∈ S ∩ W₁) (hx₂ : x₀ ∈ S ∩ W₂) :
    ¬ (lapS p₁ π₁ a x₀ < lapS p₂ π₂ a x₀) := by
  intro hlt
  have hc₁ : ContinuousWithinAt (lapS p₁ π₁ a) S x₀ :=
    ((h₁.continuousOn_lapS ha₁) x₀ hx₁).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (h₁.isOpenW.mem_nhds hx₁.2)))
  have hc₂ : ContinuousWithinAt (lapS p₂ π₂ a) S x₀ :=
    ((h₂.continuousOn_lapS ha₂) x₀ hx₂).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (h₂.isOpenW.mem_nhds hx₂.2)))
  obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.mp (hc₁.eventually_lt hc₂ hlt)
  have hBopen : IsOpen (O ∩ (W₁ ∩ W₂)) := hO.inter (h₁.isOpenW.inter h₂.isOpenW)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hBopen x₀ ⟨hxO, hx₁.2, hx₂.2⟩
  let η : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hts : tsupport η ⊆ Metric.ball x₀ r := by
    rw [η.tsupport_eq]
    exact Metric.closedBall_subset_ball (show r / 2 < r by linarith)
  have hηW₁ : tsupport η ⊆ W₁ := fun x hx => (hball (hts hx)).2.1
  have hηW₂ : tsupport η ⊆ W₂ := fun x hx => (hball (hts hx)).2.2
  have hηc : ContDiff ℝ 1 η := η.contDiff
  have g₁ := h₁.green_ambient hS ha₁ hηc hηW₁
  have g₂ := h₂.green_ambient hS ha₂ hηc hηW₂
  have hQm : MeasurableSet (S ∩ (W₁ ∩ W₂)) :=
    hS.measurableSet.inter (h₁.isOpenW.inter h₂.isOpenW).measurableSet
  have hη0 : ∀ x ∈ S, x ∉ S ∩ (W₁ ∩ W₂) → x ∉ tsupport η := fun x hxS hxQ ht =>
    hxQ ⟨hxS, hηW₁ ht, hηW₂ ht⟩
  have r₁ : ∫ x in S ∩ W₁, η x * lapS p₁ π₁ a x ∂μ =
      ∫ x in S ∩ (W₁ ∩ W₂), η x * lapS p₁ π₁ a x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hS.measurableSet.inter h₁.isOpenW.measurableSet) (fun x hx => ⟨hx.1, hx.2.1⟩)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (hη0 x hx.1.1 hx.2)])
  have r₂ : ∫ x in S ∩ W₂, η x * lapS p₂ π₂ a x ∂μ =
      ∫ x in S ∩ (W₁ ∩ W₂), η x * lapS p₂ π₂ a x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hS.measurableSet.inter h₂.isOpenW.measurableSet) (fun x hx => ⟨hx.1, hx.2.2⟩)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (hη0 x hx.1.1 hx.2)])
  have r₃ : ∫ x in S ∩ W₁, fderiv ℝ η x (gradS p₁ π₁ a x) ∂μ =
      ∫ x in S ∩ (W₁ ∩ W₂), fderiv ℝ η x (gradS p₁ π₁ a x) ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hS.measurableSet.inter h₁.isOpenW.measurableSet) (fun x hx => ⟨hx.1, hx.2.1⟩)
      (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (hη0 x hx.1.1 hx.2)])
  have r₄ : ∫ x in S ∩ W₂, fderiv ℝ η x (gradS p₂ π₂ a x) ∂μ =
      ∫ x in S ∩ (W₁ ∩ W₂), fderiv ℝ η x (gradS p₂ π₂ a x) ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hS.measurableSet.inter h₂.isOpenW.measurableSet) (fun x hx => ⟨hx.1, hx.2.2⟩)
      (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (hη0 x hx.1.1 hx.2)])
  have r₅ : ∫ x in S ∩ (W₁ ∩ W₂), fderiv ℝ η x (gradS p₁ π₁ a x) ∂μ =
      ∫ x in S ∩ (W₁ ∩ W₂), fderiv ℝ η x (gradS p₂ π₂ a x) ∂μ := by
    refine setIntegral_congr_fun hQm fun x hx => ?_
    have hr₁ := h₁.right ⟨hx.1, hx.2.1⟩
    have hr₂ := h₂.right ⟨hx.1, hx.2.2⟩
    have hd : DifferentiableAt ℝ (a ∘ p₂) (π₂ x) :=
      (ha₂.contDiffAt (h₂.isOpenU.mem_nhds hr₂.1)).differentiableAt (by norm_num)
    have := tangentGrad_eq h₁ h₂ (a := a) hr₁.1 hr₂.1 hd (hr₁.2.trans hr₂.2.symm)
    simp only [gradS, this]
  have heqQ : ∫ x in S ∩ (W₁ ∩ W₂), η x * lapS p₁ π₁ a x ∂μ =
      ∫ x in S ∩ (W₁ ∩ W₂), η x * lapS p₂ π₂ a x ∂μ := by
    rw [← r₁, g₁, r₃, r₅, ← r₄, ← g₂, r₂]
  have hK : IsCompact (S ∩ Metric.closedBall x₀ (r / 2)) :=
    hS.inter_right Metric.isClosed_closedBall
  have hKQ : S ∩ Metric.closedBall x₀ (r / 2) ⊆ S ∩ (W₁ ∩ W₂) := fun x hx =>
    ⟨hx.1, (hball (Metric.closedBall_subset_ball (show r / 2 < r by linarith) hx.2)).2⟩
  have hμK : μ (S ∩ Metric.closedBall x₀ (r / 2)) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt hμS
  have hηK : ∀ x ∈ (S ∩ (W₁ ∩ W₂)) \ (S ∩ Metric.closedBall x₀ (r / 2)), η x = 0 := by
    rintro x ⟨hxQ, hxK⟩
    have hnb : x ∉ Metric.closedBall x₀ (r / 2) := fun hb => hxK ⟨hxQ.1, hb⟩
    rw [Metric.mem_closedBall, not_le] at hnb
    exact η.zero_of_le_dist (show r / 2 ≤ dist x x₀ from hnb.le)
  have hi₁ : IntegrableOn (fun x => η x * lapS p₁ π₁ a x) (S ∩ (W₁ ∩ W₂)) μ := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (integrableOn_compact_of_finite hK hμK
      (η.continuous.continuousOn.mul ((h₁.continuousOn_lapS ha₁).mono
        (fun x hx => ⟨hx.1, (hKQ hx).2.1⟩)))) hQm ?_
    intro x hx
    simp [hηK x hx]
  have hi₂ : IntegrableOn (fun x => η x * lapS p₂ π₂ a x) (S ∩ (W₁ ∩ W₂)) μ := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (integrableOn_compact_of_finite hK hμK
      (η.continuous.continuousOn.mul ((h₂.continuousOn_lapS ha₂).mono
        (fun x hx => ⟨hx.1, (hKQ hx).2.2⟩)))) hQm ?_
    intro x hx
    simp [hηK x hx]
  have hfun : (fun x => η x * (lapS p₂ π₂ a x - lapS p₁ π₁ a x)) =
      fun x => η x * lapS p₂ π₂ a x - η x * lapS p₁ π₁ a x := by
    funext x
    ring
  have hdiff : ∫ x in S ∩ (W₁ ∩ W₂), η x * (lapS p₂ π₂ a x - lapS p₁ π₁ a x) ∂μ = 0 := by
    rw [hfun, integral_sub hi₂ hi₁, heqQ, sub_self]
  have hnn : 0 ≤ᵐ[μ.restrict (S ∩ (W₁ ∩ W₂))]
      fun x => η x * (lapS p₂ π₂ a x - lapS p₁ π₁ a x) := by
    refine (ae_restrict_iff' hQm).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    by_cases hxb : x ∈ Metric.ball x₀ r
    · exact mul_nonneg η.nonneg (sub_nonneg.mpr (le_of_lt (hOS ⟨(hball hxb).1, hx.1⟩)))
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hxb (hts ht))
      simp [h0]
  have hint : IntegrableOn (fun x => η x * (lapS p₂ π₂ a x - lapS p₁ π₁ a x))
      (S ∩ (W₁ ∩ W₂)) μ := by
    rw [hfun]
    exact hi₂.sub hi₁
  have hpos : 0 < ∫ x in S ∩ (W₁ ∩ W₂), η x * (lapS p₂ π₂ a x - lapS p₁ π₁ a x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    refine (h₁.measure_inter_pos hx₁ Metric.isOpen_ball
      (Metric.mem_ball_self (show (0 : ℝ) < r / 4 by positivity))).trans_le (measure_mono ?_)
    rintro x ⟨hxS, hxb⟩
    have hxr : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hxb
    refine ⟨?_, hxS, (hball hxr).2⟩
    have h1 : η x = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
    have h2 : lapS p₁ π₁ a x < lapS p₂ π₂ a x := hOS ⟨(hball hxr).1, hxS⟩
    simp only [Function.mem_support, h1, one_mul]
    exact (sub_pos.mpr h2).ne'
  exact hpos.ne' hdiff

lemma lapS_eq {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
    {p₁ p₂ : Coordinates n → Coordinates (n + 2)} {U₁ U₂ : Set (Coordinates n)}
    {W₁ W₂ : Set (Coordinates (n + 2))} {π₁ π₂ : Coordinates (n + 2) → Coordinates n}
    (hS : IsCompact S) (hμS : μ S < ⊤)
    (h₁ : GoodChart S μ p₁ U₁ W₁ π₁) (h₂ : GoodChart S μ p₂ U₂ W₂ π₂)
    {a : Coordinates (n + 2) → ℝ} (ha₁ : ContDiffOn ℝ 2 (a ∘ p₁) U₁)
    (ha₂ : ContDiffOn ℝ 2 (a ∘ p₂) U₂) {x₀ : Coordinates (n + 2)}
    (hx₁ : x₀ ∈ S ∩ W₁) (hx₂ : x₀ ∈ S ∩ W₂) :
    lapS p₁ π₁ a x₀ = lapS p₂ π₂ a x₀ :=
  le_antisymm (not_lt.mp (lapS_not_lt hS hμS h₂ h₁ ha₂ ha₁ hx₂ hx₁))
    (not_lt.mp (lapS_not_lt hS hμS h₁ h₂ ha₁ ha₂ hx₁ hx₂))

/-! Globalisation -/

lemma continuousOn_of_local {n : ℕ} {α : Type*} [TopologicalSpace α]
    {S : Set (Coordinates (n + 2))} {φ : Coordinates (n + 2) → α}
    (h : ∀ x ∈ S, ∃ W : Set (Coordinates (n + 2)), IsOpen W ∧ x ∈ W ∧
      ∃ φ' : Coordinates (n + 2) → α, ContinuousOn φ' (S ∩ W) ∧ ∀ x' ∈ S ∩ W, φ x' = φ' x') :
    ContinuousOn φ S := by
  intro x hx
  obtain ⟨W, hW, hxW, φ', hφ', heq⟩ := h x hx
  exact ((hφ' x ⟨hx, hxW⟩).congr heq (heq x ⟨hx, hxW⟩)).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)))

lemma exists_partition {n : ℕ} {S : Set (Coordinates (n + 2))} (hS : IsCompact S) {ι : Type}
    (WW : ι → Set (Coordinates (n + 2))) (hW : ∀ i, IsOpen (WW i)) (hcov : S ⊆ ⋃ i, WW i) :
    ∃ (I₀ : Finset ι) (ψ : ι → Coordinates (n + 2) → ℝ), (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ WW i) ∧ ∀ x ∈ S, ∑ i ∈ I₀, ψ i x = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Coordinates (n + 2))
    hS.isClosed WW hW hcov
  have hfin : {i | (Function.support (f i) ∩ S).Nonempty}.Finite :=
    f.locallyFinite.finite_nonempty_inter_compact hS
  refine ⟨hfin.toFinset, fun i => f i, fun i => contMDiff_iff_contDiff.mp (f i).contMDiff,
    fun i => hf i, fun x hx => ?_⟩
  rw [← f.sum_eq_one hx]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  exact ⟨x, hi, hx⟩

namespace GoodChart

variable {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
  {p : Coordinates n → Coordinates (n + 2)} {U : Set (Coordinates n)}
  {W : Set (Coordinates (n + 2))} {π : Coordinates (n + 2) → Coordinates n}

lemma sum_fderiv_tangent (h : GoodChart S μ p U W π) {ι : Type} (I₀ : Finset ι)
    (ψ : ι → Coordinates (n + 2) → ℝ) (hψ : ∀ k, Differentiable ℝ (ψ k))
    (h1 : ∀ x ∈ S, ∑ k ∈ I₀, ψ k x = 1) {x : Coordinates (n + 2)} (hx : x ∈ S ∩ W)
    (w : Coordinates n) : ∑ k ∈ I₀, fderiv ℝ (ψ k) x (fderiv ℝ p (π x) w) = 0 := by
  obtain ⟨hzU, hpz⟩ := h.right hx
  have hpd : HasFDerivAt p (fderiv ℝ p (π x)) (π x) :=
    ((h.contp.contDiffAt (h.isOpenU.mem_nhds hzU)).differentiableAt (by norm_num)).hasFDerivAt
  have hk : ∀ k ∈ I₀, HasFDerivAt (fun y => ψ k (p y))
      ((fderiv ℝ (ψ k) x).comp (fderiv ℝ p (π x))) (π x) := fun k _ => by
    have h2 : HasFDerivAt (ψ k) (fderiv ℝ (ψ k) x) (p (π x)) := by
      rw [hpz]
      exact ((hψ k) x).hasFDerivAt
    exact h2.comp (π x) hpd
  have hsum : HasFDerivAt (fun y => ∑ k ∈ I₀, ψ k (p y))
      (∑ k ∈ I₀, (fderiv ℝ (ψ k) x).comp (fderiv ℝ p (π x))) (π x) := HasFDerivAt.fun_sum hk
  have hev : (fun y => ∑ k ∈ I₀, ψ k (p y)) =ᶠ[𝓝 (π x)] fun _ => (1 : ℝ) := by
    filter_upwards [h.isOpenU.mem_nhds hzU] with y hy
    exact h1 (p y) (h.map_mem hy).1
  have hzero : HasFDerivAt (fun y => ∑ k ∈ I₀, ψ k (p y))
      (0 : Coordinates n →L[ℝ] ℝ) (π x) :=
    (hasFDerivAt_const (1 : ℝ) (π x)).congr_of_eventuallyEq hev
  have h3 := congrArg (fun L : Coordinates n →L[ℝ] ℝ => L w) (hsum.unique hzero)
  simpa using h3

lemma continuousOn_of_comp (h : GoodChart S μ p U W π) {a : Coordinates (n + 2) → ℝ}
    (ha : ContinuousOn (a ∘ p) U) : ContinuousOn a (S ∩ W) :=
  (ha.comp (h.contπ.continuousOn.mono Set.inter_subset_right)
    (fun x hx => (h.right hx).1)).congr fun x hx => by simp [Function.comp, (h.right hx).2]

lemma green_pair (h : GoodChart S μ p U W π) (hS : IsCompact S)
    {a b : Coordinates (n + 2) → ℝ} (ha : ContDiffOn ℝ 2 (a ∘ p) U)
    (hb : ContDiffOn ℝ 2 (b ∘ p) U) {ψ : Coordinates (n + 2) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψW : tsupport ψ ⊆ W) :
    ∫ x in S ∩ W, (ψ x * b x) * lapS p π a x ∂μ - ∫ x in S ∩ W, (ψ x * a x) * lapS p π b x ∂μ =
      ∫ x in S ∩ W, (b x * fderiv ℝ ψ x (gradS p π a x) -
        a x * fderiv ℝ ψ x (gradS p π b x)) ∂μ := by
  have hψp : ContDiffOn ℝ 1 (ψ ∘ p) U := hψ.comp_contDiffOn (h.contp.of_le (by norm_num))
  have ha1 : ContDiffOn ℝ 1 (a ∘ p) U := ha.of_le (by norm_num)
  have hb1 : ContDiffOn ℝ 1 (b ∘ p) U := hb.of_le (by norm_num)
  have hΘb : ContDiffOn ℝ 1 ((fun x => ψ x * b x) ∘ p) U := hψp.mul hb1
  have hΘa : ContDiffOn ℝ 1 ((fun x => ψ x * a x) ∘ p) U := hψp.mul ha1
  obtain ⟨iab, eab⟩ := h.green_chart hS ha hΘb (isClosed_tsupport ψ) hψW
    (fun x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  obtain ⟨iba, eba⟩ := h.green_chart hS hb hΘa (isClosed_tsupport ψ) hψW
    (fun x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hc : ContinuousOn (fun x => b x * fderiv ℝ ψ x (gradS p π a x) -
      a x * fderiv ℝ ψ x (gradS p π b x)) (S ∩ W) := by
    have hdψ : ContinuousOn (fun x => fderiv ℝ ψ x) (S ∩ W) :=
      (hψ.continuous_fderiv one_ne_zero).continuousOn
    exact ((h.continuousOn_of_comp hb.continuousOn).mul
      (hdψ.clm_apply (h.continuousOn_gradS ha))).sub
      ((h.continuousOn_of_comp ha.continuousOn).mul (hdψ.clm_apply (h.continuousOn_gradS hb)))
  simp only [lapS]
  rw [eab, eba, ← integral_sub iab iba, h.transfer hS.measurableSet hc]
  refine setIntegral_congr_fun h.isOpenU.measurableSet fun y hy => ?_
  have hpd : DifferentiableAt ℝ p y :=
    (h.contp.contDiffAt (h.isOpenU.mem_nhds hy)).differentiableAt (by norm_num)
  have hψd : DifferentiableAt ℝ ψ (p y) := (hψ.differentiable one_ne_zero).differentiableAt
  have had : DifferentiableAt ℝ (a ∘ p) y :=
    (ha.contDiffAt (h.isOpenU.mem_nhds hy)).differentiableAt (by norm_num)
  have hbd : DifferentiableAt ℝ (b ∘ p) y :=
    (hb.contDiffAt (h.isOpenU.mem_nhds hy)).differentiableAt (by norm_num)
  have hψpd : DifferentiableAt ℝ (ψ ∘ p) y := hψd.comp y hpd
  have e1 : fderiv ℝ ((fun x => ψ x * b x) ∘ p) y =
      (ψ (p y)) • fderiv ℝ (b ∘ p) y + (b (p y)) • fderiv ℝ (ψ ∘ p) y := by
    have h4 : ((fun x => ψ x * b x) ∘ p) = fun y => (ψ ∘ p) y * (b ∘ p) y := rfl
    rw [h4, fderiv_fun_mul hψpd hbd]
    rfl
  have e2 : fderiv ℝ ((fun x => ψ x * a x) ∘ p) y =
      (ψ (p y)) • fderiv ℝ (a ∘ p) y + (a (p y)) • fderiv ℝ (ψ ∘ p) y := by
    have h4 : ((fun x => ψ x * a x) ∘ p) = fun y => (ψ ∘ p) y * (a ∘ p) y := rfl
    rw [h4, fderiv_fun_mul hψpd had]
    rfl
  have e3 : fderiv ℝ (ψ ∘ p) y = (fderiv ℝ ψ (p y)).comp (fderiv ℝ p y) :=
    fderiv_comp y hψd hpd
  have s1 : fderiv ℝ (b ∘ p) y (gradC p (a ∘ p) y) =
      inner ℝ (fderiv ℝ p y (gradC p (b ∘ p) y)) (fderiv ℝ p y (gradC p (a ∘ p) y)) :=
    (gradC_inner (h.inj y hy) _).symm
  have s2 : fderiv ℝ (a ∘ p) y (gradC p (b ∘ p) y) =
      inner ℝ (fderiv ℝ p y (gradC p (b ∘ p) y)) (fderiv ℝ p y (gradC p (a ∘ p) y)) := by
    rw [real_inner_comm]
    exact (gradC_inner (h.inj y hy) _).symm
  simp only [e1, e2, e3, gradS, h.left y hy, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, s1, s2]
  ring

end GoodChart

/-- The symmetric Green identity on a compact set covered by good charts. -/
theorem green_sym_of_goodCharts {n : ℕ} {S : Set (Coordinates (n + 2))}
    {μ : Measure (Coordinates (n + 2))} (hS : IsCompact S)
    {a b ga gb : Coordinates (n + 2) → ℝ}
    (hch : ∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (U : Set (Coordinates n))
      (W : Set (Coordinates (n + 2))) (π : Coordinates (n + 2) → Coordinates n),
      GoodChart S μ p U W π ∧ x ∈ W ∧ ContDiffOn ℝ 2 (a ∘ p) U ∧ ContDiffOn ℝ 2 (b ∘ p) U ∧
      lapS p π a x = ga x ∧ lapS p π b x = gb x) :
    ∫ x in S, ga x * b x ∂μ = ∫ x in S, a x * gb x ∂μ := by
  choose! P UU WW Pv hgood hxW haC hbC hga hgb using hch
  have hμS : μ S < ⊤ := hS.measure_lt_top_of_nhdsWithin fun x hx =>
    (hgood x hx).finiteAtFilter ⟨hx, hxW x hx⟩
  have hSm : MeasurableSet S := hS.measurableSet
  have hga' : ∀ x ∈ S, ∀ x' ∈ S ∩ WW x, ga x' = lapS (P x) (Pv x) a x' := fun x hx x' hx' => by
    rw [← hga x' hx'.1]
    exact lapS_eq hS hμS (hgood x' hx'.1) (hgood x hx) (haC x' hx'.1) (haC x hx)
      ⟨hx'.1, hxW x' hx'.1⟩ hx'
  have hgb' : ∀ x ∈ S, ∀ x' ∈ S ∩ WW x, gb x' = lapS (P x) (Pv x) b x' := fun x hx x' hx' => by
    rw [← hgb x' hx'.1]
    exact lapS_eq hS hμS (hgood x' hx'.1) (hgood x hx) (hbC x' hx'.1) (hbC x hx)
      ⟨hx'.1, hxW x' hx'.1⟩ hx'
  have hV : ∀ (c : Coordinates (n + 2) → ℝ), (∀ x ∈ S, ContDiffOn ℝ 2 (c ∘ P x) (UU x)) →
      ∀ x ∈ S, ∀ x' ∈ S ∩ WW x, gradS (P x') (Pv x') c x' = gradS (P x) (Pv x) c x' := by
    intro c hc x hx x' hx'
    have h1 := (hgood x' hx'.1).right ⟨hx'.1, hxW x' hx'.1⟩
    have h2 := (hgood x hx).right hx'
    have hd : DifferentiableAt ℝ (c ∘ P x) (Pv x x') :=
      ((hc x hx).contDiffAt ((hgood x hx).isOpenU.mem_nhds h2.1)).differentiableAt (by norm_num)
    exact tangentGrad_eq (hgood x' hx'.1) (hgood x hx) h1.1 h2.1 hd (h1.2.trans h2.2.symm)
  have hac : ContinuousOn a S := continuousOn_of_local fun x hx =>
    ⟨WW x, (hgood x hx).isOpenW, hxW x hx, a,
      (hgood x hx).continuousOn_of_comp (haC x hx).continuousOn, fun _ _ => rfl⟩
  have hbc : ContinuousOn b S := continuousOn_of_local fun x hx =>
    ⟨WW x, (hgood x hx).isOpenW, hxW x hx, b,
      (hgood x hx).continuousOn_of_comp (hbC x hx).continuousOn, fun _ _ => rfl⟩
  have hgac : ContinuousOn ga S := continuousOn_of_local fun x hx =>
    ⟨WW x, (hgood x hx).isOpenW, hxW x hx, lapS (P x) (Pv x) a,
      (hgood x hx).continuousOn_lapS (haC x hx), hga' x hx⟩
  have hgbc : ContinuousOn gb S := continuousOn_of_local fun x hx =>
    ⟨WW x, (hgood x hx).isOpenW, hxW x hx, lapS (P x) (Pv x) b,
      (hgood x hx).continuousOn_lapS (hbC x hx), hgb' x hx⟩
  have hVac : ContinuousOn (fun x => gradS (P x) (Pv x) a x) S := continuousOn_of_local fun x hx =>
    ⟨WW x, (hgood x hx).isOpenW, hxW x hx, gradS (P x) (Pv x) a,
      (hgood x hx).continuousOn_gradS (haC x hx), hV a haC x hx⟩
  have hVbc : ContinuousOn (fun x => gradS (P x) (Pv x) b x) S := continuousOn_of_local fun x hx =>
    ⟨WW x, (hgood x hx).isOpenW, hxW x hx, gradS (P x) (Pv x) b,
      (hgood x hx).continuousOn_gradS (hbC x hx), hV b hbC x hx⟩
  obtain ⟨I₀, ψ, hψc, hψW, hψ1⟩ := exists_partition hS (fun i : S => WW i.1)
    (fun i => (hgood i.1 i.2).isOpenW) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW x hx⟩)
  have hψ1' : ∀ k, ContDiff ℝ 1 (ψ k) := fun k => (hψc k).of_le (by exact_mod_cast le_top)
  have hchart : ∀ k : S, ∫ x in S, ψ k x * (ga x * b x) ∂μ - ∫ x in S, ψ k x * (a x * gb x) ∂μ =
      ∫ x in S, (b x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) a x) -
        a x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) b x)) ∂μ := by
    intro k
    have hk := hgood k.1 k.2
    have key := hk.green_pair hS (haC k.1 k.2) (hbC k.1 k.2) (hψ1' k) (hψW k)
    have hnt : ∀ x ∈ S \ (S ∩ WW k.1), x ∉ tsupport (ψ k) := fun x hx ht =>
      hx.2 ⟨hx.1, hψW k ht⟩
    have c1 : ∫ x in S, ψ k x * (ga x * b x) ∂μ =
        ∫ x in S ∩ WW k.1, (ψ k x * b x) * lapS (P k.1) (Pv k.1) a x ∂μ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm Set.inter_subset_left
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (hnt x hx)])]
      refine setIntegral_congr_fun (hSm.inter hk.isOpenW.measurableSet) fun x hx => ?_
      simp only [hga' k.1 k.2 x hx]
      ring
    have c2 : ∫ x in S, ψ k x * (a x * gb x) ∂μ =
        ∫ x in S ∩ WW k.1, (ψ k x * a x) * lapS (P k.1) (Pv k.1) b x ∂μ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm Set.inter_subset_left
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (hnt x hx)])]
      refine setIntegral_congr_fun (hSm.inter hk.isOpenW.measurableSet) fun x hx => ?_
      simp only [hgb' k.1 k.2 x hx]
      ring
    have c3 : ∫ x in S, (b x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) a x) -
        a x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) b x)) ∂μ =
        ∫ x in S ∩ WW k.1, (b x * fderiv ℝ (ψ k) x (gradS (P k.1) (Pv k.1) a x) -
          a x * fderiv ℝ (ψ k) x (gradS (P k.1) (Pv k.1) b x)) ∂μ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm Set.inter_subset_left
        (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (hnt x hx)])]
      refine setIntegral_congr_fun (hSm.inter hk.isOpenW.measurableSet) fun x hx => ?_
      simp only [hV a haC k.1 k.2 x hx, hV b hbC k.1 k.2 x hx]
    rw [c1, c2, c3]
    exact key
  have hint1 : ∀ k : S, IntegrableOn (fun x => ψ k x * (ga x * b x)) S μ := fun k =>
    integrableOn_compact_of_finite hS hμS ((hψc k).continuous.continuousOn.mul (hgac.mul hbc))
  have hint2 : ∀ k : S, IntegrableOn (fun x => ψ k x * (a x * gb x)) S μ := fun k =>
    integrableOn_compact_of_finite hS hμS ((hψc k).continuous.continuousOn.mul (hac.mul hgbc))
  have hint3 : ∀ k : S, IntegrableOn (fun x => b x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) a x) -
      a x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) b x)) S μ := fun k => by
    have hdψ : ContinuousOn (fun x => fderiv ℝ (ψ k) x) S :=
      ((hψ1' k).continuous_fderiv one_ne_zero).continuousOn
    exact integrableOn_compact_of_finite hS hμS
      ((hbc.mul (hdψ.clm_apply hVac)).sub (hac.mul (hdψ.clm_apply hVbc)))
  have hsum1 : ∑ k ∈ I₀, ∫ x in S, ψ k x * (ga x * b x) ∂μ = ∫ x in S, ga x * b x ∂μ := by
    rw [← integral_finsetSum _ fun k _ => hint1 k]
    refine setIntegral_congr_fun hSm fun x hx => ?_
    rw [← Finset.sum_mul, hψ1 x hx, one_mul]
  have hsum2 : ∑ k ∈ I₀, ∫ x in S, ψ k x * (a x * gb x) ∂μ = ∫ x in S, a x * gb x ∂μ := by
    rw [← integral_finsetSum _ fun k _ => hint2 k]
    refine setIntegral_congr_fun hSm fun x hx => ?_
    rw [← Finset.sum_mul, hψ1 x hx, one_mul]
  have hsum3 : ∑ k ∈ I₀, ∫ x in S, (b x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) a x) -
      a x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) b x)) ∂μ = 0 := by
    rw [← integral_finsetSum _ fun k _ => hint3 k]
    have hz : Set.EqOn (fun x => ∑ k ∈ I₀, (b x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) a x) -
        a x * fderiv ℝ (ψ k) x (gradS (P x) (Pv x) b x))) (fun _ => (0 : ℝ)) S := by
      intro x hx
      have t1 := (hgood x hx).sum_fderiv_tangent I₀ ψ
        (fun k => (hψ1' k).differentiable one_ne_zero) hψ1 ⟨hx, hxW x hx⟩
        (gradC (P x) (a ∘ P x) (Pv x x))
      have t2 := (hgood x hx).sum_fderiv_tangent I₀ ψ
        (fun k => (hψ1' k).differentiable one_ne_zero) hψ1 ⟨hx, hxW x hx⟩
        (gradC (P x) (b ∘ P x) (Pv x x))
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, gradS, t1, t2]
      ring
    rw [setIntegral_congr_fun hSm hz]
    simp
  have hfinal := Finset.sum_congr (s₁ := I₀) rfl (fun k _ => hchart k)
  rw [Finset.sum_sub_distrib, hsum1, hsum2, hsum3] at hfinal
  linarith

/-! Construction of good charts -/

lemma exists_prechart {n : ℕ} {p : Coordinates n → Coordinates (n + 2)} {z : Coordinates n}
    (hp : ContDiffAt ℝ ∞ p z) (hinj : Function.Injective (fderiv ℝ p z)) :
    ∃ (U : Set (Coordinates n)) (W : Set (Coordinates (n + 2)))
      (π : Coordinates (n + 2) → Coordinates n), IsOpen U ∧ IsOpen W ∧ z ∈ U ∧
      (∀ y ∈ U, ContDiffAt ℝ 2 p y) ∧ (∀ y ∈ U, Function.Injective (fderiv ℝ p y)) ∧
      (∀ y ∈ U, p y ∈ W) ∧ ContDiffOn ℝ 1 π W ∧ ∀ y ∈ U, π (p y) = y := by
  have hp2 : ContDiffAt ℝ 2 p z := hp.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨g, hg⟩ := (fderiv ℝ p z).toLinearMap.exists_leftInverse_of_injective
    ((fderiv ℝ p z).ker_eq_bot_of_injective hinj)
  let Λ : Coordinates (n + 2) →L[ℝ] Coordinates n := LinearMap.toContinuousLinearMap g
  have hΛ : Λ.comp (fderiv ℝ p z) = ContinuousLinearMap.id ℝ (Coordinates n) := by
    ext1 v
    have := LinearMap.congr_fun hg v
    simpa [Λ] using this
  have hpd : HasFDerivAt p (fderiv ℝ p z) z := (hp2.differentiableAt (by norm_num)).hasFDerivAt
  have hqd : HasFDerivAt (Λ ∘ p) ((ContinuousLinearEquiv.refl ℝ (Coordinates n) :
      Coordinates n ≃L[ℝ] Coordinates n) : Coordinates n →L[ℝ] Coordinates n) z := by
    have h1 := Λ.hasFDerivAt.comp z hpd
    rw [hΛ] at h1
    exact h1
  have hqc : ContDiffAt ℝ 2 (Λ ∘ p) z := Λ.contDiff.contDiffAt.comp z hp2
  obtain ⟨ρ, hρc, hρl⟩ : ∃ ρ : Coordinates n → Coordinates n,
      ContDiffAt ℝ 2 ρ ((Λ ∘ p) z) ∧ ∀ᶠ y in 𝓝 z, ρ ((Λ ∘ p) y) = y :=
    ⟨hqc.localInverse hqd (by norm_num), hqc.to_localInverse hqd (by norm_num),
      (hqc.hasStrictFDerivAt' hqd (by norm_num)).eventually_left_inverse⟩
  have hT₁ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 p y := hp2.eventually (by simp)
  have hT₃ : ∀ᶠ y in 𝓝 z, Function.Injective (fderiv ℝ p y) := by
    have hc : ContinuousAt (fderiv ℝ p) z :=
      (hp2.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact hc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have hρev : ∀ᶠ w in 𝓝 ((Λ ∘ p) z), ContDiffAt ℝ 2 ρ w := hρc.eventually (by simp)
  obtain ⟨R, hRsub, hRo, hzR⟩ := mem_nhds_iff.mp hρev
  have hWo : IsOpen (Λ ⁻¹' R) := hRo.preimage Λ.continuous
  have hT₅ : ∀ᶠ y in 𝓝 z, p y ∈ Λ ⁻¹' R :=
    hp2.continuousAt.eventually (hWo.mem_nhds hzR)
  have hN : {y | ContDiffAt ℝ 2 p y ∧ ρ ((Λ ∘ p) y) = y ∧ Function.Injective (fderiv ℝ p y) ∧
      p y ∈ Λ ⁻¹' R} ∈ 𝓝 z := by
    filter_upwards [hT₁, hρl, hT₃, hT₅] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨U, hUN, hUo, hzU⟩ := mem_nhds_iff.mp hN
  refine ⟨U, Λ ⁻¹' R, ρ ∘ Λ, hUo, hWo, hzU, fun y hy => (hUN hy).1, fun y hy => (hUN hy).2.2.1,
    fun y hy => (hUN hy).2.2.2, ?_, fun y hy => (hUN hy).2.1⟩
  have h1 : ContDiffOn ℝ 1 ρ R := fun w hw =>
    ((show ContDiffAt ℝ 2 ρ w from hRsub hw).of_le (by norm_num)).contDiffWithinAt
  exact h1.comp Λ.contDiff.contDiffOn (fun x' hx' => hx')

lemma exists_goodChart {n : ℕ} {S : Set (Coordinates (n + 2))}
    {μ : Measure (Coordinates (n + 2))} {p : Coordinates n → Coordinates (n + 2)}
    {z : Coordinates n} {x : Coordinates (n + 2)} (hpz : p z = x)
    (hmap : Filter.map p (𝓝 z) = 𝓝[S] x) (hp : ContDiffAt ℝ ∞ p z)
    (hinj : Function.Injective (fderiv ℝ p z))
    (harea : ∃ r > 0, ∀ A, MeasurableSet A → A ⊆ Metric.ball z r →
      μ (p '' A) = ∫⁻ y in A, ENNReal.ofReal (volumeDensity p y))
    {T : Set (Coordinates n)} (hT : T ∈ 𝓝 z) :
    ∃ (U : Set (Coordinates n)) (W : Set (Coordinates (n + 2)))
      (π : Coordinates (n + 2) → Coordinates n),
      GoodChart S μ p U W π ∧ z ∈ U ∧ U ⊆ T ∧ x ∈ W ∧ π x = z := by
  obtain ⟨U₁, W₁, π, hU₁o, hW₁o, hzU₁, hpU₁, hinjU₁, hpW₁, hπc, hleft⟩ :=
    exists_prechart hp hinj
  have hT₄ : ∀ᶠ y in 𝓝 z, p y ∈ S := by
    have h1 : S ∈ Filter.map p (𝓝 z) := by
      rw [hmap]
      exact self_mem_nhdsWithin
    exact h1
  obtain ⟨r, hr, har⟩ := harea
  have hN : {y | y ∈ U₁ ∧ p y ∈ S ∧ y ∈ Metric.ball z r ∧ y ∈ T} ∈ 𝓝 z := by
    filter_upwards [hU₁o.mem_nhds hzU₁, hT₄, Metric.ball_mem_nhds z hr, hT] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨U₀, hU₀N, hU₀o, hzU₀⟩ := mem_nhds_iff.mp hN
  have himg : p '' U₀ ∈ 𝓝[S] x := by
    rw [← hmap]
    exact Filter.image_mem_map (hU₀o.mem_nhds hzU₀)
  obtain ⟨O, hOo, hxO, hOS⟩ := mem_nhdsWithin.mp himg
  have hpU₀ : ContDiffOn ℝ 2 p U₀ := fun y hy => (hpU₁ y (hU₀N hy).1).contDiffWithinAt
  have hWo : IsOpen (O ∩ W₁) := hOo.inter hW₁o
  have hxW : x ∈ O ∩ W₁ := ⟨hxO, by rw [← hpz]; exact hpW₁ z hzU₁⟩
  refine ⟨U₀ ∩ p ⁻¹' (O ∩ W₁), O ∩ W₁, π, ?_, ?_, ?_, hxW, ?_⟩
  · exact
    { isOpenU := hpU₀.continuousOn.isOpen_inter_preimage hU₀o hWo
      isOpenW := hWo
      contp := hpU₀.mono Set.inter_subset_left
      inj := fun y hy => hinjU₁ y (hU₀N hy.1).1
      img := by
        apply Set.Subset.antisymm
        · rintro _ ⟨y, hy, rfl⟩
          exact ⟨(hU₀N hy.1).2.1, hy.2⟩
        · rintro x' ⟨hx'S, hx'W⟩
          obtain ⟨y, hy, rfl⟩ := hOS ⟨hx'W.1, hx'S⟩
          exact ⟨y, ⟨hy, hx'W⟩, rfl⟩
      contπ := hπc.mono Set.inter_subset_right
      left := fun y hy => hleft y (hU₀N hy.1).1
      area := fun A hA hAU => har A hA (fun y hy => (hU₀N (hAU hy).1).2.2.1) }
  · exact ⟨hzU₀, by rw [Set.mem_preimage, hpz]; exact hxW⟩
  · exact fun y hy => (hU₀N hy.1).2.2.2
  · rw [← hpz]
    exact hleft z hzU₁

/-! The Green identity for a measure with the chart density property -/

theorem green_sym {n : ℕ} {S : Set (Coordinates (n + 2))} {μ : Measure (Coordinates (n + 2))}
    (hS : IsCompact S)
    (harea : ∀ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
      ContDiffAt ℝ ∞ p z → Function.Injective (fderiv ℝ p z) →
      ∃ r > 0, ∀ A, MeasurableSet A → A ⊆ Metric.ball z r →
        μ (p '' A) = ∫⁻ y in A, ENNReal.ofReal (volumeDensity p y))
    {a b ga gb : Coordinates (n + 2) → ℝ}
    (hch : ∀ x ∈ S, ∃ (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n),
      p z = x ∧ Filter.map p (𝓝 z) = 𝓝[S] x ∧ ContDiffAt ℝ ∞ p z ∧
      Function.Injective (fderiv ℝ p z) ∧ ContDiffAt ℝ ∞ (a ∘ p) z ∧ ContDiffAt ℝ ∞ (b ∘ p) z ∧
      laplaceInCoordinates p (a ∘ p) z = ga x ∧ laplaceInCoordinates p (b ∘ p) z = gb x) :
    ∫ x in S, ga x * b x ∂μ = ∫ x in S, a x * gb x ∂μ := by
  refine green_sym_of_goodCharts hS fun x hx => ?_
  obtain ⟨p, z, hpz, hmap, hp, hinj, hac, hbc, hla, hlb⟩ := hch x hx
  have ha2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 (a ∘ p) y :=
    (hac.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
  have hb2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 (b ∘ p) y :=
    (hbc.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
  obtain ⟨U, W, π, hgood, hzU, hUT, hxW, hπx⟩ := exists_goodChart (S := S) (μ := μ) hpz hmap hp
    hinj (harea p z hp hinj) (Filter.inter_mem ha2 hb2)
  refine ⟨p, U, W, π, hgood, hxW,
    fun y hy => (show ContDiffAt ℝ 2 (a ∘ p) y from (hUT hy).1).contDiffWithinAt,
    fun y hy => (show ContDiffAt ℝ 2 (b ∘ p) y from (hUT hy).2).contDiffWithinAt, ?_, ?_⟩
  · simp only [lapS, hπx]
    exact hla
  · simp only [lapS, hπx]
    exact hlb

lemma laplace_const {n : ℕ} (p : Coordinates n → Coordinates (n + 2)) (c : ℝ)
    (z : Coordinates n) : laplaceInCoordinates p (fun _ => c) z = 0 := by
  simp [laplaceInCoordinates]

lemma integral_hausdorff_of_euclidean {n : ℕ} (S : Set (Coordinates (n + 2)))
    (φ ψ : Coordinates (n + 2) → ℝ)
    (h : ∫ x in S, φ x ∂(μHE[n] : Measure (Coordinates (n + 2))) =
      ∫ x in S, ψ x ∂(μHE[n] : Measure (Coordinates (n + 2)))) :
    ∫ x in S, φ x ∂(Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))) =
      ∫ x in S, ψ x ∂(Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates (n + 2))) := by
  rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at h
  have hc := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  simp only [NNReal.smul_def, smul_eq_mul] at h
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.mpr hc) h

/-! The area formula -/

lemma linear_area {n : ℕ} (L : Coordinates n →L[ℝ] Coordinates (n + 2))
    (hL : Function.Injective L) (A : Set (Coordinates n)) :
    (μHE[n] : Measure (Coordinates (n + 2))) (L '' A) =
      ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin n =>
        inner ℝ (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))))) * volume A := by
  classical
  have hT : Module.finrank ℝ (LinearMap.range L.toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hL, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin n) ℝ (LinearMap.range L.toLinearMap) :=
    (stdOrthonormalBasis ℝ (LinearMap.range L.toLinearMap)).reindex (finCongr hT)
  let L' : Coordinates n →ₗ[ℝ] (LinearMap.range L.toLinearMap) := L.toLinearMap.rangeRestrict
  let M : Coordinates n →ₗ[ℝ] Coordinates n := b.repr.toLinearEquiv.toLinearMap ∘ₗ L'
  have hsub : ∀ t : Set (LinearMap.range L.toLinearMap),
      (μHE[n] : Measure (Coordinates (n + 2))) (Subtype.val '' t) =
        (μHE[n] : Measure (LinearMap.range L.toLinearMap)) t :=
    fun t => isometry_subtype_coe.euclideanHausdorffMeasure_image _
  have h1 : L '' A = Subtype.val '' (L' '' A) := by
    rw [Set.image_image]
    rfl
  have h2 : (M : Coordinates n → Coordinates n) '' A = b.repr '' (L' '' A) := by
    rw [Set.image_image]
    rfl
  have h3 : (μHE[n] : Measure (Coordinates (n + 2))) (L '' A) =
      volume ((M : Coordinates n → Coordinates n) '' A) := by
    rw [h1, hsub, h2, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
      b.repr.isometry.euclideanHausdorffMeasure_image]
  have hG : (fun i j : Fin n => inner ℝ (L (EuclideanSpace.single i 1))
      (L (EuclideanSpace.single j 1))) =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis M).transpose *
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis M) := by
    ext i j
    have e1 : inner ℝ (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)) =
        inner ℝ (M (EuclideanSpace.single i 1)) (M (EuclideanSpace.single j 1)) := by
      show _ = inner ℝ (b.repr (L' (EuclideanSpace.single i 1)))
        (b.repr (L' (EuclideanSpace.single j 1)))
      rw [LinearIsometryEquiv.inner_map_map]
      rfl
    have e2 : ∀ k l : Fin n, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis M) k l = (M (EuclideanSpace.single l 1)) k := by
      intro k l
      simp [LinearMap.toMatrix_apply]
    rw [e1, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, e2, e2, Real.inner_apply]
  have hdet : Real.sqrt (Matrix.det (fun i j : Fin n =>
      inner ℝ (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)))) =
      |LinearMap.det M| := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs,
      LinearMap.det_toMatrix]
  rw [h3, Measure.addHaar_image_linearMap, hdet]

lemma euclideanHausdorff_image_le {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0} {f : X → Y}
    {s : Set X} (h : LipschitzOnWith K f s) (d : ℕ) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) s := by
  have h1 := h.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at h1
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s) := mul_le_mul_right h1 _
    _ = _ := by ring

lemma image_compare {n : ℕ} {p : Coordinates n → Coordinates (n + 2)}
    {L : Coordinates n →L[ℝ] Coordinates (n + 2)} {Λ' : Coordinates (n + 2) →L[ℝ] Coordinates n}
    (hΛ : ∀ v, Λ' (L v) = v) {π : Coordinates (n + 2) → Coordinates n} {s : Set (Coordinates n)}
    (hπ : ∀ a ∈ s, π (p a) = a) {c : ℝ≥0} (happ : ApproximatesLinearOn p L s c) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hc : c * ‖Λ'‖₊ ≤ ε / 2) {A : Set (Coordinates n)} (hA : A ⊆ s) :
    (μHE[n] : Measure (Coordinates (n + 2))) (p '' A) ≤
      (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n * (μHE[n] : Measure (Coordinates (n + 2))) (L '' A) ∧
    (μHE[n] : Measure (Coordinates (n + 2))) (L '' A) ≤
      (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n * (μHE[n] : Measure (Coordinates (n + 2))) (p '' A) := by
  have hc' : (c : ℝ) * ‖Λ'‖ ≤ ε / 2 := by exact_mod_cast hc
  have hε' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε
  have hε0 : (0 : ℝ) ≤ ε := ε.coe_nonneg
  have key : ∀ a ∈ A, ∀ a' ∈ A, ‖p a - p a'‖ ≤ (1 + ε) * ‖L a - L a'‖ ∧
      ‖L a - L a'‖ ≤ (1 + ε) * ‖p a - p a'‖ := by
    intro a ha a' ha'
    have h1 := happ a (hA ha) a' (hA ha')
    rw [map_sub] at h1
    have h2 : ‖a - a'‖ ≤ ‖Λ'‖ * ‖L a - L a'‖ := by
      have h := Λ'.le_opNorm (L a - L a')
      rwa [map_sub, hΛ, hΛ] at h
    have h3 : (c : ℝ) * ‖a - a'‖ ≤ ε / 2 * ‖L a - L a'‖ := by
      calc (c : ℝ) * ‖a - a'‖ ≤ c * (‖Λ'‖ * ‖L a - L a'‖) :=
            mul_le_mul_of_nonneg_left h2 c.coe_nonneg
        _ = (c * ‖Λ'‖) * ‖L a - L a'‖ := by ring
        _ ≤ ε / 2 * ‖L a - L a'‖ := mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
    have h4 : ‖p a - p a'‖ ≤ ‖p a - p a' - (L a - L a')‖ + ‖L a - L a'‖ := by
      have h := norm_add_le (p a - p a' - (L a - L a')) (L a - L a')
      simpa using h
    have h5 : ‖L a - L a'‖ ≤ ‖p a - p a' - (L a - L a')‖ + ‖p a - p a'‖ := by
      have h := norm_sub_le (p a - p a') (p a - p a' - (L a - L a'))
      simpa [add_comm] using h
    have hD : 0 ≤ ‖L a - L a'‖ := norm_nonneg _
    have hP : 0 ≤ ‖p a - p a'‖ := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith [mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε')) hD, mul_nonneg hε0 hP]
  have hlip1 : LipschitzOnWith (1 + ε) (p ∘ Λ') (L '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    simp only [Function.comp, hΛ, dist_eq_norm]
    exact_mod_cast (key a ha a' ha').1
  have hlip2 : LipschitzOnWith (1 + ε) (L ∘ π) (p '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    simp only [Function.comp, hπ a (hA ha), hπ a' (hA ha'), dist_eq_norm]
    exact_mod_cast (key a ha a' ha').2
  have e1 : (p ∘ Λ') '' (L '' A) = p '' A := by
    rw [Set.image_image]
    exact Set.image_congr fun a _ => by simp [Function.comp, hΛ]
  have e2 : (L ∘ π) '' (p '' A) = L '' A := by
    rw [Set.image_image]
    exact Set.image_congr fun a ha => by simp [Function.comp, hπ a (hA ha)]
  constructor
  · have h := euclideanHausdorff_image_le hlip1 n
    rwa [e1] at h
  · have h := euclideanHausdorff_image_le hlip2 n
    rwa [e2] at h

lemma density_eq {n : ℕ} {p : Coordinates n → Coordinates (n + 2)} {y : Coordinates n}
    (hpy : HasStrictFDerivAt p (fderiv ℝ p y) y) (hinjy : Function.Injective (fderiv ℝ p y))
    {π : Coordinates (n + 2) → Coordinates n} {N : Set (Coordinates n)} (hN : N ∈ 𝓝 y)
    (hleft : ∀ a ∈ N, π (p a) = a) {ν : Measure (Coordinates n)}
    (hν : ∀ ρ : ℝ, Metric.closedBall y ρ ⊆ N → ν (Metric.closedBall y ρ) =
      (μHE[n] : Measure (Coordinates (n + 2))) (p '' Metric.closedBall y ρ))
    {D : ℝ≥0∞} (hD : Filter.Tendsto (fun ρ : ℝ => ν (Metric.closedBall y ρ) /
      volume (Metric.closedBall y ρ)) (𝓝[>] 0) (𝓝 D)) :
    D = ENNReal.ofReal (volumeDensity p y) := by
  obtain ⟨g, hg⟩ := (fderiv ℝ p y).toLinearMap.exists_leftInverse_of_injective
    ((fderiv ℝ p y).ker_eq_bot_of_injective hinjy)
  let Λ' : Coordinates (n + 2) →L[ℝ] Coordinates n := LinearMap.toContinuousLinearMap g
  have hΛ : ∀ v, Λ' (fderiv ℝ p y v) = v := by
    intro v
    have := LinearMap.congr_fun hg v
    simpa [Λ'] using this
  have hlin : ∀ A : Set (Coordinates n),
      (μHE[n] : Measure (Coordinates (n + 2))) (fderiv ℝ p y '' A) =
        ENNReal.ofReal (volumeDensity p y) * volume A :=
    fun A => linear_area (fderiv ℝ p y) hinjy A
  have hbound : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      D ≤ (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n * ENNReal.ofReal (volumeDensity p y) ∧
      ENNReal.ofReal (volumeDensity p y) ≤ (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n * D := by
    intro ε hε0 hε1
    have hcpos : 0 < ε / 2 / (‖Λ'‖₊ + 1) := by positivity
    have hcΛ : ε / 2 / (‖Λ'‖₊ + 1) * ‖Λ'‖₊ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div]
      exact NNReal.div_le_of_le_mul (mul_le_mul_right le_self_add _)
    obtain ⟨s, hs, happ⟩ := hpy.approximates_deriv_on_nhds (Or.inr hcpos)
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hN)
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ν (Metric.closedBall y ρ) / volume (Metric.closedBall y ρ) ≤
          (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n * ENNReal.ofReal (volumeDensity p y) ∧
        ENNReal.ofReal (volumeDensity p y) ≤ (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n *
          (ν (Metric.closedBall y ρ) / volume (Metric.closedBall y ρ)) := by
      filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
      have hsub : Metric.closedBall y ρ ⊆ s ∩ N :=
        (Metric.closedBall_subset_ball hρ.2).trans hball
      have hcmp := image_compare (n := n) hΛ (fun a ha => hleft a ha.2)
        (happ.mono_set Set.inter_subset_left) hε1 hcΛ hsub
      rw [hlin] at hcmp
      have hV0 : volume (Metric.closedBall y ρ) ≠ 0 :=
        (Metric.measure_closedBall_pos volume y hρ.1).ne'
      have hVt : volume (Metric.closedBall y ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
      rw [hν ρ (hsub.trans Set.inter_subset_right)]
      constructor
      · refine ENNReal.div_le_of_le_mul ?_
        rw [mul_assoc]
        exact hcmp.1
      · rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt)]
        exact hcmp.2
    constructor
    · exact le_of_tendsto hD (hev.mono fun ρ h => h.1)
    · exact ge_of_tendsto (ENNReal.Tendsto.const_mul hD
        (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))) (hev.mono fun ρ h => h.2)
  have hg : Filter.Tendsto (fun ε : ℝ≥0 => (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun ε : ℝ≥0 => (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n) :=
      (ENNReal.continuous_pow n).comp
        (ENNReal.continuous_coe.comp (continuous_const.add continuous_id))
    have h1 := hcont.tendsto 0
    simp only [add_zero, ENNReal.coe_one, one_pow] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev01 : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  apply le_antisymm
  · have h1 : Filter.Tendsto (fun ε : ℝ≥0 => (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n *
        ENNReal.ofReal (volumeDensity p y)) (𝓝[>] 0)
        (𝓝 (1 * ENNReal.ofReal (volumeDensity p y))) :=
      ENNReal.Tendsto.mul_const hg (Or.inl one_ne_zero)
    rw [one_mul] at h1
    exact ge_of_tendsto h1 (hev01.mono fun ε hε => (hbound ε hε.1 hε.2).1)
  · have h1 : Filter.Tendsto (fun ε : ℝ≥0 => (((1 + ε : ℝ≥0) : ℝ≥0∞)) ^ n * D) (𝓝[>] 0)
        (𝓝 (1 * D)) := ENNReal.Tendsto.mul_const hg (Or.inl one_ne_zero)
    rw [one_mul] at h1
    exact ge_of_tendsto h1 (hev01.mono fun ε hε => (hbound ε hε.1 hε.2).2)

/-- The area formula for immersion germs. -/
theorem area_formula {n : ℕ} (p : Coordinates n → Coordinates (n + 2)) (z : Coordinates n)
    (hp : ContDiffAt ℝ ∞ p z) (hinj : Function.Injective (fderiv ℝ p z)) :
    ∃ r > 0, ∀ A, MeasurableSet A → A ⊆ Metric.ball z r →
      (μHE[n] : Measure (Coordinates (n + 2))) (p '' A) =
        ∫⁻ y in A, ENNReal.ofReal (volumeDensity p y) := by
  obtain ⟨U, W, π, hUo, hWo, hzU, hpU, hinjU, hpW, hπc, hleft⟩ := exists_prechart hp hinj
  have hp1 : ContDiffAt ℝ 1 p z := hp.of_le (by exact_mod_cast le_top)
  obtain ⟨K₀, t, ht, hK₀⟩ := hp1.exists_lipschitzOnWith
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hzU) ht)
  refine ⟨r / 2, by positivity, ?_⟩
  have hKcsub : Metric.closedBall z (r / 2) ⊆ U ∩ t :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  have hKcc : IsCompact (Metric.closedBall z (r / 2)) := isCompact_closedBall z (r / 2)
  have hpc : ContinuousOn p (Metric.closedBall z (r / 2)) := fun y hy =>
    (hpU y (hKcsub hy).1).continuousAt.continuousWithinAt
  have hpKm : MeasurableSet (p '' Metric.closedBall z (r / 2)) :=
    (hKcc.image_of_continuousOn hpc).measurableSet
  have hπm : AEMeasurable π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
      (p '' Metric.closedBall z (r / 2))) :=
    (hπc.continuousOn.mono (by rintro _ ⟨y, hy, rfl⟩; exact hpW y (hKcsub hy).1)).aemeasurable hpKm
  have hνapply : ∀ A, MeasurableSet A →
      (Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
        (p '' Metric.closedBall z (r / 2)))) A =
      (μHE[n] : Measure (Coordinates (n + 2))) (p '' (A ∩ Metric.closedBall z (r / 2))) := by
    intro A hA
    rw [Measure.map_apply_of_aemeasurable hπm hA, Measure.restrict_apply' hpKm]
    congr 1
    ext x
    constructor
    · rintro ⟨hx1, y, hy, rfl⟩
      exact ⟨y, ⟨by simpa [hleft y (hKcsub hy).1] using hx1, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hyA, hyK⟩, rfl⟩
      exact ⟨by simpa [hleft y (hKcsub hyK).1] using hyA, y, hyK, rfl⟩
  have hlipK : ∀ A ⊆ Metric.closedBall z (r / 2),
      (μHE[n] : Measure (Coordinates (n + 2))) (p '' A) ≤ (K₀ : ℝ≥0∞) ^ n * volume A := by
    intro A hA
    have h1 := euclideanHausdorff_image_le (hK₀.mono (fun y hy => (hKcsub (hA hy)).2)) n
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h1
  have hνfin : IsFiniteMeasure (Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
      (p '' Metric.closedBall z (r / 2)))) := by
    refine ⟨?_⟩
    rw [hνapply _ MeasurableSet.univ, Set.univ_inter]
    exact (hlipK _ le_rfl).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hKcc.measure_lt_top)
  have hνac : (Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
      (p '' Metric.closedBall z (r / 2)))) ≪ (volume : Measure (Coordinates n)) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [hνapply A hA]
    refine le_antisymm ((hlipK _ Set.inter_subset_right).trans ?_) bot_le
    rw [measure_mono_null Set.inter_subset_left hA0, mul_zero]
  have hdens : ∀ᵐ y ∂(volume : Measure (Coordinates n)), y ∈ Metric.ball z (r / 2) →
      (Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
        (p '' Metric.closedBall z (r / 2)))).rnDeriv volume y =
        ENNReal.ofReal (volumeDensity p y) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (Measure.map π
      ((μHE[n] : Measure (Coordinates (n + 2))).restrict (p '' Metric.closedBall z (r / 2))))
      (volume : Measure (Coordinates n))] with y hy hyb
    have hyU : y ∈ U := (hKcsub (Metric.ball_subset_closedBall hyb)).1
    refine density_eq ((hpU y hyU).hasStrictFDerivAt (by norm_num)) (hinjU y hyU)
      (Metric.isOpen_ball.mem_nhds hyb)
      (fun a ha => hleft a (hKcsub (Metric.ball_subset_closedBall ha)).1) ?_ hy
    intro ρ hρ
    rw [hνapply _ Metric.isClosed_closedBall.measurableSet,
      Set.inter_eq_left.mpr (hρ.trans Metric.ball_subset_closedBall)]
  intro A hA hAsub
  have hAK : A ⊆ Metric.closedBall z (r / 2) := hAsub.trans Metric.ball_subset_closedBall
  calc (μHE[n] : Measure (Coordinates (n + 2))) (p '' A)
      = (Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
          (p '' Metric.closedBall z (r / 2)))) A := by
        rw [hνapply A hA, Set.inter_eq_left.mpr hAK]
    _ = (volume.withDensity ((Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
          (p '' Metric.closedBall z (r / 2)))).rnDeriv volume)) A := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hνac]
    _ = ∫⁻ y in A, (Measure.map π ((μHE[n] : Measure (Coordinates (n + 2))).restrict
          (p '' Metric.closedBall z (r / 2)))).rnDeriv volume y := withDensity_apply _ hA
    _ = ∫⁻ y in A, ENNReal.ofReal (volumeDensity p y) := by
        refine setLIntegral_congr_fun_ae hA ?_
        filter_upwards [hdens] with y hy hyA
        exact hy (hAsub hyA)

end YauGreen

open YauGreen OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue MeasureTheory in
theorem OMA.solution : OMA.R_wp_yau_s_conjecture_on_the_first_eigenvalue_R1.H1 := by
  intro n hn S hS f g hne hch μ
  refine ⟨?_, ?_, ?_⟩
  · refine pos_part n S hS f hne fun x hx => ?_
    obtain ⟨p, z, h1, h2, h3, h4, h5, -, -⟩ := hch x hx
    exact ⟨p, z, h1, h2, h3, h4, h5⟩
  · have key := green_sym (μ := (μHE[n] : Measure (Coordinates (n + 2)))) hS
      (fun p z hp hinj => area_formula p z hp hinj) (a := f) (b := fun _ => (1 : ℝ)) (ga := g)
      (gb := fun _ => (0 : ℝ)) (fun x hx => by
        obtain ⟨p, z, h1, h2, h3, h4, h5, h6, -⟩ := hch x hx
        exact ⟨p, z, h1, h2, h3, h4, h5, contDiffAt_const, h6, laplace_const p 1 z⟩)
    have key2 := integral_hausdorff_of_euclidean S _ _ key
    simpa using key2
  · intro i
    have key := green_sym (μ := (μHE[n] : Measure (Coordinates (n + 2)))) hS
      (fun p z hp hinj => area_formula p z hp hinj) (a := f) (b := fun x => x i) (ga := g)
      (gb := fun x => (n : ℝ) * x i) (fun x hx => by
        obtain ⟨p, z, h1, h2, h3, h4, h5, h6, h7⟩ := hch x hx
        exact ⟨p, z, h1, h2, h3, h4, h5, contDiffAt_euclidean.mp h3 i, h6, h7 i⟩)
    have key2 := integral_hausdorff_of_euclidean S _ _ key
    rw [key2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
