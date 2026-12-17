import FormalConjectures.Paper.DeGiorgi

/-!
# Planar De Giorgi theorem

Write `v` for the positive partial derivative, `w` for the transverse derivative
and `q = w / v`. We adapt the weak Ghoussoub–Gui equation for `q` and the affine
level-set argument from the original merged proof.

Testing the Allen–Cahn equation with `u * η²` bounds the Dirichlet integral on a
disk of radius `r ≥ 1` by a constant times `r²`. Each rescaled cutoff therefore
has uniformly bounded cost with weight `w²`. A sum of `n` cutoffs with disjoint
transition regions has cost at most `n * K` and equals `n` on any fixed disk.
Using this sum as the cutoff in the quotient estimate forces the local energy of `q` to vanish.
-/

open EuclideanGeometry InnerProductSpace MeasureTheory Metric Set Filter Finset
open scoped Gradient Laplacian Topology

namespace PlanarDeGiorgi

private abbrev Plane := ℝ²
private abbrev Scalar := Plane → ℝ
private abbrev C1 (f : Scalar) := ContDiff ℝ 1 f

noncomputable section

private abbrev D (f : Scalar) (e x : Plane) := fderiv ℝ f x e

private theorem partial_continuous {u : Scalar} (h : C1 u) (e : Plane) :
    Continuous (D u e) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem partial_contDiff {u : Scalar} (h : ContDiff ℝ 2 u) (e : Plane) :
    C1 (D u e) :=
  (h.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem partial_compact {u : Scalar} (h : HasCompactSupport u) (e : Plane) :
    HasCompactSupport (D u e) :=
  h.fderiv_apply ℝ e

private theorem integrate_compact_mul {a b : Scalar}
    (ha : Continuous a) (hb : Continuous b) (hs : HasCompactSupport a) :
    Integrable (fun x => a x * b x) :=
  (ha.mul hb).integrable_of_hasCompactSupport (hs.mul_right (f' := b))

private theorem translated_deriv {f : Scalar} (hf : Differentiable ℝ f)
    (x e : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (D f e (x + t • e)) t :=
  (hf _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const e).const_add x))

private theorem shifted_integral_deriv {a f : Scalar}
    (ha : Continuous a) (hc : HasCompactSupport a) (hf : C1 f) (e : Plane) :
    HasDerivAt (fun t : ℝ => ∫ x, a x * f (x + t • e))
      (∫ x, a x * D f e x) 0 := by
  let F := fun (t : ℝ) (x : Plane) => a x * f (x + t • e)
  let G := fun (t : ℝ) (x : Plane) => a x * D f e (x + t • e)
  let S := tsupport a
  let T : Set ℝ := Set.Icc (-1) 1
  have hT : T ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hS : MeasurableSet S := (isClosed_tsupport a).measurableSet
  have hjoint : Continuous (fun p : ℝ × Plane => G p.1 p.2) :=
    (ha.comp continuous_snd).mul
      ((partial_continuous hf e).comp (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hTC : IsCompact T := isCompact_Icc
  obtain ⟨M, hM⟩ := (hTC.prod hc).exists_bound_of_continuousOn hjoint.continuousOn
  let bound := S.indicator fun _ => M
  have hBound : Integrable bound :=
    (integrableOn_const (μ := volume) (C := M)
      (hs := hc.measure_lt_top.ne)).integrable_indicator hS
  have hDom : ∀ᵐ x : Plane ∂volume, ∀ t ∈ T, ‖G t x‖ ≤ bound x := by
    refine ae_of_all _ fun x t ht => ?_
    by_cases hx : x ∈ S
    · rw [show bound x = M from indicator_of_mem hx _]
      exact hM (t, x) ⟨ht, hx⟩
    · simp [bound, hx, G, image_eq_zero_of_notMem_tsupport hx]
  have hF (t : ℝ) : Continuous (F t) :=
    ha.mul (hf.continuous.comp (continuous_id.add continuous_const))
  have hD (t : ℝ) : Continuous (G t) :=
    ha.mul ((partial_continuous hf e).comp (continuous_id.add continuous_const))
  have hFint : Integrable (F 0) := by simpa [F] using integrate_compact_mul ha hf.continuous hc
  have hd (x : Plane) (t : ℝ) : HasDerivAt (F · x) (G t x) t :=
    (translated_deriv (hf.differentiable one_ne_zero) x e t).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hT
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hFint
    (hD 0).aestronglyMeasurable hDom hBound
    (ae_of_all _ fun x t _ => hd x t)).2
  simpa only [F, G, zero_smul, add_zero] using h

private theorem derivative_of_partial {u : Scalar} (hu : ContDiff ℝ 2 u)
    (e d x : Plane) :
    D (D u e) d x =
      (fderiv ℝ (fderiv ℝ u) x d) e := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  unfold D
  rw [fderiv_clm_apply (hF.differentiable one_ne_zero x) (differentiableAt_const e)]
  simp

private theorem partial_comm {u : Scalar} (hu : ContDiff ℝ 2 u)
    (x e d : Plane) :
    D (D u e) d x =
      D (D u d) e x := by
  rw [derivative_of_partial hu, derivative_of_partial hu]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) d e

private theorem laplacian_as_partials {u : Scalar} (hu : ContDiff ℝ 2 u)
    (b : OrthonormalBasis (Fin 2) ℝ Plane) (x : Plane) :
    (Δ u) x = ∑ i, D (D u (b i)) (b i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  exact sum_congr rfl fun i _ => by
    rw [iteratedFDeriv_two_apply, derivative_of_partial hu]
    simp

private theorem integrate_shifted_by_parts {g η : Scalar} (hg : C1 g)
    (hη : C1 η) (hηc : HasCompactSupport η) (s e : Plane) :
    (∫ x, D η e x * g (x + s)) =
      -∫ x, η x * D g e (x + s) := by
  let g' := fun x => g (x + s)
  have hg' : C1 g' := hg.comp (contDiff_id.add contDiff_const)
  have h1 := integrate_compact_mul hη.continuous (partial_continuous hg' e) hηc
  have h2 := integrate_compact_mul (partial_continuous hη e) hg'.continuous (partial_compact hηc e)
  have h3 := integrate_compact_mul hη.continuous hg'.continuous hηc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => hη.differentiable one_ne_zero x)
    (fun x _ => hg'.differentiable one_ne_zero x)
  change (∫ x, η x * D g' e x) =
    -∫ x, D η e x * g' x at h
  simp only [g', D, fderiv_comp_add_right] at h ⊢
  linarith

private theorem reaction_derivative {u : Scalar} (hu : ContDiff ℝ 2 u)
    (e x : Plane) :
    D (fun y => u y ^ 3 - u y) e x =
      (3 * (u x) ^ 2 - 1) * D u e x := by
  have h := (hu.differentiable (by norm_num) x).hasFDerivAt
  calc
    _ = _ := congrArg (fun L : Plane →L[ℝ] ℝ => L e) ((h.pow 3).sub h).fderiv
    _ = _ := by simp [D]; ring

private abbrev frame := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The translated Allen–Cahn equation in weak form. -/
private lemma green_shift {u : Scalar} (hu : DeGiorgi.IsBoundedSolution u) {η : Scalar}
    (hη : C1 η) (hs : HasCompactSupport η) (s : Plane) :
    (∑ i, ∫ x, D η (frame i) x * D u (frame i) (x + s)) =
      -∫ x, η x * (u (x + s) ^ 3 - u (x + s)) := by
  have hg i := partial_contDiff hu.regular (frame i)
  simp_rw [integrate_shifted_by_parts (hg _) hη hs]
  rw [sum_neg_distrib, ← integral_finsetSum]
  · congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [← mul_sum, ← laplacian_as_partials hu.regular]
      congr 1
      linarith [hu.solution (x + s)]
  · exact fun i _ => integrate_compact_mul hη.continuous
      ((partial_continuous (hg i) _).comp (continuous_id.add continuous_const)) hs

private lemma green {u : Scalar} (hu : DeGiorgi.IsBoundedSolution u) {η : Scalar}
    (hη : C1 η) (hs : HasCompactSupport η) :
    (∫ x, inner ℝ (∇ u x) (∇ η x)) = -∫ x, η x * (u x ^ 3 - u x) := by
  have h := green_shift hu hη hs 0
  simp only [add_zero] at h
  rw [← h, ← integral_finsetSum]
  · exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [real_inner_comm, ← frame.sum_inner_mul_inner (∇ η x) (∇ u x)]
      simp [inner_gradient_left, inner_gradient_right, D])
  · exact fun i _ => integrate_compact_mul (partial_continuous hη _) (partial_contDiff hu.regular _).continuous (partial_compact hs _)

/-- Differentiate the translated weak equation. Only two derivatives of `u` are needed. -/
private lemma weak_partial {u : Scalar} (hu : DeGiorgi.IsBoundedSolution u)
    (e : Plane) {η : Scalar} (hη : C1 η) (hs : HasCompactSupport η) :
    (∫ x, inner ℝ (∇ (D u e) x) (∇ η x)) =
      -∫ x, η x * ((3 * u x ^ 2 - 1) * D u e x) := by
  let a i := D η (frame i)
  let g i := D u (frame i)
  let F := fun x => u x ^ 3 - u x
  have hu₁ : C1 u := hu.regular.of_le (by norm_num)
  have hi i := shifted_integral_deriv (partial_continuous hη (frame i))
    (partial_compact hs _) (partial_contDiff hu.regular (frame i)) e
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Fin 2))) (fun i _ => hi i)
  have hF := (shifted_integral_deriv hη.continuous hs ((hu₁.pow 3).sub hu₁) e).neg
  change HasDerivAt (fun t : ℝ => -∫ x, η x * F (x + t • e)) (-∫ x, η x * D F e x) 0 at hF
  have heq : (fun t : ℝ => ∑ i, ∫ x, a i x * g i (x + t • e)) =
      fun t => -∫ x, η x * F (x + t • e) := funext fun t => green_shift hu hη hs _
  have hd := hsum.deriv
  change deriv (fun t : ℝ => ∑ i, ∫ x, a i x * g i (x + t • e)) 0 = _ at hd
  rw [heq] at hd
  calc
    _ = ∫ x, ∑ i, a i x * D (g i) e x := integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [real_inner_comm, ← frame.sum_inner_mul_inner (∇ η x) (∇ (D u e) x)]
      apply sum_congr rfl
      intro i _
      simp only [inner_gradient_left, inner_gradient_right, conj_trivial]
      exact congrArg (a i x * ·) (partial_comm hu.regular x e (frame i)))
    _ = _ := by
      rw [integral_finsetSum, ← hd, hF.deriv]
      · congr 1
        exact integral_congr_ae (ae_of_all _ fun x => congrArg (η x * ·) (reaction_derivative hu.regular e x))
      · exact fun i _ => integrate_compact_mul (partial_continuous hη _)
          (partial_continuous (partial_contDiff hu.regular _) _) (partial_compact hs _)

private theorem gradient_product {f g : Scalar} (hf : C1 f)
    (hg : C1 g) (x : Plane) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  unfold gradient
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp only [map_add, map_smul]

private theorem quotient_flux {v w η : Scalar} (hv : C1 v)
    (hw : C1 w) (hη : C1 η) (hne : ∀ x, v x ≠ 0) (x : Plane) :
    (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x) =
      inner ℝ (∇ w x) (∇ (fun y => v y * η y) x) -
      inner ℝ (∇ v x) (∇ (fun y => w y * η y) x) := by
  let q := fun y => w y / v y
  have hq : C1 q := hw.div hv hne
  have hqv (y : Plane) : v y * q y = w y := by
    dsimp [q]
    field_simp [hne y]
  have hwq : (fun y => v y * q y) = w := funext hqv
  have hgw := gradient_product hv hq x
  rw [hwq] at hgw
  change (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x) = _
  rw [gradient_product hv hη, gradient_product hw hη]
  simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (∇ w x) (∇ v x)]
  rw [hgw]
  simp only [inner_add_left, real_inner_smul_left]
  rw [← hqv x]
  ring

private theorem gradient_continuous {u : Scalar} (hu : C1 u) :
    Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

private theorem gradient_compact {u : Scalar} (hu : HasCompactSupport u) :
    HasCompactSupport (∇ u) :=
  (hu.fderiv ℝ).comp_left (g := (toDual ℝ Plane).symm) (map_zero _)

private theorem norm_gradient {u : Scalar} (x : Plane) :
    ‖∇ u x‖ = ‖fderiv ℝ u x‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

private def baseBump : ContDiffBump (0 : Plane) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def cutoff (r : ℝ) (x : Plane) : ℝ := baseBump (r⁻¹ • x)

private theorem cutoff_smooth (r : ℝ) : C1 (cutoff r) :=
  baseBump.contDiff.comp (contDiff_id.const_smul r⁻¹)

private theorem cutoff_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (cutoff r) :=
  baseBump.hasCompactSupport.comp_smul (inv_ne_zero hr.ne')

private theorem cutoff_bounds (r : ℝ) (x : Plane) : 0 ≤ cutoff r x ∧ cutoff r x ≤ 1 :=
  ⟨baseBump.nonneg, baseBump.le_one⟩

private theorem cutoff_one {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : x ∈ closedBall (0 : Plane) r) : cutoff r x = 1 := by
  apply baseBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_eq_div, div_le_iff₀ hr, show baseBump.rIn = 1 from rfl, one_mul]
  exact mem_closedBall_zero_iff.mp hx

private theorem cutoff_zero {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : x ∉ closedBall (0 : Plane) (2 * r)) : cutoff r x = 0 := by
  apply baseBump.zero_of_le_dist
  change 2 ≤ dist (r⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_eq_div, le_div_iff₀ hr]
  exact le_of_lt (lt_of_not_ge (fun he => hx (mem_closedBall_zero_iff.mpr he)))

private theorem gradient_zero_of_cutoff_zero {r : ℝ} {x : Plane} (h : cutoff r x = 0) :
    ∇ (cutoff r) x = 0 := by
  have hmin : IsLocalMin (cutoff r) x :=
    Eventually.of_forall fun y => by rw [h]; exact (cutoff_bounds r y).1
  simp [gradient, hmin.fderiv_eq_zero]

private theorem gradient_zero_of_cutoff_one {r : ℝ} {x : Plane} (h : cutoff r x = 1) :
    ∇ (cutoff r) x = 0 := by
  have hmax : IsLocalMax (cutoff r) x :=
    Eventually.of_forall fun y => by rw [h]; exact (cutoff_bounds r y).2
  simp [gradient, hmax.fderiv_eq_zero]

private theorem cutoff_gradient_norm {r : ℝ} (hr : 0 < r) (M : ℝ)
    (hM : ∀ x : Plane, ‖fderiv ℝ (fun y : Plane => baseBump y) x‖ ≤ M)
    (x : Plane) : ‖∇ (cutoff r) x‖ ≤ M / r := by
  let L : Plane →L[ℝ] Plane := r⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hd := (baseBump.contDiff (n := 1)).differentiable one_ne_zero
  rw [norm_gradient, show fderiv ℝ (cutoff r) x = _ from ((hd (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  dsimp only [L]
  apply ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ContinuousLinearMap.norm_id, mul_one,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hM _) (inv_nonneg.mpr hr.le)

private theorem test_gradient {q η : Scalar} (hq : C1 q)
    (hη : C1 η) (x : Plane) :
    ∇ (fun y => q y * (η y) ^ 2) x =
      (η x) ^ 2 • ∇ q x + (2 * q x * η x) • ∇ η x := by
  rw [gradient_product (g := fun y => η y ^ 2) hq (hη.pow 2), add_comm]
  unfold gradient
  rw [fderiv_fun_pow 2 (hη.differentiable one_ne_zero x)]
  simp [map_smul, smul_smul, mul_comm, mul_left_comm]

private structure Test where
  f : Scalar
  smooth : C1 f
  compact : HasCompactSupport f

private def cutoffTest (r : ℝ) (hr : 0 < r) : Test :=
  ⟨cutoff r, cutoff_smooth r, cutoff_compact hr⟩

private def mass (a : Scalar) (η : Test) := ∫ x, η.f x ^ 2 * a x
private def energy (a f : Scalar) (x : Plane) := a x * ‖∇ f x‖ ^ 2
private def cost (a : Scalar) (η : Test) := ∫ x, energy a η.f x

private lemma supported {g : Scalar} {f : Plane → ℝ} (hs : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  hs.mono' fun x hx => subset_closure (fun hz => hx (h x hz))

private lemma energy_cont {a f : Scalar} (ha : Continuous a) (hf : C1 f) :
    Continuous (energy a f) := ha.mul ((gradient_continuous hf).norm.pow 2)

private lemma mass_int {a : Scalar} (ha : Continuous a) (η : Test) :
    Integrable (fun x => η.f x ^ 2 * a x) :=
  ((η.smooth.continuous.pow 2).mul ha).integrable_of_hasCompactSupport
    (supported η.compact fun x hx => by simp [hx])

private lemma cost_int {a : Scalar} (ha : Continuous a) (η : Test) :
    Integrable (energy a η.f) :=
  (energy_cont ha η.smooth).integrable_of_hasCompactSupport
    ((gradient_compact η.compact).mono' fun x hx => subset_closure (fun hz => hx (by simp [energy, hz])))

private def testMul (f : Scalar) (hf : C1 f) (η : Test) : Test :=
  ⟨_, hf.mul (η.smooth.pow 2), supported η.compact (fun x hx => by simp [hx])⟩

private def flux (a f g : Scalar) (x : Plane) := a x * inner ℝ (∇ f x) (∇ g x)

private lemma flux_int {a f : Scalar} (ha : Continuous a) (hf : C1 f) (η : Test) :
    Integrable (flux a f η.f) :=
  (ha.mul ((gradient_continuous hf).inner (gradient_continuous η.smooth))).integrable_of_hasCompactSupport
    ((gradient_compact η.compact).mono' fun x hx => subset_closure (fun hz => hx (by
      change a x * inner ℝ (∇ f x) (∇ η.f x) = 0
      rw [hz, inner_zero_right, mul_zero])))

/-- Complete the square in the identity obtained by testing with `f * η²`. -/
private lemma caccioppoli {a f : Scalar} (ha : Continuous a) (ha₀ : ∀ x, 0 ≤ a x)
    (hf : C1 f) (η : Test) : mass (energy a f) η ≤
    2 * (∫ x, flux a f (testMul f hf η).f x) + 4 * cost (fun x => a x * f x ^ 2) η := by
  let ψ := testMul f hf η
  have h := integral_mono (mass_int (energy_cont ha hf) η)
    (((flux_int ha hf ψ).const_mul 2).add ((cost_int (ha.mul (hf.continuous.pow 2)) η).const_mul 4))
    (fun x => by
      change η.f x ^ 2 * energy a f x ≤ 2 * flux a f ψ.f x + 4 * energy _ η.f x
      have hs := sq_nonneg ‖η.f x • ∇ f x + (2 * f x) • ∇ η.f x‖
      rw [norm_add_sq_real] at hs
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_smul_right] at hs
      simp only [ψ, testMul, flux, test_gradient hf η.smooth, energy, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, Pi.mul_apply, Pi.pow_apply]
      nlinarith only [mul_nonneg (ha₀ x) hs])
  change _ ≤ ∫ x, 2 * flux a f ψ.f x + 4 * energy _ η.f x at h
  rwa [integral_add ((flux_int ha hf ψ).const_mul 2)
    ((cost_int (ha.mul (hf.continuous.pow 2)) η).const_mul 4),
    integral_const_mul, integral_const_mul] at h

private lemma ball_bound {f : Scalar} {R B : ℝ} (hR : 0 < R) (hf : Integrable f)
    (hs : ∀ x ∉ closedBall (0 : Plane) R, f x = 0)
    (hb : ∀ x, f x ≤ B) : (∫ x, f x) ≤ R ^ 2 * (volume : Measure Plane).real (ball 0 1) * B := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ _ : Plane in closedBall 0 R, B := setIntegral_mono_on hf.integrableOn
      (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne))
      measurableSet_closedBall (fun x _ => hb x)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_closedBall _ _ hR.le,
                     show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]

/-- The Allen–Cahn equation controls the Dirichlet integral on every large disk. -/
private lemma growth {u : Scalar} (hu : DeGiorgi.IsBoundedSolution u) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (fun y : Plane => baseBump y) x‖ ≤ M) :
    ∃ K : ℝ, ∀ r (hr : 1 ≤ r), mass (energy 1 u) (cutoffTest r (by linarith)) ≤ K * r ^ 2 := by
  obtain ⟨B, hB⟩ := hu.bounded
  have hu₁ : C1 u := hu.regular.of_le (by norm_num)
  let V := (volume : Measure Plane).real (ball 0 1)
  refine ⟨4 * V * (2 + 4 * B ^ 2 * M ^ 2), ?_⟩
  intro r hr
  have hr₀ : 0 < r := by linarith
  let η := cutoffTest r hr₀
  let ψ := testMul u hu₁ η
  have hc := caccioppoli (a := 1) continuous_const (fun _ => zero_le_one) hu₁ η
  have hg := green hu ψ.smooth ψ.compact
  have hF : (∫ x, flux 1 u ψ.f x) = ∫ x, -(ψ.f x * (u x ^ 3 - u x)) := by
    simpa only [flux, Pi.one_apply, one_mul, integral_neg] using hg
  have hFint : Integrable (fun x => -(ψ.f x * (u x ^ 3 - u x))) :=
    (integrate_compact_mul ψ.smooth.continuous ((hu₁.continuous.pow 3).sub hu₁.continuous) ψ.compact).neg
  have h1 := ball_bound (R := 2 * r) (B := 1) (by positivity) hFint
    (fun x hx => by simp [ψ, testMul, η, cutoffTest, cutoff_zero hr₀ hx]) (fun x => by
      change -(u x * cutoff r x ^ 2 * (u x ^ 3 - u x)) ≤ 1
      have hη := cutoff_bounds r x
      have hu' : u x ^ 2 - u x ^ 4 ≤ 1 := by nlinarith [sq_nonneg (u x ^ 2 - 1)]
      nlinarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg (cutoff r x)), pow_le_one₀ hη.1 hη.2 (n := 2)])
  have h2 := ball_bound (R := 2 * r) (B := B ^ 2 * M ^ 2) (by positivity)
    (cost_int (a := fun x => 1 * u x ^ 2) (continuous_const.mul (hu₁.continuous.pow 2)) η)
    (fun x hx => by simp [energy, η, cutoffTest, gradient_zero_of_cutoff_zero (cutoff_zero hr₀ hx)])
    (fun x => by
      have hMg := (cutoff_gradient_norm hr₀ M hM x).trans
        (div_le_self ((norm_nonneg _).trans (hM 0)) hr)
      have hBu := pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
      rw [sq_abs] at hBu
      simpa [energy, η, cutoffTest] using mul_le_mul hBu (pow_le_pow_left₀ (norm_nonneg _) hMg 2)
        (sq_nonneg _) (sq_nonneg B))
  change _ ≤ 2 * (∫ x, flux 1 u ψ.f x) + 4 * ∫ x, energy (fun y => 1 * u y ^ 2) η.f x at hc
  rw [hF] at hc
  dsimp only [V]
  linarith

private abbrev e (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- Each transition annulus costs a uniformly bounded amount of weighted energy. -/
private lemma cutoff_cost {u : Scalar} (hu : DeGiorgi.IsBoundedSolution u) :
    ∃ K : ℝ, ∀ r (hr : 1 ≤ r), cost (fun x => D u (e 1) x ^ 2) (cutoffTest r (by linarith)) ≤ K := by
  obtain ⟨M, hM⟩ := (baseBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((baseBump.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  obtain ⟨A, hA⟩ := growth hu hM
  refine ⟨4 * M ^ 2 * A, ?_⟩
  intro r hr
  have hr₀ : 0 < r := by linarith
  have hr₂ : 1 ≤ 2 * r := by linarith
  let η := cutoffTest r hr₀
  let θ := cutoffTest (2 * r) (by linarith)
  have hu₁ : C1 u := hu.regular.of_le (by norm_num)
  have h := integral_mono (cost_int ((partial_contDiff hu.regular (e 1)).continuous.pow 2) η)
    ((mass_int (energy_cont (a := 1) continuous_const hu₁) θ).const_mul ((M / r) ^ 2)) (fun x => by
      change (D u (e 1) x) ^ 2 * ‖∇ (cutoff r) x‖ ^ 2 ≤ (M / r) ^ 2 * (cutoff (2 * r) x ^ 2 * energy 1 u x)
      by_cases hx : x ∈ closedBall (0 : Plane) (2 * r)
      · have hw : |D u (e 1) x| ≤ ‖∇ u x‖ := by
          simpa [inner_gradient_left, D, e] using abs_real_inner_le_norm (∇ u x) (e 1)
        rw [cutoff_one (by linarith) hx]
        simpa [energy, mul_comm, sq_abs] using mul_le_mul
          (pow_le_pow_left₀ (abs_nonneg _) hw 2) (pow_le_pow_left₀ (norm_nonneg _) (cutoff_gradient_norm hr₀ M hM x) 2)
          (sq_nonneg _) (sq_nonneg _)
      · rw [gradient_zero_of_cutoff_zero (cutoff_zero hr₀ hx), norm_zero]
        simp only [energy, Pi.one_apply, one_mul, zero_pow (by decide : 2 ≠ 0), mul_zero]
        positivity)
  rw [integral_const_mul] at h
  calc
    _ ≤ (M / r) ^ 2 * mass (energy 1 u) θ := h
    _ ≤ (M / r) ^ 2 * (A * (2 * r) ^ 2) := mul_le_mul_of_nonneg_left (hA _ hr₂) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- Add one further cutoff, taking its inner disk large enough to contain all
previous transitions. The gradient costs add exactly, while the values on the
fixed disk add linearly. -/
private lemma nested_tests {w : Scalar} (hw : Continuous w) {K : ℝ}
    (hK : ∀ r (hr : 1 ≤ r), cost w (cutoffTest r (by linarith)) ≤ K) (R : ℝ) (n : ℕ) :
    ∃ η : Test, (∀ x ∈ closedBall (0 : Plane) R, η.f x = n) ∧ cost w η ≤ n * K := by
  induction n with
  | zero =>
    refine ⟨⟨0, contDiff_const, by simp [HasCompactSupport]⟩, by simp, ?_⟩
    simp [cost, energy, gradient]
  | succ n ih =>
    obtain ⟨η, hη, hc⟩ := ih
    obtain ⟨r, hr, hs⟩ := η.compact.isBounded.subset_closedBall_lt (max 1 R) (0 : Plane)
    have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr.le
    have hr₀ : 0 < r := by linarith
    let θ := cutoffTest r hr₀
    let ζ : Test := ⟨η.f + θ.f, η.smooth.add θ.smooth, η.compact.add θ.compact⟩
    refine ⟨ζ, fun x hx => ?_, ?_⟩
    · change η.f x + cutoff r x = _
      rw [hη x hx, cutoff_one hr₀ ((closedBall_subset_closedBall ((le_max_right _ _).trans hr.le)) hx)]
      push_cast
      rfl
    · have he (x : Plane) : energy w ζ.f x = energy w η.f x + energy w θ.f x := by
        have hadd : ∇ ζ.f x = ∇ η.f x + ∇ θ.f x := by
          simp [ζ, gradient, fderiv_add (η.smooth.differentiable one_ne_zero x) (θ.smooth.differentiable one_ne_zero x)]
        by_cases hx : x ∈ closedBall (0 : Plane) r
        · have hz : ∇ θ.f x = 0 := gradient_zero_of_cutoff_one (cutoff_one hr₀ hx)
          simp [energy, hadd, hz]
        · have hz : ∇ η.f x = 0 := by
            simp [gradient, fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
          simp [energy, hadd, hz]
      change (∫ x, energy w ζ.f x) ≤ _
      simp_rw [he]
      rw [integral_add (cost_int hw η) (cost_int hw θ)]
      have hθ := hK r hr₁
      change cost w η + cost w θ ≤ _
      push_cast
      linarith

private lemma liouville {a q w : Scalar} (ha : Continuous a) (hpos : ∀ x, 0 < a x)
    (hq : C1 q) (hw : Continuous w) (K : ℝ)
    (hK : ∀ r (hr : 1 ≤ r), cost w (cutoffTest r (by linarith)) ≤ K)
    (hest : ∀ η : Test, mass (energy a q) η ≤ 4 * cost w η) : ∀ x, q x = q 0 := by
  let E := energy a q
  have hE : Continuous E := energy_cont ha hq
  have h₀ x : 0 ≤ E x := mul_nonneg (hpos x).le (sq_nonneg _)
  suffices h : ∀ x, fderiv ℝ q x = 0 from fun x => is_const_of_fderiv_eq_zero (hq.differentiable one_ne_zero) h x 0
  intro x
  let R := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let θ := cutoffTest R hR
  let I := mass E θ
  -- On a fixed disk the square of the test grows as n², but its cost grows only as n.
  have hI : I ≤ 0 := by
    by_contra! hp
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (4 * K / I))
    obtain ⟨η, hη, hc⟩ := nested_tests hw hK (2 * R) n
    have h := integral_mono ((mass_int hE θ).const_mul ((n:ℝ) ^ 2)) (mass_int hE η) (fun y => by
      change (n:ℝ) ^ 2 * (cutoff R y ^ 2 * E y) ≤ η.f y ^ 2 * E y
      by_cases hy : y ∈ closedBall (0 : Plane) (2 * R)
      · rw [hη y hy, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (cutoff_bounds R y).1 (cutoff_bounds R y).2)) (h₀ y)
      · simp [cutoff_zero hR hy, mul_nonneg (sq_nonneg _) (h₀ y)])
    rw [integral_const_mul] at h
    change (n:ℝ) ^ 2 * I ≤ mass E η at h
    have hn₀ := (le_max_left _ _).trans_lt hn
    have hlt := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hn)
    nlinarith only [h, hest η, hc, mul_pos hn₀ (sub_pos.mpr hlt)]
  have hnn y := mul_nonneg (sq_nonneg (θ.f y)) (h₀ y)
  have heq := (integral_eq_zero_iff_of_nonneg hnn (mass_int hE θ)).mp
    (le_antisymm hI (integral_nonneg hnn))
  have hall := (((θ.smooth.continuous.pow 2).mul hE).ae_eq_iff_eq volume continuous_zero).mp heq
  have hz := congrFun hall x
  change cutoff R x ^ 2 * (a x * ‖∇ q x‖ ^ 2) = 0 at hz
  rw [cutoff_one hR (mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith))] at hz
  simp [ne_of_gt (hpos x)] at hz
  rw [← toDual_gradient, hz, map_zero]

/-- A constant derivative quotient makes `u` a strictly monotone profile of one linear form. -/
private theorem hyperplanes_of_constant_quotient (u : ℝ² → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x (e 0))
    (c : ℝ)
    (hw : ∀ x, fderiv ℝ u x (e 1) =
      c * fderiv ℝ u x (e 0)) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : ℝ² →ₗ[ℝ] ℝ := b.coord 0 + c • b.coord 1
  have hL (d : ℝ²) : L d = d 0 + c * d 1 := by
    simp [L, b, Module.Basis.coord_apply, EuclideanSpace.basisFun_repr]
  have hL0 : L (e 0) = 1 := by simp [hL, e]
  have hbasis (d : ℝ²) : d = d 0 • (e 0) + d 1 • (e 1) := by
    ext i
    fin_cases i <;> simp [e]
  have hgradient (x d : ℝ²) :
      fderiv ℝ u x d = fderiv ℝ u x (e 0) * L d := by
    conv_lhs => rw [hbasis d]
    simp only [map_add, map_smul, smul_eq_mul, hw, hL]
    ring
  have hline := translated_deriv hu
  have hsame (x z : ℝ²) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, D, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have profile (x : Plane) : u x = u (L x • e 0) := hsame _ _ (by simp [hL0])
  have hinj : Function.Injective (fun t : ℝ => u (t • e 0)) := by
    apply (strictMono_of_deriv_pos _).injective
    intro t
    simpa using (show 0 < deriv (fun s : ℝ => u (0 + s • e 0)) t by rw [(hline _ _ _).deriv]; exact hv _)
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨AffineSubspace.mk' x L.ker, ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x L.ker
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨fun h => hinj ((profile z).symm.trans (h.trans (profile x))), hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • (e 0), by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin] at hdim
    simp only [Module.finrank_self] at hdim
    rw [AffineSubspace.direction_mk']
    omega

end
end PlanarDeGiorgi

open PlanarDeGiorgi

theorem OMA.solution : type_of% @DeGiorgi.DeGiorgi_two := by
  intro u ⟨hu, hup⟩
  let v := D u (e 0)
  let w := D u (e 1)
  let q := fun x => w x / v x
  have hud := hu.regular.differentiable (by norm_num)
  have hv₀ x : 0 < v x := by simpa only [(hud x).lineDeriv_eq_fderiv] using hup x
  have hn x := (hv₀ x).ne'
  have hv : C1 v := partial_contDiff hu.regular _
  have hw : C1 w := partial_contDiff hu.regular _
  have hq : C1 q := hw.div hv hn
  obtain ⟨K, hK⟩ := cutoff_cost hu
  have hc := liouville (w := fun x => w x ^ 2) (a := fun x => v x ^ 2) (hv.continuous.pow 2) (fun x => sq_pos_of_pos (hv₀ x))
    hq (hw.continuous.pow 2) K hK (fun η => by
      let ψ := testMul q hq η
      let test (f : Scalar) (hf : C1 f) : Test := ⟨f * ψ.f, hf.mul ψ.smooth, ψ.compact.mul_left⟩
      have hV := weak_partial hu (e 0) (test w hw).smooth (test w hw).compact
      have hW := weak_partial hu (e 1) (test v hv).smooth (test v hv).compact
      have hi (f : Scalar) (hf : C1 f) (θ : Test) : Integrable (fun x => inner ℝ (∇ f x) (∇ θ.f x)) := by
        have h := flux_int (a := 1) continuous_const hf θ
        change Integrable (fun x => 1 * inner ℝ (∇ f x) (∇ θ.f x)) at h
        simpa only [one_mul] using h
      have hz : (∫ x, flux (fun y => v y ^ 2) q ψ.f x) = 0 := by
        simp_rw [flux, show ∀ x, v x ^ 2 * inner ℝ (∇ q x) (∇ ψ.f x) = _ from quotient_flux hv hw ψ.smooth hn]
        change (∫ x, inner ℝ (∇ w x) (∇ (test v hv).f x) - inner ℝ (∇ v x) (∇ (test w hw).f x)) = 0
        rw [integral_sub (hi w hw (test v hv)) (hi v hv (test w hw))]
        dsimp only [w, v]
        rw [hW, hV]
        rw [sub_eq_zero, neg_inj]
        exact integral_congr_ae (ae_of_all _ fun x => by dsimp [test, v, w]; ring)
      have h := caccioppoli (a := fun x => v x ^ 2) (hv.continuous.pow 2) (fun x => sq_nonneg _) hq η
      have he x : v x ^ 2 * q x ^ 2 = w x ^ 2 := by dsimp [q]; field_simp [hn x]
      change mass (energy (fun x => v x ^ 2) q) η ≤ 2 * (∫ x, flux (fun y => v y ^ 2) q ψ.f x) + _ at h
      simpa only [hz, he, mul_zero, zero_add] using h)
  exact hyperplanes_of_constant_quotient u hud hv₀ (q 0) fun x => (div_eq_iff (hn x)).mp (hc x)
