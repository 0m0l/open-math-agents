import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H1_R1
import Mathlib

/-!
# Proof of wp-cartan-hadamard-conjecture.R1.H1.R1.H2

We prove the sharp Euclidean isoperimetric inequality for De Giorgi distributional perimeter
in constant positive-definite metrics `g.tensor x = G` in dimensions `2 ≤ n ≤ 4`.

1. Spectral square root `M * M = G` gives a linear change of variables `L x = M x` reducing
   the constant metric `g` to the standard Euclidean metric while preserving volume (`det M = √(det G)`)
   and divergence (`LinearMap.trace_conj'`).
2. On a bounded measurable set `A ⊆ B(0, M/2) ⊆ (-M, M)^n`, we approximate `1_A` in `L^1([-M, M]^n)`
   by a strictly positive polynomial `P` (via inner/outer regularity, Urysohn's lemma, and
   Stone-Weierstrass on the compact cube `[-M, M]^n`).
3. We construct the explicit smooth Knothe-Rosenblatt transport map `T = Φ ∘ invH ∘ U : (-M, M)^n → B_n`
   pushing forward `(P / Z) dx` to the uniform measure on the unit Euclidean ball `B_n`, using
   exact closed-form 1D beta-CDF diffeomorphisms `H_m : (-1, 1) ≃ (0, 1)` for `m ∈ {0, 1, 2, 3}`.
   Since `T` is lower-triangular with positive diagonal derivatives whose product is `ω_n * P / Z`,
   AM-GM gives `div T ≥ n * (ω_n * P / Z)^(1/n)`.
4. Cutting off `T` smoothly by a `ContDiffBump` equal to `1` on `A` produces an admissible vector
   field for `perimeter`; letting the `L^1` approximation error tend to `0` yields the sharp bound.
-/

namespace OMA.CartanHadamardH2

open OMA.S_wp_cartan_hadamard_conjecture MeasureTheory
open scoped BigOperators ContDiff ENNReal Matrix

private noncomputable def euclidPerimeter {n : ℕ} (A : Set (Vector n)) : ℝ≥0∞ :=
  sSup {r | ∃ Y : Vector n → Vector n,
    ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
    (∀ y, ∑ i : Fin n, (Y y i) ^ 2 ≤ 1) ∧
    r = ENNReal.ofReal
      (∫ y in A, ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) y)}

-- ## Section 1: Linear reduction from constant metric `G` to standard Euclidean metric

private lemma posDef_sqrt_matrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      Mᵀ = M ∧ M * M = G ∧ M.det = Real.sqrt G.det ∧ 0 < M.det := by
  have hH : G.IsHermitian := hG.1
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let ev : Fin n → ℝ := hH.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hG.eigenvalues_pos
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => Real.sqrt (ev i))
  let M : Matrix (Fin n) (Fin n) ℝ := U * D * Uᵀ
  have hU_star : star U = Uᵀ := rfl
  have hUU : U * Uᵀ = 1 := by
    rw [← hU_star]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᵀ * U = 1 := by
    rw [← hU_star]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hM_symm : Mᵀ = M := by
    dsimp only [M, D]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hDD : D * D = Matrix.diagonal ev := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hev_pos i).le
  have hMM : M * M = G := by
    have hspec : G = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, hU_star] using hH.spectral_theorem
    calc
      M * M = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [M, Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by rw [hDD]
      _ = G := hspec.symm
  have hM_det_pos : 0 < M.det := by
    dsimp only [M, D]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdetU2 : U.det * U.det = 1 := by
      calc
        U.det * U.det = U.det * Uᵀ.det := by rw [Matrix.det_transpose]
        _ = (U * Uᵀ).det := by rw [Matrix.det_mul]
        _ = 1 := by rw [hUU, Matrix.det_one]
    have hmul : U.det * (Matrix.diagonal (fun i => Real.sqrt (ev i))).det * U.det =
        (Matrix.diagonal (fun i => Real.sqrt (ev i))).det := by
      calc
        U.det * (Matrix.diagonal (fun i => Real.sqrt (ev i))).det * U.det
          = (U.det * U.det) * (Matrix.diagonal (fun i => Real.sqrt (ev i))).det := by ring
        _ = (Matrix.diagonal (fun i => Real.sqrt (ev i))).det := by rw [hdetU2, one_mul]
    rw [hmul, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hev_pos i)
  have hM_det_eq : M.det = Real.sqrt G.det := by
    have hsq : M.det * M.det = G.det := by rw [← Matrix.det_mul, hMM]
    rw [← hsq, Real.sqrt_mul_self hM_det_pos.le]
  exact ⟨M, hM_symm, hMM, hM_det_eq, hM_det_pos⟩

private lemma coordinateDerivative_eq_fderiv_apply {n : ℕ} (X : Vector n → Vector n)
    (i : Fin n) (x : Vector n) (hX : DifferentiableAt ℝ X x) :
    coordinateDerivative i (fun y => X y i) x = (fderiv ℝ X x (EuclideanSpace.single i 1)) i := by
  unfold coordinateDerivative
  let proj : Vector n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : (fun y => X y i) = proj ∘ X := rfl
  rw [hcomp, fderiv_comp x proj.differentiableAt hX, ContinuousLinearMap.fderiv]
  rfl

private lemma sum_coordinateDerivative_eq_trace {n : ℕ} (X : Vector n → Vector n)
    (x : Vector n) (hX : DifferentiableAt ℝ X x) :
    ∑ i : Fin n, coordinateDerivative i (fun y => X y i) x =
      LinearMap.trace ℝ (Vector n) (fderiv ℝ X x).toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinateDerivative_eq_fderiv_apply X i x hX]
  change ((fderiv ℝ X x) (EuclideanSpace.single i 1)) i =
    (LinearMap.toMatrix b b (fderiv ℝ X x).toLinearMap) i i
  rw [LinearMap.toMatrix_apply]
  simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma linear_reduction {n : ℕ} (g : MetricTensor n) (G : Matrix (Fin n) (Fin n) ℝ)
    (hconst : ∀ x, g.tensor x = G) (A : Set (Vector n)) (hmeas : MeasurableSet A)
    (hbdd : Bornology.IsBounded A) :
    ∃ E : Set (Vector n), MeasurableSet E ∧ Bornology.IsBounded E ∧
      volume E = metricVolume g A ∧ euclidPerimeter E ≤ perimeter g A := by
  have hGpos : G.PosDef := by
    have := g.posDef 0
    rwa [hconst 0] at this
  obtain ⟨M, hMsymm, hMM, hMdet, hMdet_pos⟩ := posDef_sqrt_matrix hGpos
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let fLin : Vector n →ₗ[ℝ] Vector n := Matrix.toLin b b M
  have hfLin_det : LinearMap.det fLin = M.det := by
    rw [LinearMap.det_toLin]
  have hfLin_ne : LinearMap.det fLin ≠ 0 := by
    rw [hfLin_det]; exact hMdet_pos.ne'
  let fEquiv : Vector n ≃ₗ[ℝ] Vector n :=
    LinearEquiv.ofLinearMap fLin (Matrix.toLin b b M⁻¹)
      (by
        rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet_pos.ne'),
          Matrix.toLin_one])
      (by
        rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet_pos.ne'),
          Matrix.toLin_one])
  let L : Vector n ≃L[ℝ] Vector n := fEquiv.toContinuousLinearEquiv
  have hL_apply : ∀ x i, (L x) i = ∑ j : Fin n, M i j * x j := by
    intro x i
    change (Matrix.toLin b b M x) i = ∑ j : Fin n, M i j * x j
    simp [Matrix.toLin_apply, b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      Matrix.mulVec, dotProduct, Pi.single_apply]
  have hL_det : LinearMap.det (L : Vector n →ₗ[ℝ] Vector n) = M.det := hfLin_det
  let E : Set (Vector n) := L '' A
  have hE_meas : MeasurableSet E := L.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hmeas
  have hE_bdd : Bornology.IsBounded E := L.lipschitz.isBounded_image hbdd
  have hvd : ∀ x, volumeDensity g x = M.det := by
    intro x
    unfold volumeDensity
    rw [hconst x, hMdet]
  have hE_vol : volume E = metricVolume g A := by
    unfold metricVolume
    simp_rw [hvd]
    rw [MeasureTheory.setLIntegral_const]
    have hvol : volume (L '' A) = ENNReal.ofReal |LinearMap.det (L : Vector n →ₗ[ℝ] Vector n)| * volume A := by
      simp
    rw [hvol, hL_det, abs_of_pos hMdet_pos]
  refine ⟨E, hE_meas, hE_bdd, hE_vol, ?_⟩
  unfold euclidPerimeter perimeter
  apply sSup_le
  rintro r ⟨Y, hYsmooth, hYsupp, hYnorm, rfl⟩
  let X : Vector n → Vector n := fun x => L.symm (Y (L x))
  have hXsmooth : ContDiff ℝ ∞ X :=
    L.symm.contDiff.comp (hYsmooth.comp L.contDiff)
  have hXsupp : HasCompactSupport X := by
    have h1 : HasCompactSupport (Y ∘ L) := hYsupp.comp_homeomorph L.toHomeomorph
    exact h1.comp_left L.symm.map_zero
  have hXnorm : ∀ x, metricPair g x (X x) (X x) ≤ 1 := by
    intro x
    unfold metricPair
    rw [hconst x]
    have hLX : L (X x) = Y (L x) := L.apply_symm_apply (Y (L x))
    have hpair : ∑ i, ∑ j, X x i * G i j * X x j = ∑ k, (L (X x) k) ^ 2 := by
      calc
        ∑ i, ∑ j, X x i * G i j * X x j
          = ∑ i, ∑ j, ∑ k, (M k i * X x i) * (M k j * X x j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← hMM, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hMik : M i k = M k i := by
                have := congrFun (congrFun hMsymm k) i
                simpa [Matrix.transpose_apply] using this
              rw [hMik]; ring
        _ = ∑ k, ∑ i, ∑ j, (M k i * X x i) * (M k j * X x j) := by
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ k, (L (X x) k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hL_apply (X x) k, sq, Finset.sum_mul_sum]
    rw [hpair, hLX]
    exact hYnorm (L x)
  have hdiv_eq : ∀ x, ∑ i : Fin n, coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
      M.det * ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) (L x) := by
    intro x
    have hXdiff : DifferentiableAt ℝ X x := hXsmooth.differentiable (by decide) x
    have hYdiff : DifferentiableAt ℝ Y (L x) := hYsmooth.differentiable (by decide) (L x)
    have hconst_deriv : ∀ i : Fin n,
        coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
          M.det * coordinateDerivative i (fun y => X y i) x := by
      intro i
      unfold coordinateDerivative
      simp_rw [hvd]
      have hdiff_i : DifferentiableAt ℝ (fun y => X y i) x := by
        change DifferentiableAt ℝ ((EuclideanSpace.proj i : Vector n →L[ℝ] ℝ) ∘ X) x
        exact (EuclideanSpace.proj i : Vector n →L[ℝ] ℝ).differentiableAt.comp x hXdiff
      rw [fderiv_const_mul hdiff_i]
      rfl
    simp_rw [hconst_deriv, ← Finset.mul_sum]
    congr 1
    rw [sum_coordinateDerivative_eq_trace X x hXdiff,
      sum_coordinateDerivative_eq_trace Y (L x) hYdiff]
    have hfderiv_X : fderiv ℝ X x =
        L.symm.toContinuousLinearMap.comp ((fderiv ℝ Y (L x)).comp L.toContinuousLinearMap) := by
      have h1 : HasFDerivAt (Y ∘ L) ((fderiv ℝ Y (L x)).comp L.toContinuousLinearMap) x :=
        hYdiff.hasFDerivAt.comp x L.hasFDerivAt
      have h2 : HasFDerivAt (L.symm ∘ (Y ∘ L))
          (L.symm.toContinuousLinearMap.comp ((fderiv ℝ Y (L x)).comp L.toContinuousLinearMap)) x :=
        L.symm.hasFDerivAt.comp x h1
      exact h2.fderiv
    rw [hfderiv_X]
    have hconj : (L.symm.toContinuousLinearMap.comp
        ((fderiv ℝ Y (L x)).comp L.toContinuousLinearMap)).toLinearMap =
        L.symm.toLinearEquiv.conj (fderiv ℝ Y (L x)).toLinearMap := by
      ext v
      simp [LinearEquiv.conj_apply]
    rw [hconj]
    exact LinearMap.trace_conj' (fderiv ℝ Y (L x)).toLinearMap L.symm.toLinearEquiv
  have hint_eq : ∫ x in A, ∑ i : Fin n, coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
      ∫ y in E, ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) y := by
    simp_rw [hdiv_eq]
    rw [integral_const_mul]
    let F : Vector n → ℝ := fun y => ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) y
    have hmap : Measure.map L (volume : Measure (Vector n)) =
        ENNReal.ofReal |(LinearMap.det (L : Vector n →ₗ[ℝ] Vector n))⁻¹| • (volume : Measure (Vector n)) :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hfLin_ne
    have hL_meas : Measurable L := L.continuous.measurable
    have hA_pre : L ⁻¹' E = A := Set.preimage_image_eq A L.injective
    have hF_meas : AEStronglyMeasurable F (Measure.map L volume) := by
      have hF_cont : Continuous F := by
        refine continuous_finsetSum _ fun i _ => ?_
        have hY1 : ContDiff ℝ 1 Y := hYsmooth.of_le (by simp)
        have hfderiv_cont : Continuous (fderiv ℝ Y) := hY1.continuous_fderiv (by decide)
        have hfeq : (fun y => coordinateDerivative i (fun z => Y z i) y) =
            fun y => (fderiv ℝ Y y (EuclideanSpace.single i 1)) i := by
          ext y
          exact coordinateDerivative_eq_fderiv_apply Y i y (hYsmooth.differentiable (by decide) y)
        change Continuous (fun y => coordinateDerivative i (fun z => Y z i) y)
        rw [hfeq]
        exact (EuclideanSpace.proj i).continuous.comp
          ((ContinuousLinearMap.apply ℝ (Vector n) (EuclideanSpace.single i 1)).continuous.comp hfderiv_cont)
      exact hF_cont.aestronglyMeasurable
    have h1 := MeasureTheory.setIntegral_map hE_meas hF_meas hL_meas.aemeasurable
    rw [hA_pre] at h1
    have h2 : ∫ y in E, F y ∂(Measure.map L volume) = M.det⁻¹ * ∫ y in E, F y := by
      rw [hmap, Measure.restrict_smul, integral_smul_measure, hL_det,
        abs_of_pos (inv_pos.mpr hMdet_pos), ENNReal.toReal_ofReal (inv_pos.mpr hMdet_pos).le,
        smul_eq_mul]
    have h3 : ∫ x in A, F (L x) = M.det⁻¹ * ∫ y in E, F y := by
      rw [← h1, h2]
    calc
      M.det * ∫ x in A, F (L x) = M.det * (M.det⁻¹ * ∫ y in E, F y) := by rw [h3]
      _ = ∫ y in E, F y := by field_simp [hMdet_pos.ne']
  exact le_sSup ⟨X, hXsmooth, hXsupp, hXnorm, by rw [hint_eq]⟩

-- ## Section 2: Explicit 1D ball-coordinate diffeomorphisms `H_m : (-1, 1) ≃ (0, 1)`

private noncomputable def psiVal (m : ℕ) (t : ℝ) : ℝ :=
  match m with
  | 0 => 1
  | 1 => Real.sqrt (1 - t ^ 2)
  | 2 => 1 - t ^ 2
  | _ => (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)

private noncomputable def cVal (m : ℕ) : ℝ :=
  match m with
  | 0 => 2
  | 1 => Real.pi / 2
  | 2 => 4 / 3
  | _ => 3 * Real.pi / 8

private noncomputable def Hfun (m : ℕ) (t : ℝ) : ℝ :=
  match m with
  | 0 => (t + 1) / 2
  | 1 => (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t + Real.pi / 2) / Real.pi
  | 2 => (3 * t - t ^ 3 + 2) / 4
  | _ => (t * (5 - 2 * t ^ 2) * Real.sqrt (1 - t ^ 2) +
      3 * Real.arcsin t + 3 * Real.pi / 2) / (3 * Real.pi)

private lemma cVal_pos (m : ℕ) : 0 < cVal m := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases m with _ | _ | _ | m <;> simp only [cVal] <;> linarith

private lemma psiVal_pos (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < psiVal m t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rcases m with _ | _ | _ | m
  · simp only [psiVal]; norm_num
  · simp only [psiVal]; exact Real.sqrt_pos.mpr h1
  · simp only [psiVal]; exact h1
  · simp only [psiVal]; exact mul_pos h1 (Real.sqrt_pos.mpr h1)

private lemma Hfun_continuous (m : ℕ) : Continuous (Hfun m) := by
  rcases m with _ | _ | _ | m
  · change Continuous (fun t : ℝ => (t + 1) / 2); fun_prop
  · change Continuous (fun t : ℝ => (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t + Real.pi / 2) / Real.pi); fun_prop
  · change Continuous (fun t : ℝ => (3 * t - t ^ 3 + 2) / 4); fun_prop
  · change Continuous (fun t : ℝ =>
      (t * (5 - 2 * t ^ 2) * Real.sqrt (1 - t ^ 2) + 3 * Real.arcsin t + 3 * Real.pi / 2) / (3 * Real.pi))
    fun_prop

private lemma Hfun_neg_one (m : ℕ) : Hfun m (-1) = 0 := by
  rcases m with _ | _ | _ | m
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_neg_one]
    rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero]
    ring
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_neg_one]
    rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero]
    ring

private lemma Hfun_one (m : ℕ) : Hfun m 1 = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases m with _ | _ | _ | m
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_one]
    rw [show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero,
      mul_zero, zero_add, add_halves, div_self hpi]
  · simp only [Hfun]; norm_num
  · simp only [Hfun, Real.arcsin_one]
    have h3pi : 3 * Real.pi ≠ 0 := by positivity
    rw [show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero,
      mul_zero, zero_add, show 3 * (Real.pi / 2) + 3 * Real.pi / 2 = 3 * Real.pi by ring,
      div_self h3pi]

private lemma Hfun_hasDerivAt (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (Hfun m) (psiVal m t / cVal m) t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1ne : 1 - t ^ 2 ≠ 0 := h1.ne'
  have hsq : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hne1 : t ≠ -1 := ne_of_gt ht.1
  have hne2 : t ≠ 1 := ne_of_lt ht.2
  have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := by
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hpow2).congr_deriv (by ring)
    exact hinner.sqrt h1ne
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
    Real.hasDerivAt_arcsin hne1 hne2
  rcases m with _ | _ | _ | m
  · change HasDerivAt (fun x : ℝ => (x + 1) / 2) (1 / 2) t
    simpa using ((hasDerivAt_id' t).add_const 1).div_const 2
  · change HasDerivAt (fun x : ℝ => (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x + Real.pi / 2) / Real.pi)
      (Real.sqrt (1 - t ^ 2) / (Real.pi / 2)) t
    have hmul := (hasDerivAt_id' t).mul hsqrt
    have hsum := (hmul.add harcsin).add_const (Real.pi / 2)
    have hdiv := hsum.div_const Real.pi
    refine hdiv.congr_deriv ?_
    field_simp [hsq, hpi]
    ring_nf
    rw [Real.sq_sqrt h1.le]
    ring
  · change HasDerivAt (fun x : ℝ => (3 * x - x ^ 3 + 2) / 4) ((1 - t ^ 2) / (4 / 3)) t
    have hpow3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h1' := ((hasDerivAt_id' t).const_mul 3).sub hpow3
    have h2' := (h1'.add_const 2).div_const 4
    exact h2'.congr_deriv (by ring)
  · change HasDerivAt (fun x : ℝ =>
        (x * (5 - 2 * x ^ 2) * Real.sqrt (1 - x ^ 2) + 3 * Real.arcsin x + 3 * Real.pi / 2) / (3 * Real.pi))
      ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2) / (3 * Real.pi / 8)) t
    have hpoly : HasDerivAt (fun x : ℝ => x * (5 - 2 * x ^ 2)) (5 - 6 * t ^ 2) t := by
      have hp1 : HasDerivAt (fun x : ℝ => 5 - 2 * x ^ 2) (-4 * t) t :=
        ((hasDerivAt_const t (5 : ℝ)).sub (hpow2.const_mul 2)).congr_deriv (by ring)
      exact ((hasDerivAt_id' t).mul hp1).congr_deriv (by ring)
    have hmul := hpoly.mul hsqrt
    have hsum := (hmul.add (harcsin.const_mul 3)).add_const (3 * Real.pi / 2)
    have hdiv := hsum.div_const (3 * Real.pi)
    refine hdiv.congr_deriv ?_
    field_simp [hsq, hpi]
    ring_nf
    rw [Real.sq_sqrt h1.le]
    ring

private lemma Hfun_contDiffAt (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (Hfun m) t := by
  have h1ne : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2).ne'
  have hne1 : t ≠ -1 := ne_of_gt ht.1
  have hne2 : t ≠ 1 := ne_of_lt ht.2
  have hsqrt : ContDiffAt ℝ ∞ (fun x : ℝ => Real.sqrt (1 - x ^ 2)) t :=
    ContDiffAt.sqrt (by fun_prop) h1ne
  have harcsin : ContDiffAt ℝ ∞ Real.arcsin t := Real.contDiffAt_arcsin hne1 hne2
  rcases m with _ | _ | _ | m
  · change ContDiffAt ℝ ∞ (fun x : ℝ => (x + 1) / 2) t; fun_prop
  · change ContDiffAt ℝ ∞ (fun x : ℝ => (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x + Real.pi / 2) / Real.pi) t
    exact ((((contDiffAt_id.mul hsqrt).add harcsin).add contDiffAt_const).div_const Real.pi)
  · change ContDiffAt ℝ ∞ (fun x : ℝ => (3 * x - x ^ 3 + 2) / 4) t; fun_prop
  · change ContDiffAt ℝ ∞ (fun x : ℝ =>
      (x * (5 - 2 * x ^ 2) * Real.sqrt (1 - x ^ 2) + 3 * Real.arcsin x + 3 * Real.pi / 2) / (3 * Real.pi)) t
    have hpoly : ContDiffAt ℝ ∞ (fun x : ℝ => x * (5 - 2 * x ^ 2)) t := by fun_prop
    exact ((((hpoly.mul hsqrt).add (contDiffAt_const.mul harcsin)).add
      contDiffAt_const).div_const (3 * Real.pi))

private lemma Hfun_strictMonoOn (m : ℕ) : StrictMonoOn (Hfun m) (Set.Icc (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
  · exact (Hfun_continuous m).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(Hfun_hasDerivAt m ht).deriv]
    exact div_pos (psiVal_pos m ht) (cVal_pos m)

private lemma Hfun_exists_Ioo (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t ∈ Set.Ioo (-1 : ℝ) 1, Hfun m t = u := by
  have hmem : u ∈ Set.Icc (Hfun m (-1)) (Hfun m 1) := by
    rw [Hfun_neg_one, Hfun_one]
    exact ⟨hu.1.le, hu.2.le⟩
  obtain ⟨t, htIcc, htu⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (Hfun_continuous m).continuousOn hmem
  refine ⟨t, ⟨?_, ?_⟩, htu⟩
  · refine lt_of_le_of_ne htIcc.1 ?_
    rintro rfl
    rw [Hfun_neg_one] at htu
    linarith [hu.1]
  · refine lt_of_le_of_ne htIcc.2 ?_
    rintro rfl
    rw [Hfun_one] at htu
    linarith [hu.2]

private noncomputable def invH (m : ℕ) (u : ℝ) : ℝ :=
  if h : u ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose (Hfun_exists_Ioo m h) else 0

private lemma invH_mem (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    invH m u ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [invH, dif_pos hu]
  exact (Classical.choose_spec (Hfun_exists_Ioo m hu)).1

private lemma Hfun_invH (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Hfun m (invH m u) = u := by
  simp only [invH, dif_pos hu]
  exact (Classical.choose_spec (Hfun_exists_Ioo m hu)).2

private lemma invH_Hfun (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    invH m (Hfun m t) = t := by
  have hmono := Hfun_strictMonoOn m
  have hu : Hfun m t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · rw [← Hfun_neg_one m]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    · rw [← Hfun_one m]
      exact hmono ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2
  have h1 : invH m (Hfun m t) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(invH_mem m hu).1.le, (invH_mem m hu).2.le⟩
  exact hmono.injOn h1 ⟨ht.1.le, ht.2.le⟩ (Hfun_invH m hu)

private lemma invH_contDiffAt_and_hasDerivAt (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (invH m) u ∧
    HasDerivAt (invH m) (cVal m / psiVal m (invH m u)) u := by
  let t := invH m u
  have ht : t ∈ Set.Ioo (-1 : ℝ) 1 := invH_mem m hu
  have htu : Hfun m t = u := Hfun_invH m hu
  have hderiv : HasDerivAt (Hfun m) (psiVal m t / cVal m) t := Hfun_hasDerivAt m ht
  have hd_pos : 0 < psiVal m t / cVal m := div_pos (psiVal_pos m ht) (cVal_pos m)
  let a : ℝ := psiVal m t / cVal m
  let f' : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => a * x
      map_add' := fun x y => mul_add a x y
      map_smul' := fun c x => by simp only [RingHom.id_apply, smul_eq_mul]; ring
      invFun := fun x => a⁻¹ * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hfderiv : HasFDerivAt (Hfun m) (f' : ℝ →L[ℝ] ℝ) t := by
    have hf'eq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (psiVal m t / cVal m) = (f' : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro x
      change x * a = a * x
      ring
    exact hf'eq ▸ hderiv.hasFDerivAt
  have hcd : ContDiffAt ℝ ∞ (Hfun m) t := Hfun_contDiffAt m ht
  have hstrict : HasStrictFDerivAt (Hfun m) (f' : ℝ →L[ℝ] ℝ) t :=
    hcd.hasStrictFDerivAt' hfderiv (by simp)
  let g := hcd.localInverse hfderiv (by simp)
  have hg_cd : ContDiffAt ℝ ∞ g u := by
    rw [← htu]
    exact hcd.to_localInverse hfderiv (by simp)
  have hg_fderiv : HasStrictFDerivAt g (f'.symm : ℝ →L[ℝ] ℝ) u := by
    rw [← htu]
    exact hstrict.to_localInverse
  have hright_inv : ∀ᶠ y in nhds u, Hfun m (g y) = y := by
    rw [← htu]
    exact hstrict.eventually_right_inverse
  have hg_mem : ∀ᶠ y in nhds u, g y ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hg_cont : ContinuousAt g u := hg_cd.continuousAt
    have hgu : g u = t := by
      rw [← htu]
      exact hcd.localInverse_apply_image hfderiv (by simp)
    exact hg_cont.eventually (isOpen_Ioo.mem_nhds (hgu.symm ▸ ht))
  have heq : invH m =ᶠ[nhds u] g := by
    filter_upwards [hright_inv, hg_mem, isOpen_Ioo.mem_nhds hu] with y hy1 hy2 _
    have := invH_Hfun m hy2
    rwa [hy1] at this
  constructor
  · exact hg_cd.congr_of_eventuallyEq heq
  · have hg_deriv : HasDerivAt g (cVal m / psiVal m t) u :=
      (hg_fderiv.hasFDerivAt.hasDerivAt).congr_deriv (by
        change a⁻¹ * 1 = cVal m / psiVal m t
        dsimp only [a]
        rw [inv_div, mul_one])
    exact hg_deriv.congr_of_eventuallyEq heq

private lemma prod_cVal_eq_volume_ball {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    ∏ k : Fin n, cVal (n - 1 - k.val) =
      (volume (Metric.ball (0 : Vector n) 1)).toReal := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  interval_cases n
  · rw [EuclideanSpace.volume_ball_fin_two]
    simp [Fin.prod_univ_two, cVal, ENNReal.toReal_ofReal hpi]
  · rw [EuclideanSpace.volume_ball_fin_three]
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, cVal,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  · have h4 : volume (Metric.ball (0 : Vector 4) 1) =
        ENNReal.ofReal 1 ^ Module.finrank ℝ (Vector 4) *
          ENNReal.ofReal (Real.pi ^ 2 / (Nat.factorial 2 : ℝ)) :=
      InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) 0 1
    rw [h4]
    have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.prod_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, cVal,
      ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
    norm_num
    ring

-- ## Section 3: Polynomial Knothe-Ball transport map on `(-M, M)^n`

private noncomputable def Ipow (m : ℕ) (M : ℝ) : ℝ :=
  (M ^ (m + 1) - (-M) ^ (m + 1)) / ((m : ℝ) + 1)

private noncomputable def Jpow (m : ℕ) (M u : ℝ) : ℝ :=
  (u ^ (m + 1) - (-M) ^ (m + 1)) / ((m : ℝ) + 1)

private lemma integral_pow_Ipow (m : ℕ) (M : ℝ) :
    ∫ t in (-M)..M, t ^ m = Ipow m M := by
  rw [integral_pow]; rfl

private lemma integral_pow_Jpow (m : ℕ) (M u : ℝ) :
    ∫ t in (-M)..u, t ^ m = Jpow m M u := by
  rw [integral_pow]; rfl

private lemma hasDerivAt_Jpow (m : ℕ) (M u : ℝ) :
    HasDerivAt (fun t : ℝ => Jpow m M t) (u ^ m) u := by
  unfold Jpow
  have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1) - (-M) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
    have := ((hasDerivAt_id u).pow (m + 1)).sub_const ((-M) ^ (m + 1))
    simpa [Nat.add_sub_cancel] using this
  have h2 := h1.div_const ((m : ℝ) + 1)
  have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  refine h2.congr_deriv ?_
  push_cast
  rw [mul_div_right_comm, div_self hne, one_mul]

private noncomputable def evalVec {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (x : Vector n) : ℝ :=
  MvPolynomial.eval (fun i : Fin n => x i) q

private noncomputable def rho {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : ℕ) (x : Vector n) : ℝ :=
  ∑ α ∈ q.support, q.coeff α *
    ∏ i : Fin n, if i.val < k then (x i) ^ (α i) else Ipow (α i) M

private noncomputable def Fcum {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) : ℝ :=
  ∑ α ∈ q.support, q.coeff α *
    ∏ i : Fin n,
      if i.val < k.val then (x i) ^ (α i)
      else if i = k then Jpow (α i) M (x k)
      else Ipow (α i) M

private noncomputable def updVec {n : ℕ} (x : Vector n) (k : Fin n) (t : ℝ) : Vector n :=
  WithLp.toLp 2 (Function.update x.ofLp k t)

private lemma updVec_apply {n : ℕ} (x : Vector n) (k : Fin n) (t : ℝ) (i : Fin n) :
    updVec x k t i = if i = k then t else x i := by
  change Function.update x.ofLp k t i = if i = k then t else x i
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

private lemma updVec_continuous {n : ℕ} (x : Vector n) (k : Fin n) :
    Continuous (fun t : ℝ => updVec x k t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i = k
  · subst hi; simp [Function.update_self]; exact continuous_id
  · simp [Function.update_of_ne hi]; exact continuous_const

private lemma contDiff_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    have h1 : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum' {ι : Type*} {t₀ : ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | @insert a s ha ih =>
    have h1 : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rho_n {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ) (x : Vector n) :
    rho q M n x = evalVec q x := by
  unfold rho evalVec
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [i.isLt]

private lemma rho_contDiff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (rho q M k) := by
  unfold rho
  refine ContDiff.sum fun α _ => ContDiff.mul contDiff_const ?_
  refine contDiff_finset_prod' Finset.univ _ fun i _ => ?_
  split_ifs
  · exact ((EuclideanSpace.proj i : Vector n →L[ℝ] ℝ).contDiff).pow (α i)
  · exact contDiff_const

private lemma Fcum_contDiff {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ) (k : Fin n) :
    ContDiff ℝ ∞ (Fcum q M k) := by
  unfold Fcum
  refine ContDiff.sum fun α _ => ContDiff.mul contDiff_const ?_
  refine contDiff_finset_prod' Finset.univ _ fun i _ => ?_
  split_ifs
  · exact ((EuclideanSpace.proj i : Vector n →L[ℝ] ℝ).contDiff).pow (α i)
  · unfold Jpow
    exact ((((EuclideanSpace.proj k : Vector n →L[ℝ] ℝ).contDiff).pow (α i + 1)).sub contDiff_const).div_const _
  · exact contDiff_const

private lemma rho_eq_integral_succ {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) :
    rho q M k.val x = ∫ t in (-M)..M, rho q M (k.val + 1) (updVec x k t) := by
  unfold rho
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsplit : ∀ t : ℝ,
        (∏ i : Fin n, if i.val < k.val + 1 then (updVec x k t i) ^ (α i) else Ipow (α i) M) =
          (∏ i ∈ Finset.univ.erase k,
            if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M) * t ^ (α k) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        have hlt : i.val < k.val + 1 ↔ i.val < k.val := by
          have : i.val ≠ k.val := fun h => hne (Fin.ext h)
          omega
        simp [hlt, updVec_apply, hne]
      · simp [updVec_apply]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul, integral_pow_Ipow]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin n => if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M)
      (Finset.mem_univ k), mul_comm]
    simp
  · intro α _
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    split_ifs
    · have hcont : Continuous (fun t : ℝ => updVec x k t i) := by
        simp_rw [updVec_apply]; split_ifs <;> fun_prop
      exact hcont.pow (α i)
    · exact continuous_const

private lemma Fcum_eq_integral_succ {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) :
    Fcum q M k x = ∫ t in (-M)..(x k), rho q M (k.val + 1) (updVec x k t) := by
  unfold Fcum rho
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsplit : ∀ t : ℝ,
        (∏ i : Fin n, if i.val < k.val + 1 then (updVec x k t i) ^ (α i) else Ipow (α i) M) =
          (∏ i ∈ Finset.univ.erase k,
            if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M) * t ^ (α k) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        have hlt : i.val < k.val + 1 ↔ i.val < k.val := by
          have : i.val ≠ k.val := fun h => hne (Fin.ext h)
          omega
        simp [hlt, updVec_apply, hne]
      · simp [updVec_apply]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul, integral_pow_Jpow]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin n =>
        if i.val < k.val then (x i) ^ (α i)
        else if i = k then Jpow (α i) M (x k)
        else Ipow (α i) M)
      (Finset.mem_univ k), mul_comm]
    simp only [lt_self_iff_false, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    simp [hne]
  · intro α _
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    split_ifs
    · have hcont : Continuous (fun t : ℝ => updVec x k t i) := by
        simp_rw [updVec_apply]; split_ifs <;> fun_prop
      exact hcont.pow (α i)
    · exact continuous_const

private lemma rho_pos_on_cube {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x) :
    ∀ k : ℕ, k ≤ n → ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) →
      0 < rho q M k x := by
  have haux : ∀ d : ℕ, d ≤ n → ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) →
      0 < rho q M (n - d) x := by
    intro d
    induction d with
    | zero =>
      intro _ x hx
      rw [Nat.sub_zero, rho_n]
      exact hq x hx
    | succ d ih =>
      intro hd x hx
      let k : Fin n := ⟨n - (d + 1), by omega⟩
      have hk1 : k.val + 1 = n - d := by dsimp [k]; omega
      change 0 < rho q M k.val x
      rw [rho_eq_integral_succ q M k x, hk1]
      apply intervalIntegral.integral_pos (by linarith : -M < M)
      · exact ((rho_contDiff q M (n - d)).continuous.comp (updVec_continuous x k)).continuousOn
      · intro t ht
        apply (ih (by omega) (updVec x k t) _).le
        intro i
        rw [updVec_apply]
        split_ifs
        · exact ⟨ht.1.le, ht.2⟩
        · exact hx i
      · refine ⟨0, ⟨by linarith, by linarith⟩, ih (by omega) (updVec x k 0) ?_⟩
        intro i
        rw [updVec_apply]
        split_ifs
        · exact ⟨by linarith, by linarith⟩
        · exact hx i
  intro k hk x hx
  have := haux (n - k) (by omega) x hx
  rwa [Nat.sub_sub_self hk] at this

private noncomputable def Ufun {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) : ℝ :=
  Fcum q M k x / rho q M k.val x

private lemma Ufun_mem_Ioo {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    (k : Fin n) {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    Ufun q M k x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hxIcc : ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hrho_pos : 0 < rho q M k.val x := rho_pos_on_cube q hM hq k.val k.isLt.le x hxIcc
  have hcont : Continuous (fun t : ℝ => rho q M (k.val + 1) (updVec x k t)) :=
    (rho_contDiff q M (k.val + 1)).continuous.comp (updVec_continuous x k)
  have hpos_t : ∀ t ∈ Set.Icc (-M) M, 0 < rho q M (k.val + 1) (updVec x k t) := by
    intro t ht
    apply rho_pos_on_cube q hM hq (k.val + 1) k.isLt
    intro i; rw [updVec_apply]; split_ifs
    · exact ht
    · exact hxIcc i
  have hF_pos : 0 < Fcum q M k x := by
    rw [Fcum_eq_integral_succ]
    apply intervalIntegral.integral_pos (hx k).1 hcont.continuousOn
    · intro t ht; exact (hpos_t t ⟨ht.1.le, le_trans ht.2 (hx k).2.le⟩).le
    · exact ⟨((-M) + x k) / 2, ⟨by linarith [(hx k).1], by linarith [(hx k).1]⟩,
        hpos_t _ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩⟩
  have hrem_pos : 0 < ∫ t in (x k)..M, rho q M (k.val + 1) (updVec x k t) := by
    apply intervalIntegral.integral_pos (hx k).2 hcont.continuousOn
    · intro t ht; exact (hpos_t t ⟨le_trans (hx k).1.le ht.1.le, ht.2⟩).le
    · exact ⟨(x k + M) / 2, ⟨by linarith [(hx k).2], by linarith [(hx k).2]⟩,
        hpos_t _ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩⟩
  have hadd : Fcum q M k x + ∫ t in (x k)..M, rho q M (k.val + 1) (updVec x k t) =
      rho q M k.val x := by
    rw [Fcum_eq_integral_succ, rho_eq_integral_succ]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  unfold Ufun
  exact ⟨div_pos hF_pos hrho_pos, (div_lt_one hrho_pos).mpr (by linarith)⟩

private lemma coordinateDerivative_eq_deriv_line {n : ℕ} (f : Vector n → ℝ)
    (k : Fin n) (x : Vector n) (d : ℝ) (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single k (1 : ℝ))) d 0) :
    coordinateDerivative k f x = d := by
  unfold coordinateDerivative
  have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
    simpa using this
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single k (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma add_smul_single_apply {n : ℕ} (x : Vector n) (k : Fin n) (t : ℝ) (i : Fin n) :
    (x + t • EuclideanSpace.single k (1 : ℝ)) i = if i = k then x k + t else x i := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

private lemma rho_line_const {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    {j : ℕ} {k : Fin n} (hjk : j ≤ k.val) (x : Vector n) (t : ℝ) :
    rho q M j (x + t • EuclideanSpace.single k (1 : ℝ)) = rho q M j x := by
  unfold rho
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · have hne : i ≠ k := fun h => by subst h; omega
    rw [add_smul_single_apply, if_neg hne]
  · rfl

private lemma Ufun_line_const {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    {j k : Fin n} (hjk : j.val < k.val) (x : Vector n) (t : ℝ) :
    Ufun q M j (x + t • EuclideanSpace.single k (1 : ℝ)) = Ufun q M j x := by
  unfold Ufun
  rw [rho_line_const q M (by omega : j.val ≤ k.val)]
  congr 1
  unfold Fcum
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h1 h2
  · have hne : i ≠ k := fun h => by subst h; omega
    rw [add_smul_single_apply, if_neg hne]
  · have hne : j ≠ k := fun h => by subst h; omega
    rw [add_smul_single_apply, if_neg hne]
  · rfl

private lemma hasDerivAt_Fcum_line {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) :
    HasDerivAt (fun t : ℝ => Fcum q M k (x + t • EuclideanSpace.single k (1 : ℝ)))
      (rho q M (k.val + 1) x) 0 := by
  unfold Fcum rho
  have hterm : ∀ α ∈ q.support,
      HasDerivAt
        (fun t : ℝ => q.coeff α * ∏ i : Fin n,
          if i.val < k.val then ((x + t • EuclideanSpace.single k (1 : ℝ)) i) ^ (α i)
          else if i = k then Jpow (α i) M ((x + t • EuclideanSpace.single k (1 : ℝ)) k)
          else Ipow (α i) M)
        (q.coeff α * ∏ i : Fin n, if i.val < k.val + 1 then (x i) ^ (α i) else Ipow (α i) M) 0 := by
    intro α _
    have hrewrite : ∀ t : ℝ, (∏ i : Fin n,
          if i.val < k.val then ((x + t • EuclideanSpace.single k (1 : ℝ)) i) ^ (α i)
          else if i = k then Jpow (α i) M ((x + t • EuclideanSpace.single k (1 : ℝ)) k)
          else Ipow (α i) M) =
        (∏ i ∈ Finset.univ.erase k,
            if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M) *
          Jpow (α k) M (x k + t) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      simp only [lt_self_iff_false, ↓reduceIte, add_smul_single_apply]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [hne]
    simp_rw [hrewrite]
    have hJ : HasDerivAt (fun t : ℝ => Jpow (α k) M (x k + t)) ((x k) ^ (α k)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => x k + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x k)
      have hJ' : HasDerivAt (fun t : ℝ => Jpow (α k) M t) ((x k) ^ (α k)) (x k + (0 : ℝ)) := by
        simpa using hasDerivAt_Jpow (α k) M (x k)
      exact (hJ'.comp (0 : ℝ) hlin).congr_deriv (by ring)
    have hmul := (hJ.const_mul (∏ i ∈ Finset.univ.erase k,
        if i.val < k.val then (x i) ^ (α i) else Ipow (α i) M)).const_mul (q.coeff α)
    refine hmul.congr_deriv ?_
    congr 1
    symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin n => if i.val < k.val + 1 then (x i) ^ (α i) else Ipow (α i) M)
      (Finset.mem_univ k), mul_comm]
    simp only [Nat.lt_succ_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    have hlt : i.val < k.val + 1 ↔ i.val < k.val := by
      have : i.val ≠ k.val := fun h => hne (Fin.ext h)
      omega
    simp [hlt]
  exact hasDerivAt_finset_sum' q.support _ _ hterm

private noncomputable def zfun {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (k : Fin n) (x : Vector n) : ℝ :=
  invH (n - 1 - k.val) (Ufun q M k x)

private noncomputable def knotheMap {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (M : ℝ)
    (x : Vector n) : Vector n :=
  WithLp.toLp 2 (fun k : Fin n =>
    (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
      zfun q M k x)

private lemma sum_knotheMap_sq_lt_one {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    ∑ k : Fin n, (knotheMap q M x k) ^ 2 < 1 := by
  have hz_mem : ∀ j : Fin n, zfun q M j x ∈ Set.Ioo (-1 : ℝ) 1 := fun j =>
    invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)
  have h1z : ∀ j : Fin n, 0 < 1 - (zfun q M j x) ^ 2 := fun j => by
    nlinarith [(hz_mem j).1, (hz_mem j).2]
  have hsq_term : ∀ k : Fin n, (knotheMap q M x k) ^ 2 =
      (∏ j : Fin n, if j.val < k.val then (1 - (zfun q M j x) ^ 2) else 1) *
        (zfun q M k x) ^ 2 := by
    intro k
    change ((∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
      zfun q M k x) ^ 2 = _
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact Real.sq_sqrt (h1z j).le
    · norm_num
  have hind : ∀ m : ℕ, m ≤ n →
      (∑ k : Fin n, if k.val < m then (knotheMap q M x k) ^ 2 else 0) =
        1 - ∏ j : Fin n, if j.val < m then (1 - (zfun q M j x) ^ 2) else 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let km : Fin n := ⟨m, hm⟩
      have hsum_split : (∑ k : Fin n, if k.val < m + 1 then (knotheMap q M x k) ^ 2 else 0) =
          (∑ k : Fin n, if k.val < m then (knotheMap q M x k) ^ 2 else 0) +
            (knotheMap q M x km) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ km),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ km)]
        simp only [km, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ m := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
        have hlt : k.val < m + 1 ↔ k.val < m := by omega
        simp [hlt]
      have hprod_split : (∏ j : Fin n, if j.val < m + 1 then (1 - (zfun q M j x) ^ 2) else 1) =
          (∏ j : Fin n, if j.val < m then (1 - (zfun q M j x) ^ 2) else 1) *
            (1 - (zfun q M km x) ^ 2) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ km),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ km)]
        simp only [km, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, one_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        have hlt : j.val < m + 1 ↔ j.val < m := by omega
        simp [hlt]
      rw [hsum_split, ih (by omega), hsq_term km, hprod_split]
      ring
  have hfull := hind n le_rfl
  simp only [Fin.isLt, ↓reduceIte] at hfull
  rw [hfull]
  have hprod_pos : 0 < ∏ j : Fin n, (1 - (zfun q M j x) ^ 2) :=
    Finset.prod_pos fun j _ => h1z j
  linarith

private lemma knotheMap_contDiffAt {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    ContDiffAt ℝ ∞ (knotheMap q M) x := by
  have hxIcc : ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hz_cd : ∀ j : Fin n, ContDiffAt ℝ ∞ (zfun q M j) x := by
    intro j
    have hrho_ne : rho q M j.val x ≠ 0 :=
      (rho_pos_on_cube q hM hq j.val j.isLt.le x hxIcc).ne'
    have hU_cd : ContDiffAt ℝ ∞ (Ufun q M j) x :=
      ((Fcum_contDiff q M j).contDiffAt).div ((rho_contDiff q M j.val).contDiffAt) hrho_ne
    have hinv := (invH_contDiffAt_and_hasDerivAt (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)).1
    exact hinv.comp x hU_cd
  have hcoord : ∀ k : Fin n, ContDiffAt ℝ ∞ (fun y : Vector n => knotheMap q M y k) x := by
    intro k
    refine ContDiffAt.mul ?_ (hz_cd k)
    refine contDiffAt_finset_prod' Finset.univ _ fun j _ => ?_
    split_ifs
    · have hz_mem : zfun q M j x ∈ Set.Ioo (-1 : ℝ) 1 :=
        invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)
      have h1ne : 1 - (zfun q M j x) ^ 2 ≠ 0 := (by nlinarith [hz_mem.1, hz_mem.2] : 0 < 1 - (zfun q M j x) ^ 2).ne'
      exact ContDiffAt.sqrt (contDiffAt_const.sub ((hz_cd j).pow 2)) h1ne
    · exact contDiffAt_const
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr hcoord)

private lemma prod_psi_cancel {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (z : Fin n → ℝ)
    (hz : ∀ j : Fin n, z j ∈ Set.Ioo (-1 : ℝ) 1) :
    ∏ k : Fin n,
      ((∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (z j) ^ 2) else 1) /
        psiVal (n - 1 - k.val) (z k)) = 1 := by
  have h1 : ∀ j : Fin n, 0 < 1 - (z j) ^ 2 := fun j => by nlinarith [(hz j).1, (hz j).2]
  have hsq : ∀ j : Fin n, Real.sqrt (1 - (z j) ^ 2) ≠ 0 := fun j => (Real.sqrt_pos.mpr (h1 j)).ne'
  interval_cases n
  · simp [Fin.prod_univ_two, Fin.isValue, psiVal]
    exact hsq 0
  · simp [Fin.prod_univ_three, Fin.isValue, psiVal]
    have h0 := hsq 0; have h1' := hsq 1
    have hm0 := Real.sq_sqrt (h1 0).le
    generalize Real.sqrt (1 - z 0 ^ 2) = a at h0 hm0 ⊢
    generalize Real.sqrt (1 - z 1 ^ 2) = b at h1' ⊢
    rw [← hm0]
    field_simp
  · simp [Fin.prod_univ_four, Fin.isValue, psiVal]
    have h0 := hsq 0; have h1' := hsq 1; have h2' := hsq 2
    have hm0 := Real.sq_sqrt (h1 0).le; have hm1 := Real.sq_sqrt (h1 1).le
    generalize Real.sqrt (1 - z 0 ^ 2) = a at h0 hm0 ⊢
    generalize Real.sqrt (1 - z 1 ^ 2) = b at h1' hm1 ⊢
    generalize Real.sqrt (1 - z 2 ^ 2) = c at h2' ⊢
    rw [← hm0, ← hm1]
    field_simp

private lemma knotheMap_div_ge {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x)
    {x : Vector n} (hx : ∀ i : Fin n, x i ∈ Set.Ioo (-M) M) :
    (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal *
      evalVec q x / rho q M 0 x) ^ (1 / (n : ℝ)) ≤
      ∑ k : Fin n, coordinateDerivative k (fun y => knotheMap q M y k) x := by
  have hxIcc : ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hTdiff : DifferentiableAt ℝ (knotheMap q M) x :=
    (knotheMap_contDiffAt q hM hq hx).differentiableAt (by simp)
  let d : Fin n → ℝ := fun k =>
    (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
      (cVal (n - 1 - k.val) / psiVal (n - 1 - k.val) (zfun q M k x)) *
      (rho q M (k.val + 1) x / rho q M k.val x)
  have hd_eq : ∀ k : Fin n, coordinateDerivative k (fun y => knotheMap q M y k) x = d k := by
    intro k
    have hdiff_k : DifferentiableAt ℝ (fun y => knotheMap q M y k) x :=
      ((EuclideanSpace.proj k : Vector n →L[ℝ] ℝ).differentiableAt).comp x hTdiff
    apply coordinateDerivative_eq_deriv_line _ k x (d k) hdiff_k
    have hline_eq : (fun t : ℝ => knotheMap q M (x + t • EuclideanSpace.single k (1 : ℝ)) k) =
        fun t : ℝ =>
          (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) *
            invH (n - 1 - k.val) (Ufun q M k (x + t • EuclideanSpace.single k (1 : ℝ))) := by
      ext t
      change (∏ j : Fin n, if j.val < k.val then
          Real.sqrt (1 - (zfun q M j (x + t • EuclideanSpace.single k (1 : ℝ))) ^ 2) else 1) *
          zfun q M k (x + t • EuclideanSpace.single k (1 : ℝ)) = _
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hjk
      · unfold zfun
        rw [Ufun_line_const q M hjk x t]
      · rfl
    rw [hline_eq]
    have hU_deriv : HasDerivAt (fun t : ℝ => Ufun q M k (x + t • EuclideanSpace.single k (1 : ℝ)))
        (rho q M (k.val + 1) x / rho q M k.val x) 0 := by
      have hU_eq : (fun t : ℝ => Ufun q M k (x + t • EuclideanSpace.single k (1 : ℝ))) =
          fun t : ℝ => Fcum q M k (x + t • EuclideanSpace.single k (1 : ℝ)) / rho q M k.val x := by
        ext t
        unfold Ufun
        rw [rho_line_const q M le_rfl x t]
      rw [hU_eq]
      exact (hasDerivAt_Fcum_line q M k x).div_const (rho q M k.val x)
    have hinv_deriv := (invH_contDiffAt_and_hasDerivAt (n - 1 - k.val)
      (Ufun_mem_Ioo q hM hq k hx)).2
    have hinv' : HasDerivAt (invH (n - 1 - k.val))
        (cVal (n - 1 - k.val) / psiVal (n - 1 - k.val) (invH (n - 1 - k.val) (Ufun q M k x)))
        (Ufun q M k (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ))) := by
      simpa using hinv_deriv
    have hcomp := hinv'.comp (0 : ℝ) hU_deriv
    have hmul := hcomp.const_mul
      (∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1)
    exact hmul.congr_deriv (by dsimp only [d, zfun]; ring)
  simp_rw [hd_eq]
  have hd_pos : ∀ k : Fin n, 0 < d k := by
    intro k
    have hz_mem : ∀ j : Fin n, zfun q M j x ∈ Set.Ioo (-1 : ℝ) 1 := fun j =>
      invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx)
    have h1 : 0 < ∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1 :=
      Finset.prod_pos fun j _ => by
        split_ifs
        · exact Real.sqrt_pos.mpr (by nlinarith [(hz_mem j).1, (hz_mem j).2])
        · norm_num
    have h2 : 0 < cVal (n - 1 - k.val) / psiVal (n - 1 - k.val) (zfun q M k x) :=
      div_pos (cVal_pos _) (psiVal_pos _ (hz_mem k))
    have h3 : 0 < rho q M (k.val + 1) x / rho q M k.val x :=
      div_pos (rho_pos_on_cube q hM hq (k.val + 1) k.isLt x hxIcc)
        (rho_pos_on_cube q hM hq k.val k.isLt.le x hxIcc)
    exact mul_pos (mul_pos h1 h2) h3
  have hprod_d : ∏ k : Fin n, d k =
      (volume (Metric.ball (0 : Vector n) 1)).toReal * evalVec q x / rho q M 0 x := by
    have hsplit : ∏ k : Fin n, d k =
        (∏ k : Fin n, ((∏ j : Fin n, if j.val < k.val then Real.sqrt (1 - (zfun q M j x) ^ 2) else 1) /
          psiVal (n - 1 - k.val) (zfun q M k x))) *
        (∏ k : Fin n, cVal (n - 1 - k.val)) *
        (∏ k : Fin n, (rho q M (k.val + 1) x / rho q M k.val x)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [d]; ring
    have hpsi1 := prod_psi_cancel hn2 hn4 (fun j => zfun q M j x)
      (fun j => invH_mem (n - 1 - j.val) (Ufun_mem_Ioo q hM hq j hx))
    have hcball := prod_cVal_eq_volume_ball hn2 hn4
    have htele : ∏ k : Fin n, (rho q M (k.val + 1) x / rho q M k.val x) =
        evalVec q x / rho q M 0 x := by
      have hne : ∀ m ≤ n, rho q M m x ≠ 0 := fun m hm =>
        (rho_pos_on_cube q hM hq m hm x hxIcc).ne'
      rw [← rho_n q M x]
      interval_cases n
      · simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
        have h1 := hne 1 (by omega); have h0 := hne 0 (by omega)
        field_simp [h1, h0]
      · simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h2 := hne 2 (by omega); have h1 := hne 1 (by omega); have h0 := hne 0 (by omega)
        field_simp [h2, h1, h0]
      · have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [Fin.prod_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
        have h3 := hne 3 (by omega); have h2 := hne 2 (by omega)
        have h1 := hne 1 (by omega); have h0 := hne 0 (by omega)
        field_simp [h3, h2, h1, h0]
    rw [hsplit, hpsi1, one_mul, hcball, htele, mul_div_assoc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (1 / (n : ℝ))) d
    (fun _ _ => by positivity)
    (by simp [hn_pos.ne'])
    (fun k _ => (hd_pos k).le)
  have hprod_rpow : (∏ k : Fin n, d k) ^ (1 / (n : ℝ)) = ∏ k : Fin n, d k ^ (1 / (n : ℝ)) :=
    (Real.finsetProd_rpow Finset.univ d (fun k _ => (hd_pos k).le) (1 / (n : ℝ))).symm
  rw [← hprod_d, hprod_rpow]
  have hsum_eq : ∑ k : Fin n, (1 / (n : ℝ)) * d k = (1 / (n : ℝ)) * ∑ k : Fin n, d k := by
    rw [← Finset.mul_sum]
  rw [hsum_eq] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hn_pos.le
  have hsimp : (n : ℝ) * ((1 / (n : ℝ)) * ∑ k : Fin n, d k) = ∑ k : Fin n, d k := by
    field_simp [hn_pos.ne']
  linarith

-- ## Section 4: Cube integral, Urysohn + Stone-Weierstrass approximation, cutoff, and main proof

private lemma rho_zero_eq_setIntegral {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {M : ℝ} (hM : 0 < M) :
    rho q M 0 0 = ∫ x in {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}, evalVec q x := by
  let Qpi : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-M) M
  let Q : Set (Vector n) := {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}
  have hQ_eq : Q = WithLp.toLp 2 '' Qpi := by
    ext x
    simp only [Q, Qpi, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro hx; exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hvp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Vector n) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → Vector n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.measurableEmbedding
  have hchange : ∫ x in Q, evalVec q x = ∫ y in Qpi, MvPolynomial.eval y q := by
    rw [hQ_eq, hvp.setIntegral_image_emb hemb]
    rfl
  rw [hchange]
  unfold rho
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hQpi_meas : MeasurableSet Qpi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQpi_comp : IsCompact Qpi := isCompact_univ_pi fun _ => isCompact_Icc
  have hterm_int : ∀ α ∈ q.support,
      IntegrableOn (fun y : Fin n → ℝ => q.coeff α * ∏ i : Fin n, y i ^ (α i)) Qpi volume := by
    intro α _
    have hcont : Continuous (fun y : Fin n → ℝ => q.coeff α * ∏ i : Fin n, y i ^ (α i)) :=
      continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow (α i))
    exact hcont.continuousOn.integrableOn_compact hQpi_comp
  have heval : (fun y : Fin n → ℝ => MvPolynomial.eval y q) =
      fun y : Fin n → ℝ => ∑ α ∈ q.support, q.coeff α * ∏ i : Fin n, y i ^ (α i) := by
    ext y; rw [MvPolynomial.eval_eq']
  rw [heval, integral_finsetSum _ hterm_int]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul]
  congr 1
  have hind : (fun y : Fin n → ℝ => Qpi.indicator (fun y => ∏ i : Fin n, y i ^ (α i)) y) =
      fun y : Fin n → ℝ => ∏ i : Fin n, (Set.Icc (-M) M).indicator (fun t : ℝ => t ^ (α i)) (y i) := by
    ext y
    by_cases hy : y ∈ Qpi
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Qpi, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [← integral_indicator hQpi_meas, hind,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M), integral_pow_Ipow]

private lemma exists_poly_approx {n : ℕ} {A : Set (Vector n)} (hmeas : MeasurableSet A)
    {M : ℝ} (hM : 0 < M) (hAsub : A ⊆ Metric.ball (0 : Vector n) (M / 2))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (q : MvPolynomial (Fin n) ℝ) (K : Set (Vector n)),
      K ⊆ A ∧ MeasurableSet K ∧
      (∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → δ ≤ evalVec q x) ∧
      (∀ x ∈ K, 1 ≤ evalVec q x) ∧
      (volume.real A - ε / 2 ≤ volume.real K) ∧
      (∫ x in {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}, evalVec q x ≤
        (1 + 3 * δ) * (volume.real A + ε / 2) +
          3 * δ * volume.real {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}) := by
  let Q : Set (Vector n) := {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}
  have hQ_eq : Q = WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin n => Set.Icc (-M) M) := by
    ext x
    simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx => ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ => h ▸ hy⟩
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hQ_meas : MeasurableSet Q := hQ_comp.measurableSet
  have hball_sub_Q : Metric.ball (0 : Vector n) (M / 2) ⊆ Q := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono hAsub)
  have hQ_fin : volume Q ≠ ⊤ := hQ_comp.measure_lt_top.ne
  have hε2_ne : ENNReal.ofReal (ε / 2) ≠ 0 := by simp [hε]
  obtain ⟨U₀, hAU₀, hU₀_open, hU₀_lt⟩ := A.exists_isOpen_lt_add hA_fin hε2_ne
  let U : Set (Vector n) := U₀ ∩ Metric.ball (0 : Vector n) (M / 2)
  have hAU : A ⊆ U := Set.subset_inter hAU₀ hAsub
  have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
  have hU_sub_Q : U ⊆ Q := Set.inter_subset_right.trans hball_sub_Q
  have hU_le : volume U ≤ volume A + ENNReal.ofReal (ε / 2) :=
    (measure_mono Set.inter_subset_left).trans hU₀_lt.le
  obtain ⟨K, hKA, hK_comp, hK_closed, hK_lt⟩ :=
    hmeas.exists_isCompact_isClosed_lt_add hA_fin hε2_ne
  have hdisj : Disjoint K Uᶜ := Set.disjoint_compl_right_iff_subset.mpr (hKA.trans hAU)
  obtain ⟨h, hU0, hK1, h01⟩ := exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl hK_closed hdisj.symm
  let coordHom : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Vector n, ℝ) :=
    MvPolynomial.aeval (fun i : Fin n => (⟨fun x : Vector n => x i, (EuclideanSpace.proj i).continuous⟩ : C(Vector n, ℝ)))
  let polyAlg : Subalgebra ℝ C(Vector n, ℝ) := coordHom.range
  have hsep : polyAlg.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hno
      push Not at hno
      exact hxy (by ext i; exact hno i)
    obtain ⟨i, hi⟩ := hex
    refine ⟨⇑(coordHom (MvPolynomial.X i)), ⟨coordHom (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    dsimp only [coordHom]
    rw [MvPolynomial.aeval_X]
    exact hi
  obtain ⟨g, hg, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep h hQ_comp hδ
  obtain ⟨q₀, hq₀⟩ := hg
  have hcoord_eval : ∀ (p : MvPolynomial (Fin n) ℝ) (x : Vector n),
      (coordHom p : Vector n → ℝ) x = evalVec p x := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C a => simp [coordHom, evalVec]
    | add p₁ p₂ ih₁ ih₂ => simp [coordHom, evalVec, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, ContinuousMap.mul_apply, ih]
      simp only [coordHom, evalVec, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
      rfl
  have hg_eval : ∀ x : Vector n, (g : Vector n → ℝ) x = evalVec q₀ x := by
    intro x
    rw [← hq₀]
    exact hcoord_eval q₀ x
  let q : MvPolynomial (Fin n) ℝ := q₀ + MvPolynomial.C (2 * δ)
  have hq_eval : ∀ x, evalVec q x = evalVec q₀ x + 2 * δ := by
    intro x; simp [q, evalVec]
  have hq_lo : ∀ x ∈ Q, δ ≤ evalVec q x := by
    intro x hx
    have ha := happrox x hx
    rw [hg_eval, Real.norm_eq_abs, abs_lt] at ha
    have hh0 : 0 ≤ h x := (h01 x).1
    rw [hq_eval]; linarith
  have hq_K : ∀ x ∈ K, 1 ≤ evalVec q x := by
    intro x hx
    have hxQ : x ∈ Q := hU_sub_Q (hAU (hKA hx))
    have ha := happrox x hxQ
    have h1x : h x = 1 := hK1 hx
    rw [hg_eval, h1x, Real.norm_eq_abs, abs_lt] at ha
    rw [hq_eval]; linarith
  have hK_vol : volume.real A - ε / 2 ≤ volume.real K := by
    have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_fin, ENNReal.ofReal_ne_top⟩) hK_lt.le
    rw [ENNReal.toReal_add hK_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h1
    change volume.real A ≤ volume.real K + ε / 2 at h1
    linarith
  have hU_vol : volume.real U ≤ volume.real A + ε / 2 := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_fin, ENNReal.ofReal_ne_top⟩) hU_le
    rw [ENNReal.toReal_add hA_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h1
    exact h1
  have hint_ub : ∫ x in Q, evalVec q x ≤
      (1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q := by
    have hq_cont : Continuous (evalVec q) := by
      have : evalVec q = fun x => (coordHom q : Vector n → ℝ) x := by
        ext x; exact (hcoord_eval q x).symm
      rw [this]
      exact (coordHom q).continuous
    have hq_int : IntegrableOn (evalVec q) Q volume := hq_cont.continuousOn.integrableOn_compact hQ_comp
    have hpt : ∀ x ∈ Q, evalVec q x ≤
        U.indicator (fun _ => (1 + 3 * δ : ℝ)) x + (3 * δ : ℝ) := by
      intro x hx
      have ha := happrox x hx
      rw [hg_eval, Real.norm_eq_abs, abs_lt] at ha
      rw [hq_eval]
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        linarith [(h01 x).2]
      · rw [Set.indicator_of_notMem hxU]
        have hx0 : h x = 0 := hU0 hxU
        linarith
    have hU_int : IntegrableOn (U.indicator (fun _ => (1 + 3 * δ : ℝ))) Q volume :=
      (integrableOn_const (hs := hQ_fin)).indicator hU_open.measurableSet
    have hconst_int : IntegrableOn (fun _ : Vector n => (3 * δ : ℝ)) Q volume :=
      integrableOn_const (hs := hQ_fin)
    have hle := setIntegral_mono_on hq_int (hU_int.add hconst_int) hQ_meas hpt
    simp only [Pi.add_apply] at hle
    rw [integral_add hU_int hconst_int, setIntegral_indicator hU_open.measurableSet,
      Set.inter_eq_self_of_subset_right hU_sub_Q, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul] at hle
    nlinarith
  exact ⟨q, K, hKA, hK_closed.measurableSet, hq_lo, hq_K, hK_vol, hint_ub⟩

private lemma euclid_isoperimetric {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (A : Set (Vector n)) (hmeas : MeasurableSet A) (hbdd : Bornology.IsBounded A)
    (hvol : 0 < volume A) :
    (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) * volume A ^ (n - 1) ≤
      euclidPerimeter A ^ n := by
  by_cases htop : euclidPerimeter A = ⊤
  · rw [htop, ENNReal.top_pow (by omega)]
    exact le_top
  obtain ⟨R, hA_ball0⟩ := hbdd.subset_ball (0 : Vector n)
  let M : ℝ := 2 * (max R 1)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hAsub : A ⊆ Metric.ball (0 : Vector n) (M / 2) :=
    hA_ball0.trans (Metric.ball_subset_ball (by dsimp [M]; linarith [le_max_left R 1]))
  let Q : Set (Vector n) := {x : Vector n | ∀ i : Fin n, x i ∈ Set.Icc (-M) M}
  let Qopen : Set (Vector n) := {x : Vector n | ∀ i : Fin n, x i ∈ Set.Ioo (-M) M}
  have hQopen_open : IsOpen Qopen := by
    have : Qopen = ⋂ i : Fin n, (fun x : Vector n => x i) ⁻¹' Set.Ioo (-M) M := by
      ext x; simp [Qopen]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hballM_sub_Qopen : Metric.ball (0 : Vector n) M ⊆ Qopen := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hQ_eq : Q = WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin n => Set.Icc (-M) M) := by
    ext x
    simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx => ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ => h ▸ hy⟩
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hAsub)
  have hvolR_pos : 0 < volume.real A := ENNReal.toReal_pos hvol.ne' hA_fin
  have hball_fin : volume (Metric.ball (0 : Vector n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hball_pos : 0 < (volume (Metric.ball (0 : Vector n) 1)).toReal := by
    rw [← prod_cVal_eq_volume_ball hn2 hn4]
    exact Finset.prod_pos fun k _ => cVal_pos _
  -- Step A: For every ε, δ > 0, get a smooth cutoff of the Knothe map giving a lower bound on euclidPerimeter A
  have happrox_bound : ∀ ε δ : ℝ, 0 < ε → ε < volume.real A → 0 < δ →
      (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal /
        ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q)) ^ (1 / (n : ℝ)) *
        (volume.real A - ε / 2) ≤ (euclidPerimeter A).toReal := by
    intro ε δ hε hεA hδ
    obtain ⟨q, K, hKA, hK_meas, hq_lo, hq_K, hK_vol, hZ_ub⟩ :=
      exists_poly_approx hmeas hM_pos hAsub hε hδ
    have hq_pos : ∀ x : Vector n, (∀ i : Fin n, x i ∈ Set.Icc (-M) M) → 0 < evalVec q x :=
      fun x hx => lt_of_lt_of_le hδ (hq_lo x hx)
    let χ : ContDiffBump (0 : Vector n) :=
      { rIn := M / 2
        rOut := 3 * M / 4
        rIn_pos := by linarith
        rIn_lt_rOut := by linarith }
    have htsupp_sub : tsupport χ ⊆ Qopen := by
      rw [χ.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)).trans hballM_sub_Qopen
    let Y : Vector n → Vector n := fun x => χ x • knotheMap q M x
    have hY_smooth : ContDiff ℝ ∞ Y := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Qopen
      · exact χ.contDiff.contDiffAt.smul (knotheMap_contDiffAt q hM_pos hq_pos hx)
      · have hnot : x ∉ tsupport χ := fun h => hx (htsupp_sub h)
        have hzero : Y =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
          have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [Y, hχ0]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    have hY_supp : HasCompactSupport Y := by
      refine HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport ?_
      intro x hx
      by_contra hnot
      apply hx
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [Y, hχ0]
    have hY_norm : ∀ x : Vector n, ∑ i : Fin n, (Y x i) ^ 2 ≤ 1 := by
      intro x
      by_cases hx : x ∈ Qopen
      · have hT1 := (sum_knotheMap_sq_lt_one q hM_pos hq_pos hx).le
        have hχ0 : 0 ≤ χ x := χ.nonneg
        have hχ1 : χ x ≤ 1 := χ.le_one
        have hsq : ∑ i : Fin n, (Y x i) ^ 2 = (χ x) ^ 2 * ∑ i : Fin n, (knotheMap q M x i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Y, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hsq]
        have hχ2 : (χ x) ^ 2 ≤ 1 := by nlinarith
        nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (knotheMap q M x i)]
      · have hnot : x ∉ tsupport χ := fun h => hx (htsupp_sub h)
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [Y, hχ0]
    have hdiv_on_A : ∀ x ∈ A,
        ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) x =
          ∑ i : Fin n, coordinateDerivative i (fun z => knotheMap q M z i) x := by
      intro x hxA
      have hx_ball : x ∈ Metric.ball (0 : Vector n) χ.rIn := hAsub hxA
      have hχ_one : χ =ᶠ[nhds x] 1 := χ.eventuallyEq_one_of_mem_ball hx_ball
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold coordinateDerivative
      have heq : (fun z => Y z i) =ᶠ[nhds x] (fun z => knotheMap q M z i) := by
        filter_upwards [hχ_one] with z hz
        simp [Y, hz]
      rw [heq.fderiv_eq]
    have hZ_eq : ∀ x : Vector n, rho q M 0 x = ∫ y in Q, evalVec q y := by
      intro x
      rw [← rho_zero_eq_setIntegral q hM_pos]
      unfold rho
      simp only [Nat.not_lt_zero, ↓reduceIte]
    have hZ_pos : 0 < ∫ y in Q, evalVec q y := by
      rw [← rho_zero_eq_setIntegral q hM_pos]
      exact rho_pos_on_cube q hM_pos hq_pos 0 (Nat.zero_le n) 0 (fun _ => by simp [hM_pos.le])
    let C : ℝ := (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal /
      (∫ y in Q, evalVec q y)) ^ (1 / (n : ℝ))
    have hC_pos : 0 < C := by
      dsimp only [C]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hdiv_ge_K : ∀ x ∈ A, K.indicator (fun _ => C) x ≤
        ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) x := by
      intro x hxA
      rw [hdiv_on_A x hxA]
      have hxQopen : x ∈ Qopen := hballM_sub_Qopen (Metric.ball_subset_ball (by linarith) (hAsub hxA))
      have hge := knotheMap_div_ge hn2 hn4 q hM_pos hq_pos hxQopen
      rw [hZ_eq x] at hge
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        have hq1 : 1 ≤ evalVec q x := hq_K x hxK
        have h1 : (volume (Metric.ball (0 : Vector n) 1)).toReal / (∫ y in Q, evalVec q y) ≤
            (volume (Metric.ball (0 : Vector n) 1)).toReal * evalVec q x / (∫ y in Q, evalVec q y) := by
          rw [mul_div_right_comm]
          exact le_mul_of_one_le_right (div_nonneg hball_pos.le hZ_pos.le) hq1
        have h2 := Real.rpow_le_rpow (div_nonneg hball_pos.le hZ_pos.le) h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_left h2 hn_nn) hge
      · rw [Set.indicator_of_notMem hxK]
        have hnn : 0 ≤ (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal *
            evalVec q x / ∫ y in Q, evalVec q y) ^ (1 / (n : ℝ)) := by
          have hqx := hq_pos x (fun i => ⟨(hxQopen i).1.le, (hxQopen i).2.le⟩)
          exact mul_nonneg (Nat.cast_nonneg n)
            (Real.rpow_nonneg (div_nonneg (mul_nonneg hball_pos.le hqx.le) hZ_pos.le) _)
        exact le_trans hnn hge
    have hYdiv_int : IntegrableOn (fun x => ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) x) A volume := by
      have hcont : Continuous (fun x => ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) x) := by
        refine continuous_finsetSum _ fun i _ => ?_
        have hY1 : ContDiff ℝ 1 Y := hY_smooth.of_le (by simp)
        have hfderiv_cont : Continuous (fderiv ℝ Y) := hY1.continuous_fderiv (by decide)
        exact ((EuclideanSpace.proj i : Vector n →L[ℝ] ℝ).continuous.comp
          ((ContinuousLinearMap.apply ℝ (Vector n) (EuclideanSpace.single i 1)).continuous.comp hfderiv_cont)).congr
            (fun y => (coordinateDerivative_eq_fderiv_apply Y i y (hY_smooth.differentiable (by decide) y)).symm)
      exact (hcont.continuousOn.integrableOn_compact hQ_comp).mono_set (hAsub.trans (by
        intro x hx i
        have := hballM_sub_Qopen (Metric.ball_subset_ball (by linarith) hx) i
        exact ⟨this.1.le, this.2.le⟩))
    have hK_int : IntegrableOn (K.indicator (fun _ => C)) A volume :=
      (integrableOn_const (hs := hA_fin)).indicator hK_meas
    have hint_ge : C * volume.real K ≤ ∫ x in A, ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) x := by
      have h1 := setIntegral_mono_on hK_int hYdiv_int hmeas hdiv_ge_K
      rw [setIntegral_indicator hK_meas, Set.inter_eq_self_of_subset_right hKA,
        setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1
    have hperim_ge : ENNReal.ofReal (∫ x in A, ∑ i : Fin n, coordinateDerivative i (fun z => Y z i) x) ≤
        euclidPerimeter A := le_sSup ⟨Y, hY_smooth, hY_supp, hY_norm, rfl⟩
    have hperim_real : C * volume.real K ≤ (euclidPerimeter A).toReal := by
      have h1 := ENNReal.toReal_mono htop hperim_ge
      rw [ENNReal.toReal_ofReal (le_trans (mul_nonneg hC_pos.le ENNReal.toReal_nonneg) hint_ge)] at h1
      exact le_trans hint_ge h1
    have hC_ge : (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal /
        ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q)) ^ (1 / (n : ℝ)) ≤ C := by
      dsimp only [C]
      have hden_pos : 0 < (1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q := by
        have hQnn : 0 ≤ volume.real Q := ENNReal.toReal_nonneg
        positivity
      have hdiv_le : (volume (Metric.ball (0 : Vector n) 1)).toReal /
          ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q) ≤
          (volume (Metric.ball (0 : Vector n) 1)).toReal / (∫ y in Q, evalVec q y) :=
        div_le_div_of_nonneg_left hball_pos.le hZ_pos hZ_ub
      have hrpow := Real.rpow_le_rpow (div_nonneg hball_pos.le hden_pos.le) hdiv_le
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    have hmul_ge : (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal /
        ((1 + 3 * δ) * (volume.real A + ε / 2) + 3 * δ * volume.real Q)) ^ (1 / (n : ℝ)) *
        (volume.real A - ε / 2) ≤ C * volume.real K := by
      exact mul_le_mul hC_ge hK_vol (by linarith) hC_pos.le
    exact le_trans hmul_ge hperim_real
  -- Step B: Pass to the limit ε, δ → 0
  have hreal_bound : (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal / volume.real A) ^ (1 / (n : ℝ)) *
      volume.real A ≤ (euclidPerimeter A).toReal := by
    let f : ℝ → ℝ := fun t =>
      (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal /
        ((1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q)) ^ (1 / (n : ℝ)) *
        (volume.real A - t / 2)
    have hf_cont : ContinuousAt f 0 := by
      dsimp only [f]
      have hden_ne : (1 + 3 * (0 : ℝ)) * (volume.real A + 0 / 2) + 3 * 0 * volume.real Q ≠ 0 := by
        simpa using hvolR_pos.ne'
      have hquot_ne : (volume (Metric.ball (0 : Vector n) 1)).toReal /
          ((1 + 3 * (0 : ℝ)) * (volume.real A + 0 / 2) + 3 * 0 * volume.real Q) ≠ 0 :=
        div_ne_zero hball_pos.ne' hden_ne
      have hden_cont : ContinuousAt
          (fun t : ℝ => (1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q) 0 := by
        fun_prop
      have hquot_cont : ContinuousAt (fun t : ℝ =>
          (volume (Metric.ball (0 : Vector n) 1)).toReal /
            ((1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q)) 0 :=
        continuousAt_const.div hden_cont hden_ne
      have hrpow_cont : ContinuousAt (fun t : ℝ =>
          ((volume (Metric.ball (0 : Vector n) 1)).toReal /
            ((1 + 3 * t) * (volume.real A + t / 2) + 3 * t * volume.real Q)) ^ (1 / (n : ℝ))) 0 :=
        hquot_cont.rpow continuousAt_const (Or.inl hquot_ne)
      exact (continuousAt_const.mul hrpow_cont).mul (by fun_prop)
    have hf0 : f 0 = (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal / volume.real A) ^ (1 / (n : ℝ)) *
        volume.real A := by
      dsimp only [f]; simp
    rw [← hf0]
    have hseq : Filter.Tendsto (fun m : ℕ => f (volume.real A / (2 * ((m : ℝ) + 1))))
        Filter.atTop (nhds (f 0)) := by
      refine hf_cont.tendsto.comp ?_
      have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 := h1.const_mul (volume.real A / 2)
      rw [mul_zero] at h2
      exact h2.congr fun m => by rw [← div_eq_mul_inv, div_div]
    refine le_of_tendsto hseq (Filter.Eventually.of_forall fun m => ?_)
    have ht_pos : 0 < volume.real A / (2 * ((m : ℝ) + 1)) := by positivity
    have ht_lt : volume.real A / (2 * ((m : ℝ) + 1)) < volume.real A := by
      rw [div_lt_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    exact happrox_bound _ _ ht_pos ht_lt ht_pos
  -- Step C: Raise to the n-th power and convert to ℝ≥0∞
  have hreal_pow : (n : ℝ) ^ n * (volume (Metric.ball (0 : Vector n) 1)).toReal *
      volume.real A ^ (n - 1) ≤ (euclidPerimeter A).toReal ^ n := by
    have hlhs_nn : 0 ≤ (n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal / volume.real A) ^ (1 / (n : ℝ)) *
        volume.real A := by positivity
    have hpow := pow_le_pow_left₀ hlhs_nn hreal_bound n
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hcalc : ((n : ℝ) * ((volume (Metric.ball (0 : Vector n) 1)).toReal / volume.real A) ^ (1 / (n : ℝ)) *
        volume.real A) ^ n =
        (n : ℝ) ^ n * (volume (Metric.ball (0 : Vector n) 1)).toReal * volume.real A ^ (n - 1) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (((volume (Metric.ball (0 : Vector n) 1)).toReal / volume.real A) ^ (1 / (n : ℝ))),
        ← Real.rpow_mul (div_nonneg hball_pos.le hvolR_pos.le), one_div_mul_cancel hn_ne, Real.rpow_one]
      have hpow_split : volume.real A ^ n = volume.real A * volume.real A ^ (n - 1) :=
        calc
          volume.real A ^ n = volume.real A ^ ((n - 1) + 1) := congrArg (volume.real A ^ ·) (by omega)
          _ = volume.real A * volume.real A ^ (n - 1) := pow_succ' _ _
      rw [hpow_split]
      field_simp [hvolR_pos.ne']
    linarith
  have hconv := ENNReal.ofReal_le_ofReal hreal_pow
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop] at hconv
  have hlhs_eq : ENNReal.ofReal ((n : ℝ) ^ n * (volume (Metric.ball (0 : Vector n) 1)).toReal *
      volume.real A ^ (n - 1)) =
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) * volume A ^ (n - 1) := by
    rw [Measure.real_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal hball_fin, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hA_fin]
  rwa [hlhs_eq] at hconv

end OMA.CartanHadamardH2

theorem OMA.solution : OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1.H2 := by
  intro n g hn2 hn4 ⟨G, hconst⟩ A hmeas hbdd _ hmvol _ _
  obtain ⟨E, hEmeas, hEbdd, hEvol, hEperim⟩ :=
    OMA.CartanHadamardH2.linear_reduction g G hconst A hmeas hbdd
  have hEpos : 0 < MeasureTheory.volume E := by rwa [hEvol]
  have hiso := OMA.CartanHadamardH2.euclid_isoperimetric hn2 hn4 E hEmeas hEbdd hEpos
  rw [hEvol] at hiso
  exact hiso.trans (pow_le_pow_left' hEperim n)
