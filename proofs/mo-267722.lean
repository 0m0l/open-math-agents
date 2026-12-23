/-
Proof of MathOverflow question 267722: Different definitions of fractional Sobolev spaces
Source: https://mathoverflow.net/questions/267722
Credit: @Andyi955
-/
import OMAStatements.S_mo_267722

open MeasureTheory Filter Topology Real ComplexInnerProductSpace FourierTransform
open scoped SchwartzMap ENNReal NNReal BigOperators

namespace OMA.P_mo_267722

open OMA.S_mo_267722

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Helper: `L^2` squared norm as integral of squared pointwise norm -/

lemma L2_norm_sq_eq_integral_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : (‖f‖ ^ 2 : ℂ) = inner ℂ f f := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [L2.inner_def] at h1
  have h2 : (fun x => inner ℂ (f x) (f x)) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h2] at h1
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := (Lp.memLp f).norm.integrable_sq
  have h3 : ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint
  rw [h3] at h1
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)

lemma L2_real_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = inner ℝ f f := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h1, L2.inner_def]
  congr 1; ext x
  simp [sq]

/-! ### Module 1: Complex zero-extension from `L^2(Ω)` to `L^2(ℝ^d)` -/

noncomputable def extZeroFun {d : ℕ} (Ω : Set (Euc d))
    (u : Lp ℝ 2 (volume.restrict Ω)) : Euc d → ℂ :=
  Ω.indicator (fun x => (u x : ℂ))

lemma memLp_extZeroFun {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (extZeroFun Ω u) 2 (volume : Measure (Euc d)) := by
  have hu : MemLp (fun x => (u x : ℂ)) 2 (volume.restrict Ω) := by
    change MemLp (Complex.ofRealCLM ∘ (u : Euc d → ℝ)) 2 (volume.restrict Ω)
    exact Complex.ofRealCLM.comp_memLp u
  exact (memLp_indicator_iff_restrict hΩ.measurableSet).2 hu

noncomputable def extZero {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (u : Lp ℝ 2 (volume.restrict Ω)) : Lp ℂ 2 (volume : Measure (Euc d)) :=
  (memLp_extZeroFun hΩ u).toLp (extZeroFun Ω u)

lemma coeFn_extZero {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    (extZero hΩ u : Euc d → ℂ) =ᵐ[volume] extZeroFun Ω u :=
  MemLp.coeFn_toLp (memLp_extZeroFun hΩ u)

lemma extZero_add {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (u v : Lp ℝ 2 (volume.restrict Ω)) :
    extZero hΩ (u + v) = extZero hΩ u + extZero hΩ v := by
  apply Lp.ext
  have h1 : ((u + v : Lp ℝ 2 (volume.restrict Ω)) : Euc d → ℝ) =ᵐ[volume.restrict Ω]
      fun x => u x + v x := Lp.coeFn_add u v
  have h1' : ∀ᵐ x ∂volume, x ∈ Ω → (u + v : Lp ℝ 2 (volume.restrict Ω)) x = u x + v x :=
    (ae_restrict_iff' hΩ.measurableSet).1 h1
  filter_upwards [coeFn_extZero hΩ (u + v), Lp.coeFn_add (extZero hΩ u) (extZero hΩ v),
    coeFn_extZero hΩ u, coeFn_extZero hΩ v, h1'] with x hxu hadd hu hv huv
  rw [hxu, hadd, Pi.add_apply, hu, hv]
  by_cases hx : x ∈ Ω
  · simp only [extZeroFun, Set.indicator_of_mem hx, huv hx, Complex.ofReal_add]
  · simp only [extZeroFun, Set.indicator_of_notMem hx, add_zero]

lemma extZero_smul {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (c : ℝ) (u : Lp ℝ 2 (volume.restrict Ω)) :
    extZero hΩ (c • u) = (c : ℂ) • extZero hΩ u := by
  apply Lp.ext
  have h1 : ((c • u : Lp ℝ 2 (volume.restrict Ω)) : Euc d → ℝ) =ᵐ[volume.restrict Ω]
      fun x => c * u x := Lp.coeFn_smul c u
  have h1' : ∀ᵐ x ∂volume, x ∈ Ω → (c • u : Lp ℝ 2 (volume.restrict Ω)) x = c * u x :=
    (ae_restrict_iff' hΩ.measurableSet).1 h1
  filter_upwards [coeFn_extZero hΩ (c • u), Lp.coeFn_smul (c : ℂ) (extZero hΩ u),
    coeFn_extZero hΩ u, h1'] with x hxc hsmul hu hcu
  rw [hxc, hsmul, Pi.smul_apply, hu, smul_eq_mul]
  by_cases hx : x ∈ Ω
  · simp only [extZeroFun, Set.indicator_of_mem hx, hcu hx, Complex.ofReal_mul]
  · simp only [extZeroFun, Set.indicator_of_notMem hx, mul_zero]

lemma extZero_zero {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω) :
    extZero hΩ 0 = 0 := by
  apply Lp.ext
  have h1 : ((0 : Lp ℝ 2 (volume.restrict Ω)) : Euc d → ℝ) =ᵐ[volume.restrict Ω] 0 :=
    Lp.coeFn_zero _ _ _
  have h1' : ∀ᵐ x ∂volume, x ∈ Ω → (0 : Lp ℝ 2 (volume.restrict Ω)) x = 0 :=
    (ae_restrict_iff' hΩ.measurableSet).1 h1
  filter_upwards [coeFn_extZero hΩ 0, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc d)), h1'] with x hx0 h0 h0'
  rw [hx0, h0, Pi.zero_apply]
  by_cases hx : x ∈ Ω
  · simp only [extZeroFun, Set.indicator_of_mem hx, h0' hx, Complex.ofReal_zero]
  · simp only [extZeroFun, Set.indicator_of_notMem hx]

lemma extZero_sum {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℝ 2 (volume.restrict Ω)) :
    extZero hΩ (∑ i ∈ s, f i) = ∑ i ∈ s, extZero hΩ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extZero_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, extZero_add, ih]

lemma inner_extZero {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (u v : Lp ℝ 2 (volume.restrict Ω)) :
    inner ℂ (extZero hΩ u) (extZero hΩ v) = (inner ℝ u v : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (fun x => inner ℂ ((extZero hΩ u) x) ((extZero hΩ v) x)) =ᵐ[volume]
      Ω.indicator (fun x => ((inner ℝ (u x) (v x) : ℝ) : ℂ)) := by
    filter_upwards [coeFn_extZero hΩ u, coeFn_extZero hΩ v] with x hu hv
    rw [hu, hv]
    by_cases hx : x ∈ Ω
    · simp [extZeroFun, hx, RCLike.inner_apply, mul_comm]
    · simp [extZeroFun, hx]
  rw [integral_congr_ae hcongr, integral_indicator hΩ.measurableSet]
  have hint : Integrable (fun x => inner ℝ (u x) (v x)) (volume.restrict Ω) :=
    L2.integrable_inner u v
  exact Complex.ofRealCLM.integral_comp_comm hint

lemma norm_extZero {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    ‖extZero hΩ u‖ = ‖u‖ := by
  have hsq : ‖extZero hΩ u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h1 := inner_extZero hΩ u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  nlinarith [norm_nonneg (extZero hΩ u), norm_nonneg u]

/-! ### Module 2: Test functions as Schwartz maps, gradient and Laplacian Fourier identities -/

noncomputable def testToSchwartz {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) : 𝓢(Euc d, ℂ) :=
  (hφ.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ.1)

@[simp]
lemma testToSchwartz_apply {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (x : Euc d) :
    testToSchwartz hφ x = (φ x : ℂ) := rfl

lemma testFunction_eq_zero_of_not_mem {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) {x : Euc d} (hx : x ∉ Ω) : φ x = 0 := by
  by_contra hne
  exact hx (hφ.2.2 (subset_tsupport φ hne))

lemma norm_fderiv_sq_eq_sum {d : ℕ} (f : Euc d → ℝ) (x : Euc d) :
    ‖fderiv ℝ f x‖ ^ 2 =
      ∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2 := by
  set L : Euc d →L[ℝ] ℝ := fderiv ℝ f x
  set g : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm L
  have hnorm : ‖L‖ = ‖g‖ := ((InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map L).symm
  rw [hnorm, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right g]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) g = L (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [hi, Real.norm_eq_abs, sq_abs]

lemma lineDerivOp_testToSchwartz {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (m x : Euc d) :
    (LineDeriv.lineDerivOp m (testToSchwartz hφ)) x = ((fderiv ℝ φ x m : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) x m = ((fderiv ℝ φ x m : ℝ) : ℂ)
  have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
  have hcomp : fderiv ℝ (Complex.ofRealCLM ∘ φ) x = Complex.ofRealCLM.comp (fderiv ℝ φ x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  exact congrArg (fun L => L m) hcomp

lemma lineDerivOp_lineDerivOp_testToSchwartz {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (m x : Euc d) :
    (LineDeriv.lineDerivOp m (LineDeriv.lineDerivOp m (testToSchwartz hφ))) x =
      ((iteratedFDeriv ℝ 2 φ x ![m, m] : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfn : (LineDeriv.lineDerivOp m (testToSchwartz hφ) : Euc d → ℂ) =
      Complex.ofRealCLM ∘ (fun y => fderiv ℝ φ y m) := by
    ext y
    exact lineDerivOp_testToSchwartz hφ m y
  rw [hfn]
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.1.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)).differentiable (by simp) x
  have hdiff_m : DifferentiableAt ℝ (fun y => fderiv ℝ φ y m) x :=
    (ContinuousLinearMap.apply ℝ ℝ m).differentiableAt.comp x hdiff_fderiv
  have h1 : fderiv ℝ (Complex.ofRealCLM ∘ (fun y => fderiv ℝ φ y m)) x =
      Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ φ y m) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hdiff_m.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => fderiv ℝ φ y m) x =
      (ContinuousLinearMap.apply ℝ ℝ m).comp (fderiv ℝ (fderiv ℝ φ) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ m).hasFDerivAt.comp x hdiff_fderiv.hasFDerivAt).fderiv
  rw [h1, h2]
  simp [iteratedFDeriv_two_apply]

lemma fourier_lineDerivOp_norm_sq {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (i : Fin d) (ξ : Euc d) :
    ‖𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i) (testToSchwartz hφ)) ξ‖ ^ 2 =
      (2 * Real.pi * inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2 *
        ‖𝓕 (testToSchwartz hφ) ξ‖ ^ 2 := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have htg : (fun y : Euc d => inner ℝ y (e i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (e i)).hasTemperateGrowth
  have happ : ((2 * ↑Real.pi * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun y : Euc d => inner ℝ y (e i)) (𝓕 (testToSchwartz hφ))) ξ =
      (2 * ↑Real.pi * Complex.I) * (↑(inner ℝ ξ (e i)) * 𝓕 (testToSchwartz hφ) ξ) := by
    change (2 * ↑Real.pi * Complex.I) •
      (SchwartzMap.smulLeftCLM ℂ (fun y : Euc d => inner ℝ y (e i)) (𝓕 (testToSchwartz hφ)) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul, smul_eq_mul]
  rw [happ]
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  ring_nf
  rw [sq_abs]
  ring

lemma weighted_norm_sq_eq_sum_lineDerivOp {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (ξ : Euc d) :
    (2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 (testToSchwartz hφ) ξ‖ ^ 2 =
      ∑ i : Fin d, ‖𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i) (testToSchwartz hφ)) ξ‖ ^ 2 := by
  simp_rw [fourier_lineDerivOp_norm_sq hφ, ← Finset.sum_mul]
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  congr 1
  have hsq : ∑ i : Fin d, (inner ℝ ξ (e i)) ^ 2 = ‖ξ‖ ^ 2 := by
    have := e.sum_sq_norm_inner_right ξ
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  calc (2 * Real.pi * ‖ξ‖) ^ 2
      = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by ring
    _ = (2 * Real.pi) ^ 2 * ∑ i : Fin d, (inner ℝ ξ (e i)) ^ 2 := by rw [hsq]
    _ = ∑ i : Fin d, (2 * Real.pi * inner ℝ ξ (e i)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma integral_norm_fderiv_sq_eq_fourier {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) :
    ∫ x : Euc d, ‖fderiv ℝ φ x‖ ^ 2 =
      ∫ ξ : Euc d, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 (testToSchwartz hφ) ξ‖ ^ 2 := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have h1 : ∀ x : Euc d, ‖fderiv ℝ φ x‖ ^ 2 =
      ∑ i : Fin d, ‖(LineDeriv.lineDerivOp (e i) (testToSchwartz hφ)) x‖ ^ 2 := by
    intro x
    rw [norm_fderiv_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lineDerivOp_testToSchwartz hφ (e i) x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [h1, weighted_norm_sq_eq_sum_lineDerivOp hφ]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (SchwartzMap.integral_norm_sq_fourier (LineDeriv.lineDerivOp (e i) (testToSchwartz hφ))).symm
  · intro i _
    exact (SchwartzMap.memLp (𝓕 (LineDeriv.lineDerivOp (e i) (testToSchwartz hφ))) 2 volume).norm.integrable_sq
  · intro i _
    exact (SchwartzMap.memLp (LineDeriv.lineDerivOp (e i) (testToSchwartz hφ)) 2 volume).norm.integrable_sq

noncomputable def negLapSchwartz {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) : 𝓢(Euc d, ℂ) :=
  -(∑ i : Fin d, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i)
      (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i) (testToSchwartz hφ)))

lemma negLapSchwartz_apply {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (x : Euc d) :
    negLapSchwartz hφ x = ((-Laplacian.laplacian φ x : ℝ) : ℂ) := by
  simp only [negLapSchwartz, neg_apply, sum_apply, Complex.ofReal_neg]
  congr 1
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => lineDerivOp_lineDerivOp_testToSchwartz hφ _ x

lemma fourier_negLapSchwartz_apply {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (ξ : Euc d) :
    𝓕 (negLapSchwartz hφ) ξ = (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * 𝓕 (testToSchwartz hφ) ξ := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hmap : 𝓕 (negLapSchwartz hφ) =
      -(∑ i : Fin d, 𝓕 (LineDeriv.lineDerivOp (e i) (LineDeriv.lineDerivOp (e i) (testToSchwartz hφ)))) := by
    change SchwartzMap.fourierTransformCLM ℂ (negLapSchwartz hφ) = _
    simp only [negLapSchwartz, map_neg, map_sum]
    rfl
  rw [hmap]
  simp only [neg_apply, sum_apply]
  have hterm : ∀ i : Fin d,
      𝓕 (LineDeriv.lineDerivOp (e i) (LineDeriv.lineDerivOp (e i) (testToSchwartz hφ))) ξ =
      -(((2 * Real.pi * inner ℝ ξ (e i)) ^ 2 : ℝ) : ℂ) * 𝓕 (testToSchwartz hφ) ξ := by
    intro i
    have htg : (fun y : Euc d => inner ℝ y (e i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e i)).hasTemperateGrowth
    rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
    have happ1 : ((2 * ↑Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (fun y : Euc d => inner ℝ y (e i))
          ((2 * ↑Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (fun y : Euc d => inner ℝ y (e i)) (𝓕 (testToSchwartz hφ)))) ξ =
        (2 * ↑Real.pi * Complex.I) * (↑(inner ℝ ξ (e i)) *
          ((2 * ↑Real.pi * Complex.I) * (↑(inner ℝ ξ (e i)) * 𝓕 (testToSchwartz hφ) ξ))) := by
      change (2 * ↑Real.pi * Complex.I) •
        (SchwartzMap.smulLeftCLM ℂ (fun y : Euc d => inner ℝ y (e i)) _ ξ) = _
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul, smul_eq_mul]
      congr 1; congr 1
      change (2 * ↑Real.pi * Complex.I) •
        (SchwartzMap.smulLeftCLM ℂ (fun y : Euc d => inner ℝ y (e i)) (𝓕 (testToSchwartz hφ)) ξ) = _
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul, smul_eq_mul]
    rw [happ1]
    simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((2 : ℂ) * ↑Real.pi * ↑(inner ℝ ξ (e i))) ^ 2 * 𝓕 (testToSchwartz hφ) ξ * hI2
  simp_rw [hterm, neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2
  have hsq : ∑ i : Fin d, (inner ℝ ξ (e i)) ^ 2 = ‖ξ‖ ^ 2 := by
    have := e.sum_sq_norm_inner_right ξ
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  calc ∑ i : Fin d, (2 * Real.pi * inner ℝ ξ (e i)) ^ 2
      = (2 * Real.pi) ^ 2 * ∑ i : Fin d, (inner ℝ ξ (e i)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by rw [hsq]
    _ = (2 * Real.pi * ‖ξ‖) ^ 2 := by ring

lemma isTestFunction_sub {d : ℕ} {Ω : Set (Euc d)} {φ ψ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (hψ : IsTestFunction Ω ψ) :
    IsTestFunction Ω (fun x => φ x - ψ x) := by
  refine ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1, ?_⟩
  exact (tsupport_sub (f := φ) (g := ψ)).trans (Set.union_subset hφ.2.2 hψ.2.2)

lemma testToSchwartz_sub {d : ℕ} {Ω : Set (Euc d)} {φ ψ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) (hψ : IsTestFunction Ω ψ) :
    testToSchwartz (isTestFunction_sub hφ hψ) = testToSchwartz hφ - testToSchwartz hψ := by
  ext x
  change ((φ x - ψ x : ℝ) : ℂ) = (φ x : ℂ) - (ψ x : ℂ)
  exact Complex.ofReal_sub _ _

lemma dist_toLp_extZero_sq {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Euc d → ℝ} (hφ : IsTestFunction Ω φ) (u : Lp ℝ 2 (volume.restrict Ω)) :
    ‖(testToSchwartz hφ).toLp 2 volume - extZero hΩ u‖ ^ 2 = ∫ x in Ω, (φ x - u x) ^ 2 := by
  rw [L2_norm_sq_eq_integral_norm_sq]
  have hcongr : (fun x => ‖((testToSchwartz hφ).toLp 2 volume - extZero hΩ u) x‖ ^ 2) =ᵐ[volume]
      Ω.indicator (fun x => (φ x - u x) ^ 2) := by
    filter_upwards [Lp.coeFn_sub ((testToSchwartz hφ).toLp 2 volume) (extZero hΩ u),
      (testToSchwartz hφ).coeFn_toLp 2 volume, coeFn_extZero hΩ u] with x hsub hφx hux
    rw [hsub, Pi.sub_apply, hφx, hux, testToSchwartz_apply]
    by_cases hx : x ∈ Ω
    · simp [extZeroFun, hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [extZeroFun, hx, testFunction_eq_zero_of_not_mem hφ hx]
  rw [integral_congr_ae hcongr, integral_indicator hΩ.measurableSet]

lemma memLp_weight_fourier_test {d : ℕ} {Ω : Set (Euc d)} {φ : Euc d → ℝ}
    (hφ : IsTestFunction Ω φ) :
    MemLp (fun ξ : Euc d => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 (testToSchwartz hφ) ξ) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : Euc d => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 (testToSchwartz hφ) ξ) volume :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable.mul
      (SchwartzMap.continuous _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hle : ∀ ξ : Euc d,
      ‖((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 (testToSchwartz hφ) ξ‖ ^ 2 =
      ∑ i : Fin d, ‖𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i) (testToSchwartz hφ)) ξ‖ ^ 2 := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      weighted_norm_sq_eq_sum_lineDerivOp hφ]
  simp_rw [hle]
  exact integrable_finsetSum _ fun i _ =>
    (SchwartzMap.memLp (𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ i) (testToSchwartz hφ))) 2 volume).norm.integrable_sq

/-! ### Module 3: Weighted Fourier `L^2` limit for `H^1_0(Ω)` and eigenfunction orthogonality -/

lemma memLp_weight_fourier_of_inH1Zero {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {u : Lp ℝ 2 (volume.restrict Ω)} (hu : InH1Zero Ω u) :
    ∃ (ψ : ℕ → Euc d → ℝ) (hψ : ∀ n, IsTestFunction Ω (ψ n))
      (g : Lp ℂ 2 (volume : Measure (Euc d))),
      Tendsto (fun n => (testToSchwartz (hψ n)).toLp 2 volume) atTop (nhds (extZero hΩ u)) ∧
      Tendsto (fun n => 𝓕 ((testToSchwartz (hψ n)).toLp 2 volume)) atTop (nhds (𝓕 (extZero hΩ u))) ∧
      (g : Euc d → ℂ) =ᵐ[volume]
        (fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * ((𝓕 (extZero hΩ u) : Lp ℂ 2 volume) : Euc d → ℂ) ξ) ∧
      Tendsto (fun n => (memLp_weight_fourier_test (hψ n)).toLp _) atTop (nhds g) := by
  obtain ⟨ψ, hψ, hL2, hCauchy⟩ := hu
  have hconv : Tendsto (fun n => (testToSchwartz (hψ n)).toLp 2 volume) atTop (nhds (extZero hΩ u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n => ‖(testToSchwartz (hψ n)).toLp 2 volume - extZero hΩ u‖ ^ 2) atTop (nhds 0) := by
      simpa only [dist_toLp_extZero_sq hΩ (hψ _)] using hL2
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  have hconvF : Tendsto (fun n => 𝓕 ((testToSchwartz (hψ n)).toLp 2 volume)) atTop
      (nhds (𝓕 (extZero hΩ u))) :=
    (Lp.fourierTransformₗᵢ (Euc d) ℂ).continuous.continuousAt.tendsto.comp hconv
  let seq : ℕ → Lp ℂ 2 (volume : Measure (Euc d)) := fun n => (memLp_weight_fourier_test (hψ n)).toLp _
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq_eq : ‖seq m - seq n‖ ^ 2 = ∫ x : Euc d, ‖fderiv ℝ (ψ m) x - fderiv ℝ (ψ n) x‖ ^ 2 := by
      have hsub_test := isTestFunction_sub (hψ m) (hψ n)
      have hgrad := integral_norm_fderiv_sq_eq_fourier hsub_test
      have hfderiv_eq : ∀ x : Euc d, fderiv ℝ (fun y => ψ m y - ψ n y) x =
          fderiv ℝ (ψ m) x - fderiv ℝ (ψ n) x := fun x =>
        fderiv_sub ((hψ m).1.differentiable (by simp) x) ((hψ n).1.differentiable (by simp) x)
      simp_rw [hfderiv_eq] at hgrad
      rw [hgrad, L2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      have hfsub : 𝓕 (testToSchwartz hsub_test) =
          𝓕 (testToSchwartz (hψ m)) - 𝓕 (testToSchwartz (hψ n)) := by
        rw [testToSchwartz_sub (hψ m) (hψ n)]
        exact (SchwartzMap.fourierTransformCLM ℂ).map_sub _ _
      filter_upwards [Lp.coeFn_sub (seq m) (seq n),
        (memLp_weight_fourier_test (hψ m)).coeFn_toLp,
        (memLp_weight_fourier_test (hψ n)).coeFn_toLp] with ξ hsub hm' hn'
      rw [hsub, Pi.sub_apply, hm', hn', hfsub, sub_apply, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    have hlt : ‖seq m - seq n‖ ^ 2 < ε ^ 2 := by
      rw [hsq_eq]; exact hN m hm n hn
    nlinarith [norm_nonneg (seq m - seq n), hε]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  refine ⟨ψ, hψ, g, hconv, hconvF, ?_, hg⟩
  have htm1 : TendstoInMeasure volume
      (fun n => ((𝓕 ((testToSchwartz (hψ n)).toLp 2 volume) : Lp ℂ 2 volume) : Euc d → ℂ))
      atTop ((𝓕 (extZero hΩ u) : Lp ℂ 2 volume) : Euc d → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h0 : Tendsto (fun n => ENNReal.ofReal ‖𝓕 ((testToSchwartz (hψ n)).toLp 2 volume) - 𝓕 (extZero hΩ u)‖)
        atTop (nhds 0) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.1 hconvF)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    refine h0.congr fun n => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ns1, hns1_mono, hns1_ae⟩ := htm1.exists_seq_tendsto_ae
  have htm2 : TendstoInMeasure volume (fun k => (seq (ns1 k) : Euc d → ℂ)) atTop (g : Euc d → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (fun k => Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) ?_
    have h0 : Tendsto (fun k => ENNReal.ofReal ‖seq (ns1 k) - g‖) atTop (nhds 0) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_norm_sub_tendsto_zero.1 (hg.comp hns1_mono.tendsto_atTop))
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    refine h0.congr fun k => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ns2, hns2_mono, hns2_ae⟩ := htm2.exists_seq_tendsto_ae
  have hco1 : ∀ᵐ ξ ∂volume, ∀ k,
      ((𝓕 ((testToSchwartz (hψ (ns1 (ns2 k)))).toLp 2 volume) : Lp ℂ 2 volume) : Euc d → ℂ) ξ =
      𝓕 (testToSchwartz (hψ (ns1 (ns2 k)))) ξ := by
    rw [ae_all_iff]
    intro k
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 (testToSchwartz (hψ (ns1 (ns2 k))))).coeFn_toLp 2 volume
  have hco2 : ∀ᵐ ξ ∂volume, ∀ k,
      (seq (ns1 (ns2 k)) : Euc d → ℂ) ξ =
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 (testToSchwartz (hψ (ns1 (ns2 k)))) ξ := by
    rw [ae_all_iff]
    intro k
    exact (memLp_weight_fourier_test (hψ (ns1 (ns2 k)))).coeFn_toLp
  filter_upwards [hns1_ae, hns2_ae, hco1, hco2] with ξ h1 h2 hc1 hc2
  have h1' : Tendsto (fun k => 𝓕 (testToSchwartz (hψ (ns1 (ns2 k)))) ξ) atTop
      (nhds (((𝓕 (extZero hΩ u) : Lp ℂ 2 volume) : Euc d → ℂ) ξ)) :=
    (h1.comp hns2_mono.tendsto_atTop).congr fun k => hc1 k
  have hmul := h1'.const_mul (((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ))
  have h2' : Tendsto (fun k => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * 𝓕 (testToSchwartz (hψ (ns1 (ns2 k)))) ξ)
      atTop (nhds ((g : Euc d → ℂ) ξ)) :=
    h2.congr fun k => hc2 k
  exact tendsto_nhds_unique h2' hmul

lemma inner_weight_fourier_eigenfunction {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {u v : Lp ℝ 2 (volume.restrict Ω)} {lam : ℝ}
    (hu : IsDirichletEigenfunction Ω u lam) (hv : InH1Zero Ω v)
    {gu gv : Lp ℂ 2 (volume : Measure (Euc d))}
    (hgu : (gu : Euc d → ℂ) =ᵐ[volume]
      (fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * ((𝓕 (extZero hΩ u) : Lp ℂ 2 volume) : Euc d → ℂ) ξ))
    (hgv : (gv : Euc d → ℂ) =ᵐ[volume]
      (fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * ((𝓕 (extZero hΩ v) : Lp ℂ 2 volume) : Euc d → ℂ) ξ)) :
    inner ℂ gu gv = (lam : ℂ) * (inner ℝ u v : ℂ) := by
  obtain ⟨φ, hφ, gv', _, hconvFv, hgv', hconvgv⟩ := memLp_weight_fourier_of_inH1Zero hΩ hv
  have hgv_eq : gv = gv' := Lp.ext (hgv.trans hgv'.symm)
  rw [hgv_eq]
  have hstep : ∀ n : ℕ,
      inner ℂ gu ((memLp_weight_fourier_test (hφ n)).toLp _) =
      (lam : ℂ) * inner ℂ (𝓕 (extZero hΩ u)) (𝓕 ((testToSchwartz (hφ n)).toLp 2 volume)) := by
    intro n
    have hweak := hu.2 (φ n) (hφ n)
    have hL : inner ℂ (extZero hΩ u) ((negLapSchwartz (hφ n)).toLp 2 volume) =
        ((∫ x in Ω, u x * (-Laplacian.laplacian (φ n) x) : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hcongr : (fun x => inner ℂ ((extZero hΩ u) x) (((negLapSchwartz (hφ n)).toLp 2 volume) x)) =ᵐ[volume]
          Ω.indicator (fun x => ((u x * (-Laplacian.laplacian (φ n) x) : ℝ) : ℂ)) := by
        filter_upwards [coeFn_extZero hΩ u, (negLapSchwartz (hφ n)).coeFn_toLp 2 volume] with x hux hlx
        rw [hux, hlx, negLapSchwartz_apply]
        by_cases hx : x ∈ Ω
        · simp [extZeroFun, hx, RCLike.inner_apply, mul_comm]
        · simp [extZeroFun, hx]
      rw [integral_congr_ae hcongr, integral_indicator hΩ.measurableSet]
      have hint : Integrable (fun x => u x * (-Laplacian.laplacian (φ n) x)) (volume.restrict Ω) := by
        have h1 : MemLp (fun x => -Laplacian.laplacian (φ n) x) 2 (volume.restrict Ω) := by
          have hmem : MemLp (negLapSchwartz (hφ n) : Euc d → ℂ) 2 (volume.restrict Ω) :=
            (SchwartzMap.memLp _ 2 volume).restrict Ω
          have hre := Complex.reCLM.comp_memLp' hmem
          refine hre.ae_eq (Filter.Eventually.of_forall fun x => ?_)
          simp [negLapSchwartz_apply]
        exact (Lp.memLp u).integrable_mul h1
      exact Complex.ofRealCLM.integral_comp_comm hint
    have hR : inner ℂ (extZero hΩ u) ((testToSchwartz (hφ n)).toLp 2 volume) =
        ((∫ x in Ω, u x * (φ n x) : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hcongr : (fun x => inner ℂ ((extZero hΩ u) x) (((testToSchwartz (hφ n)).toLp 2 volume) x)) =ᵐ[volume]
          Ω.indicator (fun x => ((u x * φ n x : ℝ) : ℂ)) := by
        filter_upwards [coeFn_extZero hΩ u, (testToSchwartz (hφ n)).coeFn_toLp 2 volume] with x hux hφx
        rw [hux, hφx, testToSchwartz_apply]
        by_cases hx : x ∈ Ω
        · simp [extZeroFun, hx, RCLike.inner_apply, mul_comm]
        · simp [extZeroFun, hx]
      rw [integral_congr_ae hcongr, integral_indicator hΩ.measurableSet]
      have hint : Integrable (fun x => u x * φ n x) (volume.restrict Ω) := by
        have h1 : MemLp (φ n) 2 (volume.restrict Ω) := by
          have hmem : MemLp (testToSchwartz (hφ n) : Euc d → ℂ) 2 (volume.restrict Ω) :=
            (SchwartzMap.memLp _ 2 volume).restrict Ω
          have hre := Complex.reCLM.comp_memLp' hmem
          refine hre.ae_eq (Filter.Eventually.of_forall fun x => ?_)
          simp [testToSchwartz_apply]
        exact (Lp.memLp u).integrable_mul h1
      exact Complex.ofRealCLM.integral_comp_comm hint
    have hEq : inner ℂ (𝓕 (extZero hΩ u)) (𝓕 ((negLapSchwartz (hφ n)).toLp 2 volume)) =
        (lam : ℂ) * inner ℂ (𝓕 (extZero hΩ u)) (𝓕 ((testToSchwartz (hφ n)).toLp 2 volume)) := by
      rw [Lp.inner_fourier_eq, Lp.inner_fourier_eq, hL, hR, hweak, Complex.ofReal_mul]
    rw [← hEq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    have hfl : ((𝓕 ((negLapSchwartz (hφ n)).toLp 2 volume) : Lp ℂ 2 volume) : Euc d → ℂ) =ᵐ[volume]
        fun ξ => (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * 𝓕 (testToSchwartz (hφ n)) ξ := by
      rw [SchwartzMap.toLp_fourier_eq]
      filter_upwards [(𝓕 (negLapSchwartz (hφ n))).coeFn_toLp 2 volume] with ξ hξ
      rw [hξ, fourier_negLapSchwartz_apply]
    filter_upwards [hgu, (memLp_weight_fourier_test (hφ n)).coeFn_toLp, hfl] with ξ hguξ hgφξ hflξ
    rw [hguξ, hgφξ, hflξ]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  have htL : Tendsto (fun n => inner ℂ gu ((memLp_weight_fourier_test (hφ n)).toLp _)) atTop
      (nhds (inner ℂ gu gv')) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hconvgv
  have htR : Tendsto (fun n => (lam : ℂ) * inner ℂ (𝓕 (extZero hΩ u)) (𝓕 ((testToSchwartz (hφ n)).toLp 2 volume)))
      atTop (nhds ((lam : ℂ) * inner ℂ (𝓕 (extZero hΩ u)) (𝓕 (extZero hΩ v)))) :=
    (continuous_const.mul (continuous_const.inner continuous_id)).continuousAt.tendsto.comp hconvFv
  have hlim : inner ℂ gu gv' = (lam : ℂ) * inner ℂ (𝓕 (extZero hΩ u)) (𝓕 (extZero hΩ v)) :=
    tendsto_nhds_unique (htL.congr hstep) htR
  rw [hlim, Lp.inner_fourier_eq, inner_extZero]

/-! ### Module 4: Fourier Poincaré lower bound on Dirichlet eigenvalues -/

lemma poincare_eigenvalue_lower_bound {d : ℕ} (hd : 0 < d) {Ω : Set (Euc d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (u : Lp ℝ 2 (volume.restrict Ω)) (lam : ℝ),
        ‖u‖ = 1 → IsDirichletEigenfunction Ω u lam → c₀ ≤ lam := by
  have hvol_lt : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  set VΩ : ℝ := (volume Ω).toReal
  set V1 : ℝ := (volume (Metric.ball (0 : Euc d) 1)).toReal
  have hVΩ_nn : 0 ≤ VΩ := ENNReal.toReal_nonneg
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  set ρ : ℝ := min 1 (1 / (2 * (V1 + 1) * (VΩ + 1)))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ_le_one : ρ ≤ 1 := min_le_left _ _
  have hball_mul : (volume (Metric.ball (0 : Euc d) ρ)).toReal * VΩ ≤ 1 / 2 := by
    have hball : volume (Metric.ball (0 : Euc d) ρ) =
        ENNReal.ofReal (ρ ^ d) * volume (Metric.ball (0 : Euc d) 1) := by
      have := Measure.addHaar_ball_of_pos (volume : Measure (Euc d)) (0 : Euc d) hρ_pos
      simpa [finrank_euclideanSpace] using this
    rw [hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hρd : ρ ^ d ≤ ρ := by
      calc ρ ^ d ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ_pos.le hρ_le_one hd
        _ = ρ := pow_one ρ
    have hρ_bound : ρ ≤ 1 / (2 * (V1 + 1) * (VΩ + 1)) := min_le_right _ _
    have hV1_le : V1 ≤ V1 + 1 := by linarith
    have hVΩ_le : VΩ ≤ VΩ + 1 := by linarith
    have hpos : 0 < 2 * (V1 + 1) * (VΩ + 1) := by positivity
    calc ρ ^ d * V1 * VΩ
        ≤ ρ * (V1 + 1) * (VΩ + 1) := by gcongr
      _ ≤ (1 / (2 * (V1 + 1) * (VΩ + 1))) * (V1 + 1) * (VΩ + 1) := by gcongr
      _ = 1 / 2 := by field_simp
  refine ⟨(2 * Real.pi * ρ) ^ 2 / 2, by positivity, fun u lam hunorm hu => ?_⟩
  obtain ⟨ψ, hψ, gu, hconv, _, hgu, hconvg⟩ := memLp_weight_fourier_of_inH1Zero hΩ_open hu.1
  have hgnorm : ‖gu‖ ^ 2 = lam := by
    have h1 := inner_weight_fourier_eigenfunction hΩ_open hu hu.1 hgu hgu
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hunorm] at h1
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  have hstep : ∀ n : ℕ,
      ‖(testToSchwartz (hψ n)).toLp 2 volume‖ ^ 2 ≤
        (1 / 2) * ‖(testToSchwartz (hψ n)).toLp 2 volume‖ ^ 2 +
        ((2 * Real.pi * ρ) ^ 2)⁻¹ * ‖(memLp_weight_fourier_test (hψ n)).toLp _‖ ^ 2 := by
    intro n
    set φ := ψ n
    set φS := testToSchwartz (hψ n)
    have hplanch : ‖φS.toLp 2 volume‖ ^ 2 = ∫ ξ : Euc d, ‖𝓕 φS ξ‖ ^ 2 := by
      rw [← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq, L2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 φS).coeFn_toLp 2 volume] with ξ hξ
      rw [hξ]
    have hsplit : ∫ ξ : Euc d, ‖𝓕 φS ξ‖ ^ 2 =
        (∫ ξ in Metric.ball (0 : Euc d) ρ, ‖𝓕 φS ξ‖ ^ 2) +
        (∫ ξ in (Metric.ball (0 : Euc d) ρ)ᶜ, ‖𝓕 φS ξ‖ ^ 2) :=
      (integral_add_compl measurableSet_ball
        ((SchwartzMap.memLp (𝓕 φS) 2 volume).norm.integrable_sq)).symm
    have hpt_ball : ∀ ξ : Euc d, ‖𝓕 φS ξ‖ ^ 2 ≤ VΩ * ‖φS.toLp 2 volume‖ ^ 2 := by
      intro ξ
      have h1 : ‖𝓕 φS ξ‖ ≤ ∫ x : Euc d, ‖φS x‖ := by
        rw [SchwartzMap.fourier_coe]
        exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      have h2 : ∫ x : Euc d, ‖φS x‖ = ∫ x in Ω, |φ x| := by
        have hcongr : (fun x => ‖φS x‖) = Ω.indicator (fun x => |φ x|) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [φS, φ, hx, Complex.norm_real, Real.norm_eq_abs]
          · simp [φS, φ, hx, testFunction_eq_zero_of_not_mem (hψ n) hx]
        rw [hcongr, integral_indicator hΩ_open.measurableSet]
      have h3 : (∫ x in Ω, |φ x|) ^ 2 ≤ VΩ * ∫ x in Ω, (φ x) ^ 2 := by
        have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol_lt⟩
        have hmem_one : MemLp (fun _ : Euc d => (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const 1
        have hmem_abs : MemLp (fun x : Euc d => |φ x|) 2 (volume.restrict Ω) := by
          have hmem : MemLp (fun x => ‖φS x‖) 2 (volume.restrict Ω) :=
            (SchwartzMap.memLp φS 2 volume).norm.restrict Ω
          refine hmem.ae_eq (Filter.Eventually.of_forall fun x => ?_)
          simp [φS, φ, Complex.norm_real, Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (hmem_one.toLp _) (hmem_abs.toLp _)
        have hinner : inner ℝ (hmem_one.toLp _) (hmem_abs.toLp _) = ∫ x in Ω, |φ x| := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem_one.coeFn_toLp, hmem_abs.coeFn_toLp] with x h1x h2x
          rw [h1x, h2x]; simp
        have hn1 : ‖hmem_one.toLp _‖ ^ 2 = VΩ := by
          rw [L2_real_norm_sq_eq_integral_sq]
          have hcongr : (fun x => ((hmem_one.toLp _) x) ^ 2) =ᵐ[volume.restrict Ω] fun _ => (1 : ℝ) := by
            filter_upwards [hmem_one.coeFn_toLp] with x hx
            rw [hx]; norm_num
          rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        have hn2 : ‖hmem_abs.toLp _‖ ^ 2 = ∫ x in Ω, (φ x) ^ 2 := by
          rw [L2_real_norm_sq_eq_integral_sq]
          refine integral_congr_ae ?_
          filter_upwards [hmem_abs.coeFn_toLp] with x hx
          rw [hx, sq_abs]
        rw [hinner] at hcs
        have hcs_sq : (∫ x in Ω, |φ x|) ^ 2 ≤ (‖hmem_one.toLp _‖ * ‖hmem_abs.toLp _‖) ^ 2 := by
          calc (∫ x in Ω, |φ x|) ^ 2 = |(∫ x in Ω, |φ x|)| ^ 2 := (sq_abs _).symm
            _ ≤ (‖hmem_one.toLp _‖ * ‖hmem_abs.toLp _‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [mul_pow, hn1, hn2] at hcs_sq
        exact hcs_sq
      have h4 : ∫ x in Ω, (φ x) ^ 2 = ‖φS.toLp 2 volume‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral_norm_sq]
        have hcongr : (fun x => ‖(φS.toLp 2 volume) x‖ ^ 2) =ᵐ[volume] Ω.indicator (fun x => (φ x) ^ 2) := by
          filter_upwards [φS.coeFn_toLp 2 volume] with x hx
          rw [hx]
          by_cases hmem : x ∈ Ω
          · simp [φS, φ, hmem, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · simp [φS, φ, hmem, testFunction_eq_zero_of_not_mem (hψ n) hmem]
        rw [integral_congr_ae hcongr, integral_indicator hΩ_open.measurableSet]
      calc ‖𝓕 φS ξ‖ ^ 2
          ≤ (∫ x : Euc d, ‖φS x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (∫ x in Ω, |φ x|) ^ 2 := by rw [h2]
        _ ≤ VΩ * ∫ x in Ω, (φ x) ^ 2 := h3
        _ = VΩ * ‖φS.toLp 2 volume‖ ^ 2 := by rw [h4]
    have hball_int : ∫ ξ in Metric.ball (0 : Euc d) ρ, ‖𝓕 φS ξ‖ ^ 2 ≤
        (1 / 2) * ‖φS.toLp 2 volume‖ ^ 2 := by
      have h1 : ∫ ξ in Metric.ball (0 : Euc d) ρ, ‖𝓕 φS ξ‖ ^ 2 ≤
          ∫ _ in Metric.ball (0 : Euc d) ρ, (VΩ * ‖φS.toLp 2 volume‖ ^ 2) := by
        refine setIntegral_mono_on
          ((SchwartzMap.memLp (𝓕 φS) 2 volume).norm.integrable_sq.integrableOn)
          (integrableOn_const (by exact measure_ball_lt_top.ne))
          measurableSet_ball fun ξ _ => hpt_ball ξ
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      calc ∫ ξ in Metric.ball (0 : Euc d) ρ, ‖𝓕 φS ξ‖ ^ 2
          ≤ (volume (Metric.ball (0 : Euc d) ρ)).toReal * (VΩ * ‖φS.toLp 2 volume‖ ^ 2) := h1
        _ = ((volume (Metric.ball (0 : Euc d) ρ)).toReal * VΩ) * ‖φS.toLp 2 volume‖ ^ 2 := by ring
        _ ≤ (1 / 2) * ‖φS.toLp 2 volume‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hball_mul (sq_nonneg _)
    have hcompl_int : ∫ ξ in (Metric.ball (0 : Euc d) ρ)ᶜ, ‖𝓕 φS ξ‖ ^ 2 ≤
        ((2 * Real.pi * ρ) ^ 2)⁻¹ * ‖(memLp_weight_fourier_test (hψ n)).toLp _‖ ^ 2 := by
      have hgn : ‖(memLp_weight_fourier_test (hψ n)).toLp _‖ ^ 2 =
          ∫ ξ : Euc d, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 φS ξ‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_weight_fourier_test (hψ n)).coeFn_toLp] with ξ hξ
        rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      rw [hgn, ← integral_const_mul]
      have hint_w : Integrable (fun ξ : Euc d => ((2 * Real.pi * ρ) ^ 2)⁻¹ * ((2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 φS ξ‖ ^ 2)) volume := by
        have h0 := (memLp_weight_fourier_test (hψ n)).norm.integrable_sq
        refine (h0.const_mul (((2 * Real.pi * ρ) ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          mul_pow (2 * Real.pi * ‖ξ‖)]
      calc ∫ ξ in (Metric.ball (0 : Euc d) ρ)ᶜ, ‖𝓕 φS ξ‖ ^ 2
          ≤ ∫ ξ in (Metric.ball (0 : Euc d) ρ)ᶜ,
              ((2 * Real.pi * ρ) ^ 2)⁻¹ * ((2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 φS ξ‖ ^ 2) := by
            refine setIntegral_mono_on
              ((SchwartzMap.memLp (𝓕 φS) 2 volume).norm.integrable_sq.integrableOn)
              hint_w.integrableOn measurableSet_ball.compl fun ξ hξ => ?_
            simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hξ
            have h1 : (2 * Real.pi * ρ) ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by
              have : 2 * Real.pi * ρ ≤ 2 * Real.pi * ‖ξ‖ :=
                mul_le_mul_of_nonneg_left hξ (by positivity)
              exact pow_le_pow_left₀ (by positivity) this 2
            have hpos2 : 0 < (2 * Real.pi * ρ) ^ 2 := by positivity
            calc ‖𝓕 φS ξ‖ ^ 2
                = ((2 * Real.pi * ρ) ^ 2)⁻¹ * ((2 * Real.pi * ρ) ^ 2 * ‖𝓕 φS ξ‖ ^ 2) := by
                  field_simp
              _ ≤ ((2 * Real.pi * ρ) ^ 2)⁻¹ * ((2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 φS ξ‖ ^ 2) := by
                  gcongr
        _ ≤ ∫ ξ : Euc d, ((2 * Real.pi * ρ) ^ 2)⁻¹ * ((2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 φS ξ‖ ^ 2) :=
            setIntegral_le_integral hint_w (Filter.Eventually.of_forall fun ξ => by positivity)
    linarith [hplanch, hsplit, hball_int, hcompl_int]
  have hLlim : Tendsto (fun n => ‖(testToSchwartz (hψ n)).toLp 2 volume‖ ^ 2) atTop (nhds 1) := by
    have h1 := (hconv.norm).pow 2
    simpa [norm_extZero hΩ_open u, hunorm] using h1
  have hRlim : Tendsto
      (fun n => (1 / 2) * ‖(testToSchwartz (hψ n)).toLp 2 volume‖ ^ 2 +
        ((2 * Real.pi * ρ) ^ 2)⁻¹ * ‖(memLp_weight_fourier_test (hψ n)).toLp _‖ ^ 2)
      atTop (nhds ((1 / 2) * 1 + ((2 * Real.pi * ρ) ^ 2)⁻¹ * lam)) := by
    have h2 : Tendsto (fun n => ‖(memLp_weight_fourier_test (hψ n)).toLp _‖ ^ 2) atTop (nhds lam) := by
      simpa [hgnorm] using (hconvg.norm).pow 2
    exact (hLlim.const_mul (1 / 2)).add (h2.const_mul (((2 * Real.pi * ρ) ^ 2)⁻¹))
  have hle : (1 : ℝ) ≤ (1 / 2) * 1 + ((2 * Real.pi * ρ) ^ 2)⁻¹ * lam :=
    le_of_tendsto_of_tendsto hLlim hRlim (Filter.Eventually.of_forall hstep)
  have hpos : 0 < (2 * Real.pi * ρ) ^ 2 := by positivity
  have hhalf : (1 / 2 : ℝ) ≤ ((2 * Real.pi * ρ) ^ 2)⁻¹ * lam := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  linarith

/-! ### Module 5: Fractional spectral bound via completing the square and Tonelli -/

lemma complex_completing_square_bound {t μ : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ) (a b : ℂ) :
    (t * μ / (t + μ)) * ‖a‖ ^ 2 ≤ t * ‖a - b‖ ^ 2 + μ * ‖b‖ ^ 2 := by
  have hsum_pos : 0 < t + μ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have hsq : 0 ≤ ((t + μ) * b.re - t * a.re) ^ 2 + ((t + μ) * b.im - t * a.im) ^ 2 := by positivity
  linarith

lemma lintegral_comp_mul_Ioi {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Set.Ioi (0 : ℝ), g t = ENNReal.ofReal r * ∫⁻ u in Set.Ioi (0 : ℝ), g (r * u) := by
  have hmap : Measure.map (fun u : ℝ => r * u) (volume : Measure ℝ) =
      ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul r) hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_smul (volume : Measure ℝ) (r := r) hr.ne' s
    simpa [smul_eq_mul, abs_of_pos hr] using hpre
  have h1 : ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator g (r * u) =
      ENNReal.ofReal r⁻¹ * ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator g t := by
    have hmeas : Measurable ((Set.Ioi (0 : ℝ)).indicator g) := hg.indicator measurableSet_Ioi
    calc ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator g (r * u)
        = ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator g t ∂(Measure.map (fun u : ℝ => r * u) volume) :=
          (lintegral_map hmeas (measurable_const_mul r)).symm
      _ = ENNReal.ofReal r⁻¹ * ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator g t := by
          rw [hmap, lintegral_smul_measure, smul_eq_mul]
  have hind : ∀ u : ℝ, (Set.Ioi (0 : ℝ)).indicator g (r * u) =
      (Set.Ioi (0 : ℝ)).indicator (fun x => g (r * x)) u := by
    intro u
    by_cases hu : 0 < u
    · have hru : 0 < r * u := mul_pos hr hu
      simp [Set.mem_Ioi, hu, hru]
    · have hru : ¬ (0 < r * u) := by
        intro h
        exact hu (pos_of_mul_pos_right h hr.le)
      simp [Set.mem_Ioi, hu, hru]
  simp_rw [hind, lintegral_indicator measurableSet_Ioi] at h1
  have hmul : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), g t
      = 1 * ∫⁻ t in Set.Ioi (0 : ℝ), g t := (one_mul _).symm
    _ = ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Ioi (0 : ℝ), g t) := by
        rw [← mul_assoc, hmul]
    _ = ENNReal.ofReal r * ∫⁻ u in Set.Ioi (0 : ℝ), g (r * u) := by rw [← h1]

noncomputable def spectralConst (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s - 1) / (u + 1))

lemma spectralConst_ne_zero {s : ℝ} (hs1 : s < 1) : spectralConst s ≠ 0 := by
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_trans zero_lt_one hu.1
  have hle : ∫⁻ _ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ (s - 1) / 3) ≤ spectralConst s := by
    calc ∫⁻ _ in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ (s - 1) / 3)
        ≤ ∫⁻ u in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (u ^ (s - 1) / (u + 1)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun u hu => ENNReal.ofReal_le_ofReal ?_
          have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
          have hpow : (2 : ℝ) ^ (s - 1) ≤ u ^ (s - 1) :=
            Real.rpow_le_rpow_of_nonpos hu_pos hu.2.le (by linarith)
          have hden : u + 1 ≤ 3 := by linarith [hu.2]
          exact div_le_div₀ (by positivity) hpow (by linarith) hden
      _ ≤ spectralConst s := lintegral_mono_set hsub
  rw [setLIntegral_const, Real.volume_Ioo] at hle
  have hpos : 0 < ENNReal.ofReal ((2 : ℝ) ^ (s - 1) / 3) * ENNReal.ofReal (2 - 1) := by
    apply ENNReal.mul_pos
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  exact (lt_of_lt_of_le hpos hle).ne'

lemma spectralConst_ne_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : spectralConst s ≠ ⊤ := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      by_cases h1 : u ≤ 1
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · linarith
  have hsplit : spectralConst s ≤
      (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (s - 1) / (u + 1))) +
      (∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (s - 1) / (u + 1))) := by
    rw [spectralConst, hunion]
    exact lintegral_union_le _ _ _
  have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (s - 1) / (u + 1)) < ⊤ := by
    have hint : IntegrableOn (fun u : ℝ => u ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).1
    calc ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (s - 1) / (u + 1))
        ≤ ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (s - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
          exact div_le_self (Real.rpow_nonneg hu.1.le _) (by linarith [hu.1])
      _ < ⊤ := by
          have := hint.hasFiniteIntegral
          refine lt_of_le_of_lt (lintegral_mono fun u => ?_) this
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h2 : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (s - 1) / (u + 1)) < ⊤ := by
    have hint : IntegrableOn (fun u : ℝ => u ^ (s - 2)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : s - 2 < -1) zero_lt_one
    calc ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (s - 1) / (u + 1))
        ≤ ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (s - 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ENNReal.ofReal_le_ofReal ?_
          have hu_pos : 0 < u := lt_trans zero_lt_one hu
          calc u ^ (s - 1) / (u + 1)
              ≤ u ^ (s - 1) / u := div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hu_pos (by linarith)
            _ = u ^ (s - 1) / u ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = u ^ (s - 2) := by rw [← Real.rpow_sub hu_pos]; ring_nf
      _ < ⊤ := by
          have := hint.hasFiniteIntegral
          refine lt_of_le_of_lt (lintegral_mono fun u => ?_) this
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (lt_of_le_of_lt hsplit (ENNReal.add_lt_top.2 ⟨h1, h2⟩)).ne

lemma lintegral_rpow_div_add {s x : ℝ} (hs0 : 0 < s) (hx : 0 ≤ x) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * x / (t + x)) =
      spectralConst s * ENNReal.ofReal (x ^ s) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hs0.ne']
  · have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (s - 1) * x / (t + x))) := by
      fun_prop
    rw [lintegral_comp_mul_Ioi hx_pos hmeas]
    have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((x * u) ^ (s - 1) * x / (x * u + x)) =
        ENNReal.ofReal (x ^ (s - 1)) * ENNReal.ofReal (u ^ (s - 1) / (u + 1)) := by
      intro u hu
      have hu_pos : 0 < u := hu
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _)]
      congr 1
      rw [Real.mul_rpow hx_pos.le hu_pos.le]
      have hden : x * u + x = x * (u + 1) := by ring
      rw [hden]
      field_simp [hx_pos.ne', (by linarith : u + 1 ≠ 0)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ (by fun_prop)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hx_pos.le]
    have hpow : x * x ^ (s - 1) = x ^ s := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]
      ring_nf
    rw [hpow, mul_comm]
    rfl

lemma Lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa [Pi.zero_apply] using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

lemma finite_sum_spectral_fourier_bound {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)))
    (lam : ℕ → ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (heig : ∀ k, IsDirichletEigenfunction Ω (Φ k) (lam k))
    (F : Finset ℕ) (c : ℕ → ℝ) :
    ∫⁻ ξ : Euc d,
        ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) *
          ‖((𝓕 (extZero hΩ (∑ k ∈ F, c k • Φ k)) : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) ≤
      ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2) := by
  classical
  have hmem_k : ∀ k : ℕ, ∃ gk : Lp ℂ 2 (volume : Measure (Euc d)),
      (gk : Euc d → ℂ) =ᵐ[volume]
        (fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * ((𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume) : Euc d → ℂ) ξ) := by
    intro k
    obtain ⟨_, _, gk, _, _, hgk, _⟩ := memLp_weight_fourier_of_inH1Zero hΩ (heig k).1
    exact ⟨gk, hgk⟩
  choose gΦ hgΦ using hmem_k
  have hgΦ_inner : ∀ k j : ℕ, inner ℂ (gΦ k) (gΦ j) = if k = j then (lam k : ℂ) else 0 := by
    intro k j
    rw [inner_weight_fourier_eigenfunction hΩ (heig k) (heig j).1 (hgΦ k) (hgΦ j)]
    by_cases hkj : k = j
    · subst hkj
      simp [Φ.orthonormal.1 k]
    · have h0 : inner ℝ (Φ k) (Φ j) = 0 := Φ.orthonormal.2 hkj
      simp [hkj, h0]
  have hF_lin : ∀ a : ℕ → ℝ,
      (𝓕 (extZero hΩ (∑ k ∈ F, a k • Φ k)) : Lp ℂ 2 volume) =
        ∑ k ∈ F, (a k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume) := by
    intro a
    change (Lp.fourierTransformₗᵢ (Euc d) ℂ) (extZero hΩ (∑ k ∈ F, a k • Φ k)) =
      ∑ k ∈ F, (a k : ℂ) • (Lp.fourierTransformₗᵢ (Euc d) ℂ) (extZero hΩ (Φ k))
    rw [extZero_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [extZero_smul, map_smul]
  have hlin_norm : ∀ a : ℕ → ℝ,
      ‖∑ k ∈ F, (a k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume)‖ ^ 2 = ∑ k ∈ F, (a k) ^ 2 := by
    intro a
    rw [← hF_lin a, Lp.norm_fourier_eq, norm_extZero]
    have h1 : ‖∑ k ∈ F, a k • Φ k‖ ^ 2 = inner ℝ (∑ k ∈ F, a k • Φ k) (∑ j ∈ F, a j • Φ j) := by
      rw [real_inner_self_eq_norm_sq]
    rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ F, inner ℝ (a k • Φ k) (a j • Φ j) = if k = j then (a k) ^ 2 else 0 := by
      intro j _
      rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      by_cases hkj : k = j
      · subst hkj
        simp [Φ.orthonormal.1 k, sq]
      · rw [Φ.orthonormal.2 hkj]; simp [hkj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq F k (fun _ => (a k) ^ 2), if_pos hk]
  have hlin_g : ∀ a : ℕ → ℝ,
      ‖∑ k ∈ F, (a k : ℂ) • gΦ k‖ ^ 2 = ∑ k ∈ F, lam k * (a k) ^ 2 := by
    intro a
    have h1 : ((‖∑ k ∈ F, (a k : ℂ) • gΦ k‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (∑ k ∈ F, (a k : ℂ) • gΦ k) (∑ j ∈ F, (a j : ℂ) • gΦ j) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [sum_inner] at h1
    have h2 : ∑ k ∈ F, inner ℂ ((a k : ℂ) • gΦ k) (∑ j ∈ F, (a j : ℂ) • gΦ j) =
        ∑ k ∈ F, ((lam k * (a k) ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [inner_sum]
      have hterm : ∀ j ∈ F, inner ℂ ((a k : ℂ) • gΦ k) ((a j : ℂ) • gΦ j) =
          if k = j then ((lam k * (a k) ^ 2 : ℝ) : ℂ) else 0 := by
        intro j _
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hgΦ_inner k j]
        split_ifs with hkj
        · subst hkj; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq F k, if_pos hk]
    rw [h2, ← Complex.ofReal_sum] at h1
    exact Complex.ofReal_injective h1
  set Fv : Lp ℂ 2 (volume : Measure (Euc d)) := 𝓕 (extZero hΩ (∑ k ∈ F, c k • Φ k))
  have hres : ∀ t : ℝ, 0 < t →
      ∫⁻ ξ : Euc d,
          ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
            ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) ≤
        ENNReal.ofReal (∑ k ∈ F, (t * lam k / (t + lam k)) * (c k) ^ 2) := by
    intro t ht
    let b : ℕ → ℝ := fun k => (t / (t + lam k)) * c k
    let a : ℕ → ℝ := fun k => (lam k / (t + lam k)) * c k
    set Fw : Lp ℂ 2 (volume : Measure (Euc d)) := ∑ k ∈ F, (b k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume)
    set Gw : Lp ℂ 2 (volume : Measure (Euc d)) := ∑ k ∈ F, (b k : ℂ) • gΦ k
    have hdiff : Fv - Fw = ∑ k ∈ F, (a k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume) := by
      rw [show Fv = ∑ k ∈ F, (c k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume) from hF_lin c,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul]
      congr 1
      have hden : t + lam k ≠ 0 := (add_pos ht (hlam_pos k)).ne'
      have hreal : c k - b k = a k := by
        simp only [a, b]; field_simp [hden]; ring
      exact_mod_cast hreal
    have hGw_ae : (Gw : Euc d → ℂ) =ᵐ[volume]
        fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * (Fw : Euc d → ℂ) ξ := by
      have h1 := Lp_coeFn_finset_sum F (fun k => (b k : ℂ) • gΦ k)
      have h2 := Lp_coeFn_finset_sum F (fun k => (b k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume))
      have h3 : ∀ᵐ ξ ∂volume, ∀ k ∈ F,
          (((b k : ℂ) • gΦ k : Lp ℂ 2 volume) : Euc d → ℂ) ξ =
          ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) *
            (((b k : ℂ) • (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume) : Lp ℂ 2 volume) : Euc d → ℂ) ξ := by
        rw [Filter.eventually_all_finset]
        intro k _
        filter_upwards [Lp.coeFn_smul (b k : ℂ) (gΦ k),
          Lp.coeFn_smul (b k : ℂ) (𝓕 (extZero hΩ (Φ k)) : Lp ℂ 2 volume), hgΦ k] with ξ hs1 hs2 hgk
        rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hgk]
        ring
      filter_upwards [h1, h2, h3] with ξ h1ξ h2ξ h3ξ
      rw [h1ξ, h2ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => h3ξ k hk
    have hpt : ∀ᵐ ξ ∂volume,
        ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
          ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) ≤
        ENNReal.ofReal (t * ‖((Fv - Fw : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 +
          ‖(Gw : Euc d → ℂ) ξ‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub Fv Fw, hGw_ae] with ξ hsub hgw
      apply ENNReal.ofReal_le_ofReal
      rw [hsub, Pi.sub_apply, hgw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_pow (2 * Real.pi * ‖ξ‖)]
      exact complex_completing_square_bound ht (sq_nonneg (2 * Real.pi * ‖ξ‖))
        ((Fv : Euc d → ℂ) ξ) ((Fw : Euc d → ℂ) ξ)
    have hint_rhs : Integrable (fun ξ : Euc d =>
        t * ‖((Fv - Fw : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 + ‖(Gw : Euc d → ℂ) ξ‖ ^ 2) volume :=
      ((Lp.memLp (Fv - Fw)).norm.integrable_sq.const_mul t).add (Lp.memLp Gw).norm.integrable_sq
    calc ∫⁻ ξ : Euc d,
          ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
            ‖(Fv : Euc d → ℂ) ξ‖ ^ 2)
        ≤ ∫⁻ ξ : Euc d,
          ENNReal.ofReal (t * ‖((Fv - Fw : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 +
            ‖(Gw : Euc d → ℂ) ξ‖ ^ 2) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (∫ ξ : Euc d,
          (t * ‖((Fv - Fw : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 + ‖(Gw : Euc d → ℂ) ξ‖ ^ 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_rhs (Filter.Eventually.of_forall fun _ => by positivity)).symm
      _ = ENNReal.ofReal (t * ‖Fv - Fw‖ ^ 2 + ‖Gw‖ ^ 2) := by
          rw [integral_add ((Lp.memLp (Fv - Fw)).norm.integrable_sq.const_mul t) (Lp.memLp Gw).norm.integrable_sq,
            integral_const_mul, ← L2_norm_sq_eq_integral_norm_sq, ← L2_norm_sq_eq_integral_norm_sq]
      _ = ENNReal.ofReal (∑ k ∈ F, (t * lam k / (t + lam k)) * (c k) ^ 2) := by
          congr 1
          rw [hdiff, hlin_norm a, hlin_g b, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hden : t + lam k ≠ 0 := (add_pos ht (hlam_pos k)).ne'
          simp only [a, b]
          field_simp [hden]
          ring
  have htonelli :
      spectralConst s * ∫⁻ ξ : Euc d,
          ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) ≤
        spectralConst s * ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2) := by
    have hL : spectralConst s * ∫⁻ ξ : Euc d,
          ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 2)) *
          ∫⁻ ξ : Euc d, ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
            ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) := by
      have hmeas_F : AEMeasurable (fun ξ : Euc d => ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) volume :=
        ((Lp.aestronglyMeasurable Fv).norm.pow 2).aemeasurable
      have hmeas_2 : AEMeasurable
          (fun p : ℝ × Euc d => ENNReal.ofReal (p.1 ^ (s - 2)) *
            ENNReal.ofReal ((p.1 * (2 * Real.pi * ‖p.2‖) ^ 2 / (p.1 + (2 * Real.pi * ‖p.2‖) ^ 2)) *
              ‖(Fv : Euc d → ℂ) p.2‖ ^ 2))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
        have hm1 : AEMeasurable (fun p : ℝ × Euc d => ENNReal.ofReal (p.1 ^ (s - 2)))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          (Measurable.ennreal_ofReal (measurable_fst.pow_const _)).aemeasurable
        have hm2a : AEMeasurable
            (fun p : ℝ × Euc d => p.1 * (2 * Real.pi * ‖p.2‖) ^ 2 / (p.1 + (2 * Real.pi * ‖p.2‖) ^ 2))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          (by fun_prop : Measurable _).aemeasurable
        have hm2 : AEMeasurable
            (fun p : ℝ × Euc d =>
              ENNReal.ofReal ((p.1 * (2 * Real.pi * ‖p.2‖) ^ 2 / (p.1 + (2 * Real.pi * ‖p.2‖) ^ 2)) *
                ‖(Fv : Euc d → ℂ) p.2‖ ^ 2))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          (hm2a.mul hmeas_F.comp_snd).ennreal_ofReal
        exact hm1.mul hm2
      have hinner : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (t ^ (s - 2)) *
            ∫⁻ ξ : Euc d, ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
              ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) =
          ∫⁻ ξ : Euc d, ENNReal.ofReal (t ^ (s - 2)) *
            ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
              ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) := by
        intro t _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      rw [lintegral_lintegral_swap hmeas_2]
      rw [← lintegral_const_mul' _ _ (spectralConst_ne_top hs0 hs1)]
      refine lintegral_congr fun ξ => ?_
      have hcongr_t : ∀ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s - 2)) *
            ENNReal.ofReal ((t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
              ‖(Fv : Euc d → ℂ) ξ‖ ^ 2) =
          ENNReal.ofReal (t ^ (s - 1) * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2)) *
            ENNReal.ofReal (‖(Fv : Euc d → ℂ) ξ‖ ^ 2) := by
        intro t ht
        have ht_pos : 0 < t := ht
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have htp : t ^ (s - 2) * t = t ^ (s - 1) := by
          conv_lhs => arg 2; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos]; ring_nf
        calc t ^ (s - 2) * (t * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2)
            = (t ^ (s - 2) * t) * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2 := by ring
          _ = t ^ (s - 1) * (2 * Real.pi * ‖ξ‖) ^ 2 / (t + (2 * Real.pi * ‖ξ‖) ^ 2) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2 := by rw [htp]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_t,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_div_add hs0 (sq_nonneg _), mul_assoc (spectralConst s),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hpow : ((2 * Real.pi * ‖ξ‖) ^ 2) ^ s = (2 * Real.pi * ‖ξ‖) ^ (2 * s) := by
        rw [← Real.rpow_natCast (2 * Real.pi * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hpow]
    have hR : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 2)) *
          ENNReal.ofReal (∑ k ∈ F, (t * lam k / (t + lam k)) * (c k) ^ 2) =
        spectralConst s * ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2) := by
      have hsum_congr : ∀ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s - 2)) *
            ENNReal.ofReal (∑ k ∈ F, (t * lam k / (t + lam k)) * (c k) ^ 2) =
          ∑ k ∈ F, ENNReal.ofReal (t ^ (s - 1) * lam k / (t + lam k)) * ENNReal.ofReal ((c k) ^ 2) := by
        intro t ht
        have ht_pos : 0 < t := ht
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hlam_pos k; positivity)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlk := hlam_pos k
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have htp : t ^ (s - 2) * t = t ^ (s - 1) := by
          conv_lhs => arg 2; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos]; ring_nf
        calc t ^ (s - 2) * (t * lam k / (t + lam k) * (c k) ^ 2)
            = (t ^ (s - 2) * t) * lam k / (t + lam k) * (c k) ^ 2 := by ring
          _ = t ^ (s - 1) * lam k / (t + lam k) * (c k) ^ 2 := by rw [htp]
      rw [setLIntegral_congr_fun measurableSet_Ioi hsum_congr,
        lintegral_finsetSum F (fun k _ => (by fun_prop : Measurable _))]
      have hterm : ∀ k ∈ F,
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s - 1) * lam k / (t + lam k)) * ENNReal.ofReal ((c k) ^ 2) =
          spectralConst s * ENNReal.ofReal ((lam k) ^ s * (c k) ^ 2) := by
        intro k _
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_rpow_div_add hs0 (hlam_pos k).le, mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hlam_pos k).le _)]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hlam_pos k; positivity)]
    rw [hL, ← hR]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (hres t ht) zero_le
  have hinv : (spectralConst s)⁻¹ * spectralConst s = 1 :=
    ENNReal.inv_mul_cancel (spectralConst_ne_zero hs1) (spectralConst_ne_top hs0 hs1)
  calc ∫⁻ ξ : Euc d,
        ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2)
      = (spectralConst s)⁻¹ * (spectralConst s * ∫⁻ ξ : Euc d,
          ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Fv : Euc d → ℂ) ξ‖ ^ 2)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ (spectralConst s)⁻¹ * (spectralConst s * ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2)) :=
        mul_le_mul_of_nonneg_left htonelli zero_le
    _ = ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2) := by
        rw [← mul_assoc, hinv, one_mul]

/-! ### Module 6: Translation Plancherel, Slobodeckij kernel integral, and Fatou's lemma -/

noncomputable def translateSchwartz {d : ℕ} (h : Euc d) (ψ : 𝓢(Euc d, ℂ)) : 𝓢(Euc d, ℂ) where
  toFun x := ψ (x + h)
  smooth' := ψ.smooth'.comp (contDiff_id.add contDiff_const)
  decay' k n := by
    obtain ⟨C1, hC1⟩ := ψ.decay' k n
    obtain ⟨C0, hC0⟩ := ψ.decay' 0 n
    refine ⟨(2 : ℝ) ^ k * (max C1 0 + ‖h‖ ^ k * max C0 0), fun x => ?_⟩
    have hderiv : iteratedFDeriv ℝ n (fun y => ψ (y + h)) x = iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h) :=
      iteratedFDeriv_comp_add_right n (f := (ψ : Euc d → ℂ)) h x
    rw [hderiv]
    have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
      calc ‖x‖ = ‖(x + h) - h‖ := by simp
        _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
    have hpow : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x + h‖ ^ k + ‖h‖ ^ k) := by
      have hmax : ‖x + h‖ + ‖h‖ ≤ 2 * max ‖x + h‖ ‖h‖ := by
        linarith [le_max_left ‖x + h‖ ‖h‖, le_max_right ‖x + h‖ ‖h‖]
      have h1 : ‖x‖ ^ k ≤ (2 * max ‖x + h‖ ‖h‖) ^ k :=
        pow_le_pow_left₀ (norm_nonneg x) (htri.trans hmax) k
      have h2 : (max ‖x + h‖ ‖h‖) ^ k ≤ ‖x + h‖ ^ k + ‖h‖ ^ k := by
        rcases le_total ‖x + h‖ ‖h‖ with hle | hle
        · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (x + h)) k]
        · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg h) k]
      calc ‖x‖ ^ k ≤ (2 * max ‖x + h‖ ‖h‖) ^ k := h1
        _ = (2 : ℝ) ^ k * (max ‖x + h‖ ‖h‖) ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * (‖x + h‖ ^ k + ‖h‖ ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h1 : ‖x + h‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h)‖ ≤ max C1 0 :=
      (hC1 (x + h)).trans (le_max_left C1 0)
    have h0 : ‖iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h)‖ ≤ max C0 0 := by
      have h0' := hC0 (x + h)
      simp only [pow_zero, one_mul] at h0'
      exact h0'.trans (le_max_left C0 0)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h)‖
        ≤ (2 : ℝ) ^ k * (‖x + h‖ ^ k + ‖h‖ ^ k) * ‖iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h)‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖x + h‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h)‖ +
            ‖h‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : Euc d → ℂ) (x + h)‖) := by ring
      _ ≤ (2 : ℝ) ^ k * (max C1 0 + ‖h‖ ^ k * max C0 0) := by
          gcongr

lemma fourier_translateSchwartz {d : ℕ} (h : Euc d) (ψ : 𝓢(Euc d, ℂ)) (ξ : Euc d) :
    𝓕 (translateSchwartz h ψ) ξ = (Real.fourierChar (inner ℝ h ξ) : ℂ) * 𝓕 ψ ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change ∫ v : Euc d, (Real.fourierChar (-inner ℝ v ξ) : ℂ) • ψ (v + h) =
    (Real.fourierChar (inner ℝ h ξ) : ℂ) * ∫ v : Euc d, (Real.fourierChar (-inner ℝ v ξ) : ℂ) • ψ v
  simp only [smul_eq_mul]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (Euc d)))
    (fun v : Euc d => (Real.fourierChar (-inner ℝ (v - h) ξ) : ℂ) * ψ v) h
  have hshift' : ∫ v : Euc d, (Real.fourierChar (-inner ℝ v ξ) : ℂ) * ψ (v + h) =
      ∫ v : Euc d, (Real.fourierChar (-inner ℝ (v - h) ξ) : ℂ) * ψ v := by
    simpa [add_sub_cancel_right] using hshift
  rw [hshift', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hchar : (Real.fourierChar (-inner ℝ (v - h) ξ) : ℂ) =
      (Real.fourierChar (inner ℝ h ξ) : ℂ) * (Real.fourierChar (-inner ℝ v ξ) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [inner_sub_left]
    ring
  dsimp only
  rw [hchar, mul_assoc]

lemma norm_fourierChar_sub_one_le (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1‖ ≤ min 2 (2 * Real.pi * |t|) := by
  apply le_min
  · calc ‖(Real.fourierChar t : ℂ) - 1‖ ≤ ‖(Real.fourierChar t : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Circle.norm_coe]; norm_num
  · rw [Real.fourierChar_apply]
    set θ : ℝ := 2 * Real.pi * t
    have hsq : ‖Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
      rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
        linarith
      have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
        calc Real.sin (θ / 2) ^ 2 = |Real.sin (θ / 2)| ^ 2 := (sq_abs _).symm
          _ ≤ |θ / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (θ / 2) ^ 2 := sq_abs _
      nlinarith
    have hθ_abs : |θ| = 2 * Real.pi * |t| := by
      simp only [θ, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← hθ_abs]
    have h1 : ‖Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [norm_nonneg (Complex.exp (↑θ * Complex.I) - 1), abs_nonneg θ]

lemma continuous_fourierChar_inner_sub_one {d : ℕ} (h : Euc d) :
    Continuous (fun ξ : Euc d => (Real.fourierChar (inner ℝ h ξ) : ℂ) - 1) := by
  have heq : (fun ξ : Euc d => (Real.fourierChar (inner ℝ h ξ) : ℂ) - 1) =
      fun ξ => Complex.exp (↑(2 * Real.pi * inner ℝ h ξ) * Complex.I) - 1 := by
    ext ξ; rw [Real.fourierChar_apply]
  rw [heq]
  have h1 : Continuous (fun ξ : Euc d => (2 * Real.pi * inner ℝ h ξ : ℝ)) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).mul continuous_const)).sub
    continuous_const

lemma memLp_fourierChar_sub_one_mul {d : ℕ} (h : Euc d) (g : Lp ℂ 2 (volume : Measure (Euc d))) :
    MemLp (fun ξ : Euc d => ((Real.fourierChar (inner ℝ h ξ) : ℂ) - 1) * (g : Euc d → ℂ) ξ) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : Euc d => ((Real.fourierChar (inner ℝ h ξ) : ℂ) - 1) * (g : Euc d → ℂ) ξ) volume :=
    (continuous_fourierChar_inner_sub_one h).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  refine ((Lp.memLp g).norm.integrable_sq.const_mul 4).mono' (hmeas.norm.pow 2)
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hb : ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ≤ 2 :=
    (norm_fourierChar_sub_one_le _).trans (min_le_left _ _)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  have hb2 : ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 ≤ 4 := by
    calc ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = 4 := by norm_num
  exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)

lemma translation_plancherel_L2 {d : ℕ} (h : Euc d) (f : Lp ℂ 2 (volume : Measure (Euc d))) :
    ∫ x : Euc d, ‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ ^ 2 =
      ∫ ξ : Euc d, ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
        ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 := by
  let transLp : Lp ℂ 2 (volume : Measure (Euc d)) → Lp ℂ 2 (volume : Measure (Euc d)) := fun g =>
    ((Lp.memLp g).comp_measurePreserving (measurePreserving_add_right volume h)).toLp _
  have htrans_norm : ∀ g : Lp ℂ 2 (volume : Measure (Euc d)), ‖transLp g‖ = ‖g‖ := by
    intro g
    have hsq : ‖transLp g‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral_norm_sq, L2_norm_sq_eq_integral_norm_sq]
      have hcongr : (fun x => ‖(transLp g : Euc d → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => ‖(g : Euc d → ℂ) (x + h)‖ ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp g).comp_measurePreserving (measurePreserving_add_right volume h))] with x hx
        rw [hx]; rfl
      rw [integral_congr_ae hcongr]
      exact integral_add_right_eq_self (fun x => ‖(g : Euc d → ℂ) x‖ ^ 2) h
    nlinarith [norm_nonneg (transLp g), norm_nonneg g]
  have htrans_sub : ∀ g₁ g₂ : Lp ℂ 2 (volume : Measure (Euc d)), transLp (g₁ - g₂) = transLp g₁ - transLp g₂ := by
    intro g₁ g₂
    apply Lp.ext
    have hsub_ae : (fun x => ((g₁ - g₂ : Lp ℂ 2 volume) : Euc d → ℂ) (x + h)) =ᵐ[volume]
        fun x => (g₁ : Euc d → ℂ) (x + h) - (g₂ : Euc d → ℂ) (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub g₁ g₂)
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (g₁ - g₂)).comp_measurePreserving (measurePreserving_add_right volume h)),
      Lp.coeFn_sub (transLp g₁) (transLp g₂),
      MemLp.coeFn_toLp ((Lp.memLp g₁).comp_measurePreserving (measurePreserving_add_right volume h)),
      MemLp.coeFn_toLp ((Lp.memLp g₂).comp_measurePreserving (measurePreserving_add_right volume h)),
      hsub_ae] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4]
    exact h5
  have hL_eq : ∀ g : Lp ℂ 2 (volume : Measure (Euc d)),
      ∫ x : Euc d, ‖(g : Euc d → ℂ) (x + h) - (g : Euc d → ℂ) x‖ ^ 2 = ‖transLp g - g‖ ^ 2 := by
    intro g
    rw [L2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (transLp g) g,
      MemLp.coeFn_toLp ((Lp.memLp g).comp_measurePreserving (measurePreserving_add_right volume h))] with x h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  let mult : Euc d → ℂ := fun ξ => (Real.fourierChar (inner ℝ h ξ) : ℂ) - 1
  have hmult_bdd : ∀ ξ : Euc d, ‖mult ξ‖ ≤ 2 := fun ξ =>
    (norm_fourierChar_sub_one_le (inner ℝ h ξ)).trans (min_le_left _ _)
  let multLp : Lp ℂ 2 (volume : Measure (Euc d)) → Lp ℂ 2 (volume : Measure (Euc d)) := fun g =>
    (memLp_fourierChar_sub_one_mul h (𝓕 g : Lp ℂ 2 volume)).toLp _
  have hmult_sub : ∀ g₁ g₂ : Lp ℂ 2 (volume : Measure (Euc d)), multLp (g₁ - g₂) = multLp g₁ - multLp g₂ := by
    intro g₁ g₂
    apply Lp.ext
    have hfs : ((𝓕 (g₁ - g₂) : Lp ℂ 2 volume) : Euc d → ℂ) =ᵐ[volume]
        fun ξ => ((𝓕 g₁ : Lp ℂ 2 volume) : Euc d → ℂ) ξ - ((𝓕 g₂ : Lp ℂ 2 volume) : Euc d → ℂ) ξ := by
      have hmap : (𝓕 (g₁ - g₂) : Lp ℂ 2 volume) = (𝓕 g₁ : Lp ℂ 2 volume) - (𝓕 g₂ : Lp ℂ 2 volume) :=
        (Lp.fourierTransformₗᵢ (Euc d) ℂ).map_sub g₁ g₂
      rw [hmap]
      exact Lp.coeFn_sub _ _
    filter_upwards [MemLp.coeFn_toLp (memLp_fourierChar_sub_one_mul h (𝓕 (g₁ - g₂) : Lp ℂ 2 volume)),
      Lp.coeFn_sub (multLp g₁) (multLp g₂),
      MemLp.coeFn_toLp (memLp_fourierChar_sub_one_mul h (𝓕 g₁ : Lp ℂ 2 volume)),
      MemLp.coeFn_toLp (memLp_fourierChar_sub_one_mul h (𝓕 g₂ : Lp ℂ 2 volume)), hfs] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4, h5, mul_sub]
  have hmult_norm : ∀ g : Lp ℂ 2 (volume : Measure (Euc d)), ‖multLp g‖ ≤ 2 * ‖g‖ := by
    intro g
    have hsq : ‖multLp g‖ ^ 2 ≤ (2 * ‖g‖) ^ 2 := by
      rw [L2_norm_sq_eq_integral_norm_sq, mul_pow, ← Lp.norm_fourier_eq g, L2_norm_sq_eq_integral_norm_sq,
        ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp (multLp g)).norm.integrable_sq
        ((Lp.memLp (𝓕 g : Lp ℂ 2 volume)).norm.integrable_sq.const_mul _) ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_fourierChar_sub_one_mul h (𝓕 g : Lp ℂ 2 volume))] with ξ hξ
      rw [hξ, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmult_bdd ξ) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (multLp g), norm_nonneg g]
  have hR_eq : ∀ g : Lp ℂ 2 (volume : Measure (Euc d)),
      ∫ ξ : Euc d, ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
        ‖((𝓕 g : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 = ‖multLp g‖ ^ 2 := by
    intro g
    rw [L2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_fourierChar_sub_one_mul h (𝓕 g : Lp ℂ 2 volume))] with ξ hξ
    rw [hξ, norm_mul, mul_pow]
  rw [hL_eq f, hR_eq f]
  have hcontL : Continuous (fun g : Lp ℂ 2 (volume : Measure (Euc d)) => ‖transLp g - g‖ ^ 2) := by
    have htrans_cont : Continuous transLp := by
      rw [Metric.continuous_iff]
      intro g ε hε
      refine ⟨ε, hε, fun g' hg' => ?_⟩
      rw [dist_eq_norm, ← htrans_sub, htrans_norm]
      simpa [dist_eq_norm] using hg'
    exact ((htrans_cont.sub continuous_id).norm).pow 2
  have hcontR : Continuous (fun g : Lp ℂ 2 (volume : Measure (Euc d)) => ‖multLp g‖ ^ 2) := by
    have hmult_cont' : Continuous multLp := by
      rw [Metric.continuous_iff]
      intro g ε hε
      refine ⟨ε / 2, by linarith, fun g' hg' => ?_⟩
      rw [dist_eq_norm, ← hmult_sub]
      calc ‖multLp (g' - g)‖ ≤ 2 * ‖g' - g‖ := hmult_norm _
        _ < 2 * (ε / 2) := by simpa [dist_eq_norm] using mul_lt_mul_of_pos_left hg' zero_lt_two
        _ = ε := by ring
    exact (hmult_cont'.norm).pow 2
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := Euc d) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer hcontL hcontR ?_) f
  ext ψ
  simp only [Function.comp_apply]
  change ‖transLp (ψ.toLp 2 volume) - ψ.toLp 2 volume‖ ^ 2 = ‖multLp (ψ.toLp 2 volume)‖ ^ 2
  rw [← hL_eq, ← hR_eq]
  have hL_sch : ∫ x : Euc d, ‖(ψ.toLp 2 volume : Euc d → ℂ) (x + h) - (ψ.toLp 2 volume : Euc d → ℂ) x‖ ^ 2 =
      ∫ x : Euc d, ‖(translateSchwartz h ψ - ψ) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    have h1 := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp (ψ.coeFn_toLp 2 volume)
    filter_upwards [h1, ψ.coeFn_toLp 2 volume] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1
    rw [hx1, hx2]; rfl
  have hR_sch : ∫ ξ : Euc d, ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
        ‖((𝓕 (ψ.toLp 2 volume) : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 =
      ∫ ξ : Euc d, ‖𝓕 (translateSchwartz h ψ - ψ) ξ‖ ^ 2 := by
    rw [SchwartzMap.toLp_fourier_eq]
    refine integral_congr_ae ?_
    have hfsub : 𝓕 (translateSchwartz h ψ - ψ) = 𝓕 (translateSchwartz h ψ) - 𝓕 ψ :=
      (SchwartzMap.fourierTransformCLM ℂ).map_sub _ _
    filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, hfsub, sub_apply, fourier_translateSchwartz, ← sub_one_mul, norm_mul, mul_pow]
  rw [hL_sch, hR_sch]
  exact (SchwartzMap.integral_norm_sq_fourier (translateSchwartz h ψ - ψ)).symm

lemma lintegral_comp_smul_pos {d : ℕ} {r : ℝ} (hr : 0 < r) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Euc d, f (r • x) = ENNReal.ofReal ((r ^ d)⁻¹) * ∫⁻ y : Euc d, f y := by
  have hmap : Measure.map (fun x : Euc d => r • x) (volume : Measure (Euc d)) =
      ENNReal.ofReal ((r ^ d)⁻¹) • (volume : Measure (Euc d)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul r) hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_smul (volume : Measure (Euc d)) (r := r) hr.ne' s
    simpa [finrank_euclideanSpace, abs_of_pos (pow_pos hr d)] using hpre
  calc ∫⁻ x : Euc d, f (r • x)
      = ∫⁻ y : Euc d, f y ∂(Measure.map (fun x : Euc d => r • x) volume) :=
        (lintegral_map hf (measurable_const_smul r)).symm
    _ = ENNReal.ofReal ((r ^ d)⁻¹) * ∫⁻ y : Euc d, f y := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]

lemma tsum_int_ennreal_split (f : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n + 1 : ℤ))) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -(n + 1 : ℤ))
      invFun := fun k => match k with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := by
        rintro (n | n)
        · rfl
        · change (match Int.negSucc n with | Int.ofNat m => Sum.inl m | Int.negSucc m => Sum.inr m) = Sum.inr n
          rfl
      right_inv := by
        rintro (n | n)
        · rfl
        · change -((n : ℤ) + 1) = Int.negSucc n; omega }
  rw [← e.tsum_eq]
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

noncomputable def slobodeckijKernelConst (d : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : Euc d, ENNReal.ofReal (min 2 (2 * Real.pi * ‖u‖) ^ 2 / ‖u‖ ^ ((d : ℝ) + 2 * s))

lemma slobodeckijKernelConst_lt_top {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    slobodeckijKernelConst d s < ⊤ := by
  have _ : Nontrivial (Euc d) := by
    have hfin : 0 < Module.finrank ℝ (Euc d) := by simpa [finrank_euclideanSpace] using hd
    exact Module.nontrivial_of_finrank_pos hfin
  set g : Euc d → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (min 2 (2 * Real.pi * ‖u‖) ^ 2 / ‖u‖ ^ ((d : ℝ) + 2 * s))
  let shell : ℤ → Set (Euc d) := fun k => {u | (2 : ℝ) ^ k ≤ ‖u‖ ∧ ‖u‖ < (2 : ℝ) ^ (k + 1)}
  have hcov : ({(0 : Euc d)}ᶜ : Set (Euc d)) ⊆ ⋃ k : ℤ, shell k := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
    have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine Set.mem_iUnion.2 ⟨⌊Real.logb 2 ‖u‖⌋, ?_, ?_⟩
    · have hle : (⌊Real.logb 2 ‖u‖⌋ : ℝ) ≤ Real.logb 2 ‖u‖ := Int.floor_le _
      calc (2 : ℝ) ^ (⌊Real.logb 2 ‖u‖⌋ : ℤ)
          = (2 : ℝ) ^ (⌊Real.logb 2 ‖u‖⌋ : ℝ) := (Real.rpow_intCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 ‖u‖) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = ‖u‖ := Real.rpow_logb (by norm_num) (by norm_num) hpos
    · have hlt : Real.logb 2 ‖u‖ < (⌊Real.logb 2 ‖u‖⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      calc ‖u‖ = (2 : ℝ) ^ (Real.logb 2 ‖u‖) := (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
        _ < (2 : ℝ) ^ ((⌊Real.logb 2 ‖u‖⌋ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
        _ = (2 : ℝ) ^ ((⌊Real.logb 2 ‖u‖⌋ + 1 : ℤ) : ℝ) := by push_cast; rfl
        _ = (2 : ℝ) ^ (⌊Real.logb 2 ‖u‖⌋ + 1 : ℤ) := Real.rpow_intCast 2 _
  have hle_sum : slobodeckijKernelConst d s ≤ ∑' k : ℤ, ∫⁻ u in shell k, g u := by
    have h1 : slobodeckijKernelConst d s = ∫⁻ u in ({(0 : Euc d)}ᶜ : Set (Euc d)), g u := by
      rw [slobodeckijKernelConst, restrict_compl_singleton]
    rw [h1]
    exact (lintegral_mono_set hcov).trans (lintegral_iUnion_le shell g)
  set V1 : ℝ := (volume (Metric.ball (0 : Euc d) 1)).toReal
  have hV1_lt : volume (Metric.ball (0 : Euc d) 1) < ⊤ := measure_ball_lt_top
  have hV1_eq : volume (Metric.ball (0 : Euc d) 1) = ENNReal.ofReal V1 :=
    (ENNReal.ofReal_toReal hV1_lt.ne).symm
  have hshell_vol : ∀ k : ℤ, volume (shell k) ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * V1) := by
    intro k
    have hsub : shell k ⊆ Metric.ball (0 : Euc d) ((2 : ℝ) ^ (k + 1)) := fun u hu => by
      simpa [Metric.mem_ball, dist_zero_right] using hu.2
    have hpos : 0 < (2 : ℝ) ^ (k + 1) := zpow_pos two_pos _
    calc volume (shell k)
        ≤ volume (Metric.ball (0 : Euc d) ((2 : ℝ) ^ (k + 1))) := measure_mono hsub
      _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d) * volume (Metric.ball (0 : Euc d) 1) := by
          have := Measure.addHaar_ball_of_pos (volume : Measure (Euc d)) (0 : Euc d) hpos
          simpa [finrank_euclideanSpace] using this
      _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * V1) := by
          rw [hV1_eq, ← ENNReal.ofReal_mul (by positivity)]
  have hpos_shell : ∀ n : ℕ,
      ∫⁻ u in shell (n : ℤ), g u ≤
        ENNReal.ofReal (4 * (2 : ℝ) ^ d * V1 * ((2 : ℝ) ^ (-2 * s)) ^ n) := by
    intro n
    have hpt : ∀ u ∈ shell (n : ℤ),
        g u ≤ ENNReal.ofReal (4 / ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s)) := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      have hnum : min 2 (2 * Real.pi * ‖u‖) ^ 2 ≤ 4 := by
        have hle : min 2 (2 * Real.pi * ‖u‖) ≤ 2 := min_le_left _ _
        have hnn : 0 ≤ min 2 (2 * Real.pi * ‖u‖) := le_min zero_le_two (by positivity)
        nlinarith
      have hden : ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s) ≤ ‖u‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_le_rpow (zpow_pos two_pos _).le hu.1 (by positivity)
      exact div_le_div₀ (by norm_num) hnum (Real.rpow_pos_of_pos (zpow_pos two_pos _) _) hden
    have hmeas_shell : MeasurableSet (shell (n : ℤ)) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    calc ∫⁻ u in shell (n : ℤ), g u
        ≤ ∫⁻ _ in shell (n : ℤ), ENNReal.ofReal (4 / ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s)) :=
          setLIntegral_mono' hmeas_shell hpt
      _ = ENNReal.ofReal (4 / ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s)) * volume (shell (n : ℤ)) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 / ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (((2 : ℝ) ^ ((n : ℤ) + 1)) ^ d * V1) :=
          mul_le_mul_of_nonneg_left (hshell_vol (n : ℤ)) zero_le
      _ = ENNReal.ofReal ((4 / ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s)) *
            (((2 : ℝ) ^ ((n : ℤ) + 1)) ^ d * V1)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (4 * (2 : ℝ) ^ d * V1 * ((2 : ℝ) ^ (-2 * s)) ^ n) := by
          congr 1
          have hpow1 : ((2 : ℝ) ^ (n : ℤ)) ^ ((d : ℝ) + 2 * s) =
              ((2 : ℝ) ^ n) ^ d * ((2 : ℝ) ^ (2 * s)) ^ n := by
            rw [zpow_natCast, Real.rpow_add (pow_pos two_pos n), Real.rpow_natCast,
              ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_natCast ((2 : ℝ) ^ (2 * s)) n, ← Real.rpow_mul two_pos.le]
            ring_nf
          have hpow2 : ((2 : ℝ) ^ ((n : ℤ) + 1)) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ n) ^ d := by
            rw [zpow_add₀ two_pos.ne', zpow_natCast, zpow_one, mul_pow]; ring
          have hpow3 : ((2 : ℝ) ^ (-2 * s)) ^ n = (((2 : ℝ) ^ (2 * s)) ^ n)⁻¹ := by
            rw [neg_mul, Real.rpow_neg two_pos.le, inv_pow]
          rw [hpow1, hpow2, hpow3]
          have hdpos : ((2 : ℝ) ^ n) ^ d ≠ 0 := by positivity
          have hspos : ((2 : ℝ) ^ (2 * s)) ^ n ≠ 0 := by positivity
          field_simp [hdpos, hspos]
  have hneg_shell : ∀ n : ℕ,
      ∫⁻ u in shell (-(n + 1 : ℤ)), g u ≤
        ENNReal.ofReal ((2 * Real.pi) ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * V1 *
          ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n) := by
    intro n
    set k : ℤ := -(n + 1 : ℤ)
    have hk1 : k + 1 = -(n : ℤ) := by omega
    have hpt : ∀ u ∈ shell k,
        g u ≤ ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 /
          ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s)) := by
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      have hnum : min 2 (2 * Real.pi * ‖u‖) ^ 2 ≤ (2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 := by
        have hle : min 2 (2 * Real.pi * ‖u‖) ≤ 2 * Real.pi * (2 : ℝ) ^ (k + 1) :=
          (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hu.2.le (by positivity))
        have hnn : 0 ≤ min 2 (2 * Real.pi * ‖u‖) := le_min zero_le_two (by positivity)
        exact pow_le_pow_left₀ hnn hle 2
      have hden : ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s) ≤ ‖u‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_le_rpow (zpow_pos two_pos _).le hu.1 (by positivity)
      exact div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos (zpow_pos two_pos _) _) hden
    have hmeas_shell : MeasurableSet (shell k) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    calc ∫⁻ u in shell k, g u
        ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 /
            ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s)) := setLIntegral_mono' hmeas_shell hpt
      _ = ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 /
            ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s)) * volume (shell k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 /
            ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s)) * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d * V1) :=
          mul_le_mul_of_nonneg_left (hshell_vol k) zero_le
      _ = ENNReal.ofReal (((2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 /
            ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s)) * (((2 : ℝ) ^ (k + 1)) ^ d * V1)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((2 * Real.pi) ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * V1 *
            ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n) := by
          congr 1
          have hr1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [hk1, ← Real.rpow_intCast]; norm_cast
          have hr2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (-(n : ℝ) - 1) := by
            have : (k : ℝ) = -(n : ℝ) - 1 := by simp only [k]; push_cast; ring
            rw [← Real.rpow_intCast, this]
          have hpow_a : ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) = (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
            rw [hr1, ← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; congr 1; ring
          have hpow_b : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ (-((d : ℝ) * (n : ℝ))) := by
            rw [hr1, ← Real.rpow_natCast _ d, ← Real.rpow_mul two_pos.le]; congr 1; ring
          have hpow_c : ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s) =
              (2 : ℝ) ^ ((-(n : ℝ) - 1) * ((d : ℝ) + 2 * s)) := by
            rw [hr2, ← Real.rpow_mul two_pos.le]
          have hpow_d : ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n = (2 : ℝ) ^ (-(2 - 2 * s) * (n : ℝ)) := by
            rw [← Real.rpow_natCast _ n, ← Real.rpow_mul two_pos.le]
          calc (2 * Real.pi * (2 : ℝ) ^ (k + 1)) ^ 2 / ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s) *
                (((2 : ℝ) ^ (k + 1)) ^ d * V1)
              = (2 * Real.pi) ^ 2 * V1 *
                (((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) * ((2 : ℝ) ^ (k + 1)) ^ d /
                  ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2 * s)) := by ring
            _ = (2 * Real.pi) ^ 2 * V1 *
                ((2 : ℝ) ^ (-(2 * (n : ℝ))) * (2 : ℝ) ^ (-((d : ℝ) * (n : ℝ))) /
                  (2 : ℝ) ^ ((-(n : ℝ) - 1) * ((d : ℝ) + 2 * s))) := by
                rw [hpow_a, hpow_b, hpow_c]
            _ = (2 * Real.pi) ^ 2 * V1 *
                (2 : ℝ) ^ (((d : ℝ) + 2 * s) + -(2 - 2 * s) * (n : ℝ)) := by
                rw [← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
                congr 2; ring
            _ = (2 * Real.pi) ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * V1 *
                ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n := by
                rw [Real.rpow_add two_pos, ← hpow_d]; ring
  have hz_split : (∑' k : ℤ, ∫⁻ u in shell k, g u) =
      (∑' n : ℕ, ∫⁻ u in shell (n : ℤ), g u) + (∑' n : ℕ, ∫⁻ u in shell (-(n + 1 : ℤ)), g u) :=
    tsum_int_ennreal_split (fun k => ∫⁻ u in shell k, g u)
  have hsum1 : (∑' n : ℕ, ∫⁻ u in shell (n : ℤ), g u) < ⊤ := by
    have hr_lt : (2 : ℝ) ^ (-2 * s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hgeom : Summable (fun n : ℕ => 4 * (2 : ℝ) ^ d * V1 * ((2 : ℝ) ^ (-2 * s)) ^ n) :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hr_lt).mul_left _
    calc (∑' n : ℕ, ∫⁻ u in shell (n : ℤ), g u)
        ≤ ∑' n : ℕ, ENNReal.ofReal (4 * (2 : ℝ) ^ d * V1 * ((2 : ℝ) ^ (-2 * s)) ^ n) :=
          ENNReal.tsum_le_tsum hpos_shell
      _ = ENNReal.ofReal (∑' n : ℕ, 4 * (2 : ℝ) ^ d * V1 * ((2 : ℝ) ^ (-2 * s)) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsum2 : (∑' n : ℕ, ∫⁻ u in shell (-(n + 1 : ℤ)), g u) < ⊤ := by
    have hr_lt : (2 : ℝ) ^ (-(2 - 2 * s)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hgeom : Summable (fun n : ℕ =>
        (2 * Real.pi) ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * V1 * ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n) :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hr_lt).mul_left _
    calc (∑' n : ℕ, ∫⁻ u in shell (-(n + 1 : ℤ)), g u)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * Real.pi) ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * V1 *
            ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n) := ENNReal.tsum_le_tsum hneg_shell
      _ = ENNReal.ofReal (∑' n : ℕ, (2 * Real.pi) ^ 2 * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * V1 *
            ((2 : ℝ) ^ (-(2 - 2 * s))) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (hle_sum.trans_eq hz_split) (ENNReal.add_lt_top.2 ⟨hsum1, hsum2⟩)

lemma slobodeckij_kernel_scaling {d : ℕ} {s : ℝ} (hs0 : 0 < s) (ξ : Euc d) :
    ∫⁻ h : Euc d, ENNReal.ofReal (min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * s)) =
      slobodeckijKernelConst d s * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Real.zero_rpow (by linarith : (2 * s : ℝ) ≠ 0)]
  · have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set f : Euc d → ℝ≥0∞ := fun u =>
      ENNReal.ofReal (min 2 (2 * Real.pi * ‖u‖) ^ 2 / ‖u‖ ^ ((d : ℝ) + 2 * s))
    have hf_meas : Measurable f := by fun_prop
    have hscale := lintegral_comp_smul_pos hr hf_meas
    have hcongr : ∀ h : Euc d,
        ENNReal.ofReal (min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * s)) =
        ENNReal.ofReal (‖ξ‖ ^ ((d : ℝ) + 2 * s)) * f (‖ξ‖ • h) := by
      intro h
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      have hnorm : ‖‖ξ‖ • h‖ = ‖ξ‖ * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rw [hnorm, Real.mul_rpow hr.le (norm_nonneg h)]
      have hcomm : 2 * Real.pi * (‖ξ‖ * ‖h‖) = 2 * Real.pi * ‖h‖ * ‖ξ‖ := by ring
      rw [hcomm]
      have hne : ‖ξ‖ ^ ((d : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp [hne]
    simp_rw [hcongr]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    have hpow : ‖ξ‖ ^ ((d : ℝ) + 2 * s) * (‖ξ‖ ^ d)⁻¹ = ‖ξ‖ ^ (2 * s) := by
      rw [Real.rpow_add hr, Real.rpow_natCast]
      have hne : ‖ξ‖ ^ d ≠ 0 := (pow_pos hr d).ne'
      field_simp [hne]
    rw [hpow, mul_comm]
    rfl

lemma finite_sum_slobodeckij_lintegral_bound {d : ℕ} (hd : 0 < d) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)))
    (lam : ℕ → ℝ) (hlam_pos : ∀ k, 0 < lam k)
    (heig : ∀ k, IsDirichletEigenfunction Ω (Φ k) (lam k))
    (F : Finset ℕ) (c : ℕ → ℝ) :
    let v : Lp ℝ 2 (volume.restrict Ω) := ∑ k ∈ F, c k • Φ k
    let μΩ : Measure (Euc d) := volume.restrict Ω
    ∫⁻ p : Euc d × Euc d,
        ENNReal.ofReal ((|v p.1 - v p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2) ∂(μΩ.prod μΩ) ≤
      slobodeckijKernelConst d s * ENNReal.ofReal (((2 * Real.pi) ^ (2 * s))⁻¹) *
        ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2) := by
  intro v μΩ
  set f : Lp ℂ 2 (volume : Measure (Euc d)) := extZero hΩ v
  have hdom :
      ∫⁻ p : Euc d × Euc d,
          ENNReal.ofReal ((|v p.1 - v p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2) ∂(μΩ.prod μΩ) ≤
      ∫⁻ p : Euc d × Euc d,
          ENNReal.ofReal (‖(f : Euc d → ℂ) p.1 - (f : Euc d → ℂ) p.2‖ ^ 2 /
            ‖p.1 - p.2‖ ^ ((d : ℝ) + 2 * s)) ∂(volume.prod volume) := by
    have hae1 : ∀ᵐ x ∂μΩ, (f : Euc d → ℂ) x = (v x : ℂ) := by
      have := ae_restrict_of_ae (s := Ω) (coeFn_extZero hΩ v)
      filter_upwards [this, ae_restrict_mem hΩ.measurableSet] with x hx hmem
      simpa [extZeroFun, hmem] using hx
    have hprod_ae : ∀ᵐ p ∂(μΩ.prod μΩ),
        ENNReal.ofReal ((|v p.1 - v p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2) =
        ENNReal.ofReal (‖(f : Euc d → ℂ) p.1 - (f : Euc d → ℂ) p.2‖ ^ 2 /
          ‖p.1 - p.2‖ ^ ((d : ℝ) + 2 * s)) := by
      have hf1 : ∀ᵐ p : Euc d × Euc d ∂(μΩ.prod μΩ), (f : Euc d → ℂ) p.1 = (v p.1 : ℂ) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae1
      have hf2 : ∀ᵐ p : Euc d × Euc d ∂(μΩ.prod μΩ), (f : Euc d → ℂ) p.2 = (v p.2 : ℂ) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae1
      filter_upwards [hf1, hf2] with p h1 h2
      congr 1
      rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_pow]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [lintegral_congr_ae hprod_ae]
    exact lintegral_mono' (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) le_rfl
  have hcov :
      ∫⁻ p : Euc d × Euc d,
          ENNReal.ofReal (‖(f : Euc d → ℂ) p.1 - (f : Euc d → ℂ) p.2‖ ^ 2 /
            ‖p.1 - p.2‖ ^ ((d : ℝ) + 2 * s)) ∂(volume.prod volume) =
      ∫⁻ h : Euc d, ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
        ∫⁻ x : Euc d, ENNReal.ofReal (‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ ^ 2) := by
    have hmeas_prod : AEMeasurable
        (fun p : Euc d × Euc d =>
          ENNReal.ofReal (‖(f : Euc d → ℂ) p.1 - (f : Euc d → ℂ) p.2‖ ^ 2 /
            ‖p.1 - p.2‖ ^ ((d : ℝ) + 2 * s)))
        (volume.prod volume) := by
      have hf1 : AEStronglyMeasurable (fun p : Euc d × Euc d => (f : Euc d → ℂ) p.1) (volume.prod volume) :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hf2 : AEStronglyMeasurable (fun p : Euc d × Euc d => (f : Euc d → ℂ) p.2) (volume.prod volume) :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hnum : AEMeasurable (fun p : Euc d × Euc d => ‖(f : Euc d → ℂ) p.1 - (f : Euc d → ℂ) p.2‖ ^ 2)
          (volume.prod volume) := ((hf1.sub hf2).norm.pow 2).aemeasurable
      have hden : Measurable (fun p : Euc d × Euc d => ‖p.1 - p.2‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
      exact (hnum.div hden.aemeasurable).ennreal_ofReal
    rw [lintegral_prod _ hmeas_prod]
    have hshift : ∀ x : Euc d,
        ∫⁻ y : Euc d, ENNReal.ofReal (‖(f : Euc d → ℂ) x - (f : Euc d → ℂ) y‖ ^ 2 /
          ‖x - y‖ ^ ((d : ℝ) + 2 * s)) =
        ∫⁻ h : Euc d, ENNReal.ofReal (‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ ^ 2 /
          ‖h‖ ^ ((d : ℝ) + 2 * s)) := by
      intro x
      have htr := lintegral_add_left_eq_self (μ := (volume : Measure (Euc d)))
        (fun h : Euc d => ENNReal.ofReal (‖(f : Euc d → ℂ) x - (f : Euc d → ℂ) h‖ ^ 2 /
          ‖x - h‖ ^ ((d : ℝ) + 2 * s))) x
      rw [← htr]
      refine lintegral_congr fun h => ?_
      congr 1
      have hnorm1 : ‖(f : Euc d → ℂ) x - (f : Euc d → ℂ) (x + h)‖ =
          ‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ := norm_sub_rev _ _
      have hnorm2 : ‖x - (x + h)‖ = ‖h‖ := by simp
      rw [hnorm1, hnorm2]
    simp_rw [hshift]
    have hmeas_xh : AEMeasurable
        (fun p : Euc d × Euc d =>
          ENNReal.ofReal (‖(f : Euc d → ℂ) (p.1 + p.2) - (f : Euc d → ℂ) p.1‖ ^ 2 /
            ‖p.2‖ ^ ((d : ℝ) + 2 * s)))
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun p : Euc d × Euc d => (p.1 + p.2, p.1))
          (volume.prod volume) (volume.prod volume) := by
        have h1 : MeasurePreserving (fun p : Euc d × Euc d => (p.1, p.2 + p.1))
            (volume.prod volume) (volume.prod volume) :=
          MeasurePreserving.skew_product (g := fun (x y : Euc d) => y + x)
            (MeasurePreserving.id volume) (by fun_prop)
            (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume x).map_eq)
        have h2 : MeasurePreserving (fun p : Euc d × Euc d => (p.2, p.1))
            (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
        have hcomp := h2.comp h1
        have heq : (fun p : Euc d × Euc d => (p.1 + p.2, p.1)) =
            (fun p : Euc d × Euc d => (p.2, p.1)) ∘ (fun p : Euc d × Euc d => (p.1, p.2 + p.1)) := by
          ext p <;> simp [add_comm]
        rw [heq]
        exact hcomp
      have hf_add : AEStronglyMeasurable (fun p : Euc d × Euc d => (f : Euc d → ℂ) (p.1 + p.2))
          (volume.prod volume) :=
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      have hf_fst : AEStronglyMeasurable (fun p : Euc d × Euc d => (f : Euc d → ℂ) p.1)
          (volume.prod volume) :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hnum : AEMeasurable (fun p : Euc d × Euc d => ‖(f : Euc d → ℂ) (p.1 + p.2) - (f : Euc d → ℂ) p.1‖ ^ 2)
          (volume.prod volume) := ((hf_add.sub hf_fst).norm.pow 2).aemeasurable
      have hden : Measurable (fun p : Euc d × Euc d => ‖p.2‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
      exact (hnum.div hden.aemeasurable).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas_xh]
    refine lintegral_congr fun h => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hplanch :
      ∫⁻ h : Euc d, ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
        ∫⁻ x : Euc d, ENNReal.ofReal (‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ ^ 2) ≤
      slobodeckijKernelConst d s *
        ∫⁻ ξ : Euc d, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) := by
    have hinner : ∀ h : Euc d,
        ∫⁻ x : Euc d, ENNReal.ofReal (‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ ^ 2) =
        ∫⁻ ξ : Euc d, ENNReal.ofReal (‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
          ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) := by
      intro h
      have hintL : Integrable (fun x : Euc d => ‖(f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x‖ ^ 2) volume := by
        have hmem : MemLp (fun x : Euc d => (f : Euc d → ℂ) (x + h) - (f : Euc d → ℂ) x) 2 volume :=
          ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume h)).sub (Lp.memLp f)
        exact hmem.norm.integrable_sq
      have hintR : Integrable (fun ξ : Euc d => ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
          ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) volume := by
        have hmem := memLp_fourierChar_sub_one_mul h (𝓕 f : Lp ℂ 2 volume)
        refine hmem.norm.integrable_sq.congr (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [norm_mul, mul_pow]
      rw [← ofReal_integral_eq_lintegral_ofReal hintL (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hintR (Filter.Eventually.of_forall fun _ => by positivity),
        translation_plancherel_L2 h f]
    simp_rw [hinner]
    have hpt_bd : ∀ h : Euc d,
        ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
          ∫⁻ ξ : Euc d, ENNReal.ofReal (‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
            ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) ≤
        ∫⁻ ξ : Euc d, ENNReal.ofReal (min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
          ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) := by
      intro h
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hcs : |inner ℝ h ξ| ≤ ‖h‖ * ‖ξ‖ := abs_real_inner_le_norm h ξ
      have hfc : ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ≤ min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) := by
        refine (norm_fourierChar_sub_one_le _).trans (min_le_min_left 2 ?_)
        calc 2 * Real.pi * |inner ℝ h ξ| ≤ 2 * Real.pi * (‖h‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = 2 * Real.pi * ‖h‖ * ‖ξ‖ := by ring
      have hsq : ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 ≤ min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hfc 2
      rw [one_div, div_eq_inv_mul]
      calc (‖h‖ ^ ((d : ℝ) + 2 * s))⁻¹ *
            (‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 * ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2)
          = (‖h‖ ^ ((d : ℝ) + 2 * s))⁻¹ * ‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
              ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 := by ring
        _ ≤ (‖h‖ ^ ((d : ℝ) + 2 * s))⁻¹ * min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 *
              ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2 := by gcongr
    have hmeas_hξ : AEMeasurable
        (fun p : Euc d × Euc d =>
          ENNReal.ofReal (min 2 (2 * Real.pi * ‖p.1‖ * ‖p.2‖) ^ 2 / ‖p.1‖ ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) p.2‖ ^ 2))
        (volume.prod volume) := by
      have hm1 : AEMeasurable
          (fun p : Euc d × Euc d =>
            ENNReal.ofReal (min 2 (2 * Real.pi * ‖p.1‖ * ‖p.2‖) ^ 2 / ‖p.1‖ ^ ((d : ℝ) + 2 * s)))
          (volume.prod volume) := (by fun_prop : Measurable _).aemeasurable
      have hm2 : AEMeasurable
          (fun p : Euc d × Euc d => ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) p.2‖ ^ 2))
          (volume.prod volume) :=
        (((Lp.aestronglyMeasurable (𝓕 f : Lp ℂ 2 volume)).norm.pow 2).aemeasurable.comp_snd).ennreal_ofReal
      exact hm1.mul hm2
    calc ∫⁻ h : Euc d, ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
          ∫⁻ ξ : Euc d, ENNReal.ofReal (‖(Real.fourierChar (inner ℝ h ξ) : ℂ) - 1‖ ^ 2 *
            ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2)
        ≤ ∫⁻ h : Euc d, ∫⁻ ξ : Euc d,
          ENNReal.ofReal (min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) :=
          lintegral_mono hpt_bd
      _ = ∫⁻ ξ : Euc d, ∫⁻ h : Euc d,
          ENNReal.ofReal (min 2 (2 * Real.pi * ‖h‖ * ‖ξ‖) ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_hξ
      _ = slobodeckijKernelConst d s *
          ∫⁻ ξ : Euc d, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) := by
          rw [← lintegral_const_mul' _ _ (slobodeckijKernelConst_lt_top hd hs0 hs1).ne]
          refine lintegral_congr fun ξ => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, slobodeckij_kernel_scaling hs0 ξ,
            mul_assoc (slobodeckijKernelConst d s), ← ENNReal.ofReal_mul (by positivity)]
  have hspec := finite_sum_spectral_fourier_bound hΩ hs0 hs1 Φ lam hlam_pos heig F c
  have hrescale :
      ∫⁻ ξ : Euc d, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) =
      ENNReal.ofReal (((2 * Real.pi) ^ (2 * s))⁻¹) *
        ∫⁻ ξ : Euc d, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) *
          ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ)]
    have hne : (2 * Real.pi) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hne]
  calc ∫⁻ p : Euc d × Euc d,
        ENNReal.ofReal ((|v p.1 - v p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2) ∂(μΩ.prod μΩ)
      ≤ slobodeckijKernelConst d s *
          ∫⁻ ξ : Euc d, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) :=
        (hdom.trans_eq hcov).trans hplanch
    _ = slobodeckijKernelConst d s * ENNReal.ofReal (((2 * Real.pi) ^ (2 * s))⁻¹) *
          ∫⁻ ξ : Euc d, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s) *
            ‖((𝓕 f : Lp ℂ 2 volume) : Euc d → ℂ) ξ‖ ^ 2) := by
        rw [hrescale, mul_assoc]
    _ ≤ slobodeckijKernelConst d s * ENNReal.ofReal (((2 * Real.pi) ^ (2 * s))⁻¹) *
          ENNReal.ofReal (∑ k ∈ F, (lam k) ^ s * (c k) ^ 2) :=
        mul_le_mul_of_nonneg_left hspec zero_le

lemma hilbertBasis_parseval_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : HilbertBasis ℕ ℝ H) (u : H) :
    HasSum (fun k => (Φ.repr u k) ^ 2) (‖u‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _)]
  have hnorm_sum : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (Φ.repr u k) ^ 2 = ‖∑ k ∈ Finset.range N, Φ.repr u k • Φ k‖ ^ 2 := by
    intro N
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ Finset.range N,
        inner ℝ (Φ.repr u k • Φ k) (Φ.repr u j • Φ j) = if k = j then (Φ.repr u k) ^ 2 else 0 := by
      intro j _
      rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      by_cases hkj : k = j
      · subst hkj
        simp [Φ.orthonormal.1 k, sq]
      · rw [Φ.orthonormal.2 hkj]; simp [hkj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range N) k (fun _ => (Φ.repr u k) ^ 2),
      if_pos hk]
  simp_rw [hnorm_sum]
  exact (((Φ.hasSum_repr u).tendsto_sum_nat).norm).pow 2

theorem main_proof :
    ∀ (d : ℕ) (_ : 0 < d)
      (Ω : Set (Euc d))
      (_ : IsOpen Ω) (_ : Bornology.IsBounded Ω) (_ : IsConnected Ω)
      (s : ℝ) (_ : 0 < s) (_ : s < 1)
      (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)))
      (lam : ℕ → ℝ)
      (_ : ∀ k, 0 < lam k)
      (_ : ∀ k, IsDirichletEigenfunction Ω (Φ k) (lam k)),
      ∃ C : ℝ, 0 < C ∧
        ∀ u : Lp ℝ 2 (volume.restrict Ω),
          Summable (fun k => (lam k) ^ s * (Φ.repr u k) ^ 2) →
            MemLp
              (fun p : Euc d × Euc d =>
                |u p.1 - u p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s))
              2 ((volume.restrict Ω).prod (volume.restrict Ω)) ∧
            ‖u‖ ^ 2 +
              ∫ p, (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2
                ∂((volume.restrict Ω).prod (volume.restrict Ω)) ≤
              C * ∑' k, (lam k) ^ s * (Φ.repr u k) ^ 2 := by
  intro d hd Ω hΩ_open hΩ_bdd _hΩ_conn s hs0 hs1 Φ lam hlam_pos heig
  obtain ⟨c₀, hc₀_pos, hpoinc⟩ := poincare_eigenvalue_lower_bound hd hΩ_open hΩ_bdd
  have hlam_ge : ∀ k, c₀ ≤ lam k := fun k => hpoinc (Φ k) (lam k) (Φ.orthonormal.1 k) (heig k)
  set K_enn : ℝ≥0∞ := slobodeckijKernelConst d s * ENNReal.ofReal (((2 * Real.pi) ^ (2 * s))⁻¹)
  have hK_lt : K_enn < ⊤ :=
    ENNReal.mul_lt_top (slobodeckijKernelConst_lt_top hd hs0 hs1) ENNReal.ofReal_lt_top
  set K : ℝ := K_enn.toReal
  have hK_eq : ENNReal.ofReal K = K_enn := ENNReal.ofReal_toReal hK_lt.ne
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨c₀ ^ (-s) + K + 1, by positivity, fun u hsumm => ?_⟩
  have hL2_bound : ‖u‖ ^ 2 ≤ c₀ ^ (-s) * ∑' k, (lam k) ^ s * (Φ.repr u k) ^ 2 := by
    have hparseval : HasSum (fun k => (Φ.repr u k) ^ 2) (‖u‖ ^ 2) :=
      hilbertBasis_parseval_sq Φ u
    rw [← hparseval.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) hparseval.summable (hsumm.mul_left _)
    have hpow_le : c₀ ^ s ≤ (lam k) ^ s := Real.rpow_le_rpow hc₀_pos.le (hlam_ge k) hs0.le
    have hinv : 1 ≤ c₀ ^ (-s) * (lam k) ^ s := by
      rw [Real.rpow_neg hc₀_pos.le]
      have hpos : 0 < c₀ ^ s := Real.rpow_pos_of_pos hc₀_pos s
      calc (1 : ℝ) = (c₀ ^ s)⁻¹ * c₀ ^ s := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ (c₀ ^ s)⁻¹ * (lam k) ^ s := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc (Φ.repr u k) ^ 2 = 1 * (Φ.repr u k) ^ 2 := (one_mul _).symm
      _ ≤ (c₀ ^ (-s) * (lam k) ^ s) * (Φ.repr u k) ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = c₀ ^ (-s) * ((lam k) ^ s * (Φ.repr u k) ^ 2) := by ring
  let μΩ : Measure (Euc d) := volume.restrict Ω
  let μ2 : Measure (Euc d × Euc d) := μΩ.prod μΩ
  let vN : ℕ → Lp ℝ 2 μΩ := fun N => ∑ k ∈ Finset.range N, Φ.repr u k • Φ k
  have hvN_tendsto : Tendsto vN atTop (nhds u) := (Φ.hasSum_repr u).tendsto_sum_nat
  have htm : TendstoInMeasure μΩ (fun N => (vN N : Euc d → ℝ)) atTop (u : Euc d → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun N => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h0 : Tendsto (fun N => ENNReal.ofReal ‖vN N - u‖) atTop (nhds 0) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.1 hvN_tendsto)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    refine h0.congr fun N => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ns, _hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
  set g : Euc d × Euc d → ℝ := fun p => |u p.1 - u p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)
  let gN : ℕ → Euc d × Euc d → ℝ := fun j p =>
    |vN (ns j) p.1 - vN (ns j) p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)
  have hg_aemeas : AEStronglyMeasurable g μ2 := by
    have hu1 : AEStronglyMeasurable (fun p : Euc d × Euc d => (u : Euc d → ℝ) p.1) μ2 :=
      (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hu2 : AEStronglyMeasurable (fun p : Euc d × Euc d => (u : Euc d → ℝ) p.2) μ2 :=
      (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hden : Measurable (fun p : Euc d × Euc d => ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) := by fun_prop
    exact ((continuous_abs.comp_aestronglyMeasurable (hu1.sub hu2)).aemeasurable.div
      hden.aemeasurable).aestronglyMeasurable
  have hgN_aemeas : ∀ j, AEMeasurable (fun p => ENNReal.ofReal ((gN j p) ^ 2)) μ2 := by
    intro j
    have hv1 : AEStronglyMeasurable (fun p : Euc d × Euc d => (vN (ns j) : Euc d → ℝ) p.1) μ2 :=
      (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hv2 : AEStronglyMeasurable (fun p : Euc d × Euc d => (vN (ns j) : Euc d → ℝ) p.2) μ2 :=
      (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hden : Measurable (fun p : Euc d × Euc d => ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) := by fun_prop
    exact ((((continuous_abs.comp_aestronglyMeasurable (hv1.sub hv2)).aemeasurable.div
      hden.aemeasurable).pow_const 2)).ennreal_ofReal
  have hgN_tendsto_ae : ∀ᵐ p ∂μ2, Tendsto (fun j => ENNReal.ofReal ((gN j p) ^ 2)) atTop
      (nhds (ENNReal.ofReal ((g p) ^ 2))) := by
    have hf1 : ∀ᵐ p : Euc d × Euc d ∂μ2, Tendsto (fun j => (vN (ns j) : Euc d → ℝ) p.1) atTop (nhds ((u : Euc d → ℝ) p.1)) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hns_ae
    have hf2 : ∀ᵐ p : Euc d × Euc d ∂μ2, Tendsto (fun j => (vN (ns j) : Euc d → ℝ) p.2) atTop (nhds ((u : Euc d → ℝ) p.2)) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hns_ae
    filter_upwards [hf1, hf2] with p h1 h2
    have hsub := ((h1.sub h2).abs.div_const (‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s))).pow 2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  set S : ℝ := ∑' k, (lam k) ^ s * (Φ.repr u k) ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => by have := hlam_pos k; positivity
  have hfatou : ∫⁻ p, ENNReal.ofReal ((g p) ^ 2) ∂μ2 ≤ K_enn * ENNReal.ofReal S := by
    have hliminf_eq : (fun p => ENNReal.ofReal ((g p) ^ 2)) =ᵐ[μ2]
        fun p => Filter.liminf (fun j => ENNReal.ofReal ((gN j p) ^ 2)) atTop := by
      filter_upwards [hgN_tendsto_ae] with p hp
      exact hp.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_eq]
    calc ∫⁻ p, Filter.liminf (fun j => ENNReal.ofReal ((gN j p) ^ 2)) atTop ∂μ2
        ≤ Filter.liminf (fun j => ∫⁻ p, ENNReal.ofReal ((gN j p) ^ 2) ∂μ2) atTop :=
          lintegral_liminf_le' hgN_aemeas
      _ ≤ Filter.liminf (fun _ : ℕ => K_enn * ENNReal.ofReal S) atTop := by
          refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun j => ?_)
          have hbd := finite_sum_slobodeckij_lintegral_bound hd hΩ_open hs0 hs1 Φ lam hlam_pos heig
            (Finset.range (ns j)) (fun k => Φ.repr u k)
          refine hbd.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le)
          exact hsumm.sum_le_tsum (Finset.range (ns j)) (fun k _ => by have := hlam_pos k; positivity)
      _ = K_enn * ENNReal.ofReal S := Filter.liminf_const _
  have hlt_top : ∫⁻ p, ENNReal.ofReal ((g p) ^ 2) ∂μ2 < ⊤ :=
    lt_of_le_of_lt hfatou (ENNReal.mul_lt_top hK_lt ENNReal.ofReal_lt_top)
  have hint_sq : Integrable (fun p => (g p) ^ 2) μ2 := by
    refine ⟨(hg_aemeas.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact hlt_top
  have hmemLp : MemLp g 2 μ2 := (memLp_two_iff_integrable_sq hg_aemeas).2 hint_sq
  have hslob_bound : ∫ p, (g p) ^ 2 ∂μ2 ≤ K * S := by
    have h1 : ENNReal.ofReal (∫ p, (g p) ^ 2 ∂μ2) ≤ ENNReal.ofReal (K * S) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.ofReal_mul hK_nn, hK_eq]
      exact hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_nn hS_nn)).1 h1
  refine ⟨hmemLp, ?_⟩
  nlinarith [hL2_bound, hslob_bound, hS_nn]

end OMA.P_mo_267722

/-! ### Main Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_267722.main := OMA.P_mo_267722.main_proof
