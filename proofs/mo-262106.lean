import OMAStatements.S_mo_262106

open Filter MeasureTheory InnerProductSpace
open MeasureTheory.JordanDecomposition
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate ENNReal ContDiff

namespace OMA.S_mo_262106

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem coeff_sq (z : ℂ) (n : ℕ) :
    ‖coeff z n‖ ^ 2 = Real.exp (-‖z‖ ^ 2) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  have hs : 0 ≤ (n.factorial : ℝ) := by positivity
  unfold coeff
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, mul_pow, Real.sq_sqrt hs]
  have hex : Real.exp (-‖z‖ ^ 2 / 2) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hex, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  ring

private theorem coeff_sq_sum (z : ℂ) : HasSum (fun n => ‖coeff z n‖ ^ 2) 1 := by
  have h : HasSum (fun n : ℕ => (‖z‖ ^ 2) ^ n / (n.factorial : ℝ))
      (Real.exp (‖z‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2)
  have hval : Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp_rw [coeff_sq]
  rw [← hval]
  exact h.mul_left _

private def coeffLp (z : ℂ) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨coeff z, memℓp_gen (by simpa [Real.rpow_natCast] using (coeff_sq_sum z).summable)⟩

private theorem coherent_eq (b : HilbertBasis ℕ ℂ H) (z : ℂ) :
    coherent b z = b.repr.symm (coeffLp z) :=
  (b.hasSum_repr_symm (coeffLp z)).tsum_eq

private theorem coherent_coords (b : HilbertBasis ℕ ℂ H) (z : ℂ) (n : ℕ) :
    ⟪b n, coherent b z⟫_ℂ = coeff z n := by
  rw [← b.repr_apply_apply, coherent_eq, b.repr.apply_symm_apply]
  rfl

private theorem coherent_hasSum (b : HilbertBasis ℕ ℂ H) (z : ℂ) :
    HasSum (fun n => coeff z n • b n) (coherent b z) :=
  coherent_eq b z ▸ b.hasSum_repr_symm (coeffLp z)

private theorem parseval_sq (b : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have e (i : ℕ) : (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm x (b i), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [Complex.reCLM_apply, hx, Function.comp_apply, e] using
    (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM

private theorem coherent_norm (b : HilbertBasis ℕ ℂ H) (z : ℂ) :
    ‖coherent b z‖ = 1 := by
  have h : HasSum (fun n => ‖coeff z n‖ ^ 2) (‖coherent b z‖ ^ 2) := by
    simpa only [coherent_coords] using parseval_sq b (coherent b z)
  nlinarith [h.unique (coeff_sq_sum z), norm_nonneg (coherent b z)]

private theorem coherent_measurable (b : HilbertBasis ℕ ℂ H) :
    StronglyMeasurable (coherent b) := by
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun N : ℕ => fun z => ∑ n ∈ Finset.range N, coeff z n • b n) ?_ ?_
  · intro N
    apply Continuous.stronglyMeasurable
    unfold coeff
    fun_prop
  · rw [tendsto_pi_nhds]
    exact fun z => (coherent_hasSum b z).tendsto_sum_nat

variable [CompleteSpace H]

private theorem kernel_integrable (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] : Integrable (kernel b) μ := by
  have hcont : Continuous (fun x : H => rankOne ℂ x x) :=
    ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      (innerSL ℂ (E := H)).continuous).clm_apply continuous_id
  have hm := hcont.comp_stronglyMeasurable (coherent_measurable b)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  simp [kernel, coherent_norm]

private def probe (x y : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)

private theorem probe_average (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] (x y : H) :
    ⟪x, average b μ y⟫_ℂ = ∫ z, ⟪x, kernel b z y⟫_ℂ ∂μ := by
  exact ((probe x y).integral_comp_comm (kernel_integrable b μ)).symm

omit [CompleteSpace H] in
private theorem rankOne_diagonal (v x : H) :
    (⟪x, rankOne ℂ v v x⟫_ℂ).re = ‖⟪x, v⟫_ℂ‖ ^ 2 := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm v x, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem average_diagonal (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] (x : H) :
    (⟪x, average b μ x⟫_ℂ).re = ∫ z, ‖⟪x, coherent b z⟫_ℂ‖ ^ 2 ∂μ := by
  rw [probe_average]
  change (∫ z, probe x x (kernel b z) ∂μ).re = _
  have h : (∫ z, (probe x x (kernel b z)).re ∂μ) =
      (∫ z, probe x x (kernel b z) ∂μ).re :=
    Complex.reCLM.integral_comp_comm ((probe x x).integrable_comp (kernel_integrable b μ))
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun z => rankOne_diagonal (coherent b z) x)

private theorem average_positive (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] : (average b μ).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro x y
    change ⟪average b μ x, y⟫_ℂ = ⟪x, average b μ y⟫_ℂ
    calc
      ⟪average b μ x, y⟫_ℂ = conj ⟪y, average b μ x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = ∫ z, conj ⟪y, kernel b z x⟫_ℂ ∂μ := by rw [probe_average, integral_conj]
      _ = ∫ z, ⟪x, kernel b z y⟫_ℂ ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => (inner_conj_symm (kernel b z x) y).trans
          ((isPositive_rankOne_self (coherent b z)).1 x y)
      _ = _ := (probe_average b μ x y).symm
  · intro x
    change 0 ≤ (⟪average b μ x, x⟫_ℂ).re
    rw [← inner_conj_symm (average b μ x) x, Complex.conj_re, average_diagonal]
    exact integral_nonneg fun _ => sq_nonneg _

private theorem average_trace (b c : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] :
    HasSum (fun n => (⟪c n, average b μ (c n)⟫_ℂ).re) (μ.real Set.univ) := by
  simp_rw [average_diagonal]
  let F := fun (n : ℕ) (z : ℂ) => ‖⟪c n, coherent b z⟫_ℂ‖ ^ 2
  have hp (z : ℂ) : HasSum (fun n => F n z) 1 := by
    simpa [F, coherent_norm] using parseval_sq c (coherent b z)
  have hi : Integrable (fun z => ∑' n, F n z) μ := by
    simp_rw [(hp _).tsum_eq]
    exact integrable_const _
  simpa only [integral_const, smul_eq_mul, mul_one] using
    (hasSum_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (1 : ℝ))
      F (fun n => by
        apply StronglyMeasurable.aestronglyMeasurable
        exact (show Continuous (fun x : H => ‖⟪c n, x⟫_ℂ‖ ^ 2) by fun_prop)
          |>.comp_stronglyMeasurable (coherent_measurable b))
      (fun n => ae_of_all _ fun z => Real.norm_of_nonneg (sq_nonneg _) |>.le)
      (ae_of_all _ fun z => (hp z).summable) hi (ae_of_all _ hp))

private theorem signed_diagonal (b : HilbertBasis ℕ ℂ H) (P : SignedMeasure ℂ) (x : H) :
    (⟪x, signedAverage b P x⟫_ℂ).re =
      signedMoment P (fun z => ‖⟪coherent b z, x⟫_ℂ‖ ^ 2) := by
  simp only [signedAverage, sub_apply, inner_sub_right, Complex.sub_re,
    average_diagonal, signedMoment, norm_inner_symm x]

private theorem moments_iff (b : HilbertBasis ℕ ℂ H) (P : SignedMeasure ℂ)
    (hs : IsSelfAdjoint (signedAverage b P)) :
    (signedAverage b P).IsPositive ↔ NonnegativeMoments P := by
  have hpoly (N : ℕ) (a : ℕ → ℂ) (z : ℂ) :
      ⟪coherent b z, ∑ n ∈ Finset.range N, a n • b n⟫_ℂ =
        ∑ n ∈ Finset.range N, conj (coeff z n) * a n := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, ← inner_conj_symm (coherent b z) (b n), coherent_coords, mul_comm]
  have htest (N : ℕ) (a : ℕ → ℂ) :
      (⟪∑ n ∈ Finset.range N, a n • b n,
        signedAverage b P (∑ n ∈ Finset.range N, a n • b n)⟫_ℂ).re =
        signedMoment P (fun z => ‖∑ n ∈ Finset.range N, conj (coeff z n) * a n‖ ^ 2) := by
    simp only [signed_diagonal, hpoly]
  constructor
  · intro h N a
    rw [← htest]
    exact h.re_inner_nonneg_right _
  · intro h
    refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs), fun x => ?_⟩
    change 0 ≤ (⟪signedAverage b P x, x⟫_ℂ).re
    rw [← inner_conj_symm (signedAverage b P x) x, Complex.conj_re]
    let f := fun y : H => (⟪y, signedAverage b P y⟫_ℂ).re
    have hf : Continuous f := by
      dsimp [f]
      fun_prop
    have ht := (hf.tendsto x).comp ((b.hasSum_repr x).tendsto_sum_nat)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun N => by
      change 0 ≤ (⟪_, signedAverage b P _⟫_ℂ).re
      rw [htest]
      exact h N (fun n => b.repr x n)

private theorem signed_selfAdjoint (b : HilbertBasis ℕ ℂ H) (P : SignedMeasure ℂ) :
    IsSelfAdjoint (signedAverage b P) :=
  (average_positive b P.toJordanDecomposition.posPart).isSelfAdjoint.sub
    (average_positive b P.toJordanDecomposition.negPart).isSelfAdjoint

private theorem atomic_example (b : HilbertBasis ℕ ℂ H) :
    ∃ P : SignedMeasure ℂ, P Set.univ = 1 ∧
      (∀ᵐ z ∂P.totalVariation, z = 0 ∨ z = 1) ∧ ¬ (signedAverage b P).IsPositive := by
  let : IsFiniteMeasure ((2 : ℝ≥0∞) • Measure.dirac (1 : ℂ)) := ⟨by simp⟩
  let J : JordanDecomposition ℂ :=
    { posPart := (2 : ℝ≥0∞) • Measure.dirac 1
      negPart := Measure.dirac 0
      mutuallySingular := ⟨{0}, MeasurableSet.singleton _, by simp, by simp⟩ }
  refine ⟨J.toSignedMeasure, ?_, ?_, ?_⟩
  · rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ MeasurableSet.univ,
      toJordanDecomposition_toSignedMeasure]
    norm_num [J, measureReal_def]
  · rw [SignedMeasure.totalVariation, toJordanDecomposition_toSignedMeasure, ae_add_measure_iff]
    change (∀ᵐ z ∂(2 : ℝ≥0∞) • Measure.dirac (1 : ℂ), z = 0 ∨ z = 1) ∧
      (∀ᵐ z ∂Measure.dirac (0 : ℂ), z = 0 ∨ z = 1)
    constructor
    · apply Measure.smul_absolutelyContinuous.ae_le
      simp [ae_dirac_eq]
    · simp [ae_dirac_eq]
  · intro h
    have hx := h.re_inner_nonneg_right (b 0 - b 1)
    change 0 ≤ (⟪b 0 - b 1, signedAverage b J.toSignedMeasure (b 0 - b 1)⟫_ℂ).re at hx
    rw [signed_diagonal, signedMoment, toJordanDecomposition_toSignedMeasure] at hx
    simp only [J, integral_smul_measure, integral_dirac, inner_sub_right,
      ← inner_conj_symm (coherent b _) (b 0), ← inner_conj_symm (coherent b _) (b 1),
      coherent_coords] at hx
    norm_num [coeff] at hx

private theorem matrix_average (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] (m n : ℕ) :
    ⟪b m, average b μ (b n)⟫_ℂ = ∫ z, matrixKernel m n z ∂μ := by
  rw [probe_average]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change ⟪b m, kernel b z (b n)⟫_ℂ = matrixKernel m n z
    rw [kernel, rankOne_apply, inner_smul_right, ← inner_conj_symm (coherent b z) (b n),
      coherent_coords, coherent_coords, mul_comm, matrixKernel]

private def rotate (u : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  { DistribMulAction.toLinearEquiv ℝ ℂ u with
    norm_map' z := show ‖(u : ℂ) * z‖ = ‖z‖ by rw [norm_mul, Circle.norm_coe, one_mul] }

private theorem average_offdiag (b : HilbertBasis ℕ ℂ H) (μ : Measure ℂ)
    [IsFiniteMeasure μ] (hrot : ∀ u : Circle, MeasurePreserving (rotate u) μ μ)
    {m n : ℕ} (hmn : m ≠ n) : ⟪b m, average b μ (b n)⟫_ℂ = 0 := by
  let k : ℤ := (m : ℤ) - n
  have hk : k ≠ 0 := by dsimp [k]; omega
  let θ := Real.pi / (k : ℝ)
  let u := Circle.exp θ
  have hu : u ^ k ≠ 1 := by
    change Circle.exp θ ^ k ≠ 1
    rw [← Circle.exp_intCast_mul, show (k : ℝ) * θ = Real.pi by
      dsimp [θ]
      field_simp]
    exact Circle.exp_pi_ne_one
  have hchar : (u : ℂ) ^ m * conj ((u : ℂ) ^ n) = ((u ^ k : Circle) : ℂ) := by
    have hconj : conj (u : ℂ) = (u : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    simp [k, zpow_sub, hconj]
  have hcoeff (i : ℕ) (z : ℂ) :
      coeff (rotate u z) i = (u : ℂ) ^ i * coeff z i := by
    unfold coeff
    rw [(rotate u).norm_map]
    change _ * ((u : ℂ) * z) ^ i / _ = _
    rw [mul_pow]
    ring
  have hm (z : ℂ) : matrixKernel m n (rotate u z) =
      ((u ^ k : Circle) : ℂ) * matrixKernel m n z := by
    unfold matrixKernel
    rw [hcoeff, hcoeff, map_mul, ← hchar]
    ring
  rw [matrix_average]
  have he :=
    (hrot u).integral_comp (rotate u).toHomeomorph.measurableEmbedding (matrixKernel m n)
  simp_rw [hm, integral_const_mul] at he
  have hne : ((u ^ k : Circle) : ℂ) ≠ 1 := fun eq => hu (Subtype.ext eq)
  exact (mul_eq_zero.mp (show (((u ^ k : Circle) : ℂ) - 1) *
    (∫ z, matrixKernel m n z ∂μ) = 0 by rw [sub_mul, one_mul, he, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)

private theorem positive_of_diagonal (b : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
    (hs : IsSelfAdjoint T) (hoff : ∀ i j : ℕ, i ≠ j → ⟪b i, T (b j)⟫_ℂ = 0)
    (hdiag : ∀ i : ℕ, 0 ≤ (⟪b i, T (b i)⟫_ℂ).re) : T.IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs, fun x => ?_⟩
  change 0 ≤ (⟪T x, x⟫_ℂ).re
  rw [← inner_conj_symm (T x) x, Complex.conj_re]
  let f := fun y : H => (⟪y, T y⟫_ℂ).re
  have hf : Continuous f := by dsimp [f]; fun_prop
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((hf.tendsto x).comp (b.hasSum_repr x).tendsto_sum_nat) fun N => ?_
  let a := fun i => b.repr x i
  let v := ∑ i ∈ Finset.range N, a i • b i
  change 0 ≤ (⟪v, T v⟫_ℂ).re
  have hproj (n : ℕ) (hn : n ∈ Finset.range N) :
      ⟪v, T (b n)⟫_ℂ = conj (a n) * ⟪b n, T (b n)⟫_ℂ := by
    simp only [v, sum_inner, inner_smul_left]
    rw [Finset.sum_eq_single_of_mem n hn]
    exact fun j _ hj => by rw [hoff j n hj, mul_zero]
  have hsum : (⟪v, T v⟫_ℂ).re =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * (⟪b n, T (b n)⟫_ℂ).re := by
    have hv : T v = ∑ n ∈ Finset.range N, a n • T (b n) := by simp [v]
    rw [hv, inner_sum, Complex.re_sum]
    simp only [inner_smul_right]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hproj n hn, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hdiag i)

private theorem spread_example (b : HilbertBasis ℕ ℂ H) :
    ∃ P : SignedMeasure ℂ, P Set.univ = 1 ∧ P.totalVariation ≪ (volume : Measure ℂ) ∧
      (∃ s : Set ℂ, MeasurableSet s ∧ P s < 0) ∧ (signedAverage b P).IsPositive := by
  let A : Set ℂ := {z | ‖z‖ < 1 / 4}
  let B : Set ℂ := {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1 / 2}
  have ha : IsOpen A := isOpen_lt continuous_norm continuous_const
  have hb : IsOpen B := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have ha0 : volume A ≠ 0 := (ha.measure_pos volume ⟨0, by norm_num [A]⟩).ne'
  have hb0 : volume B ≠ 0 := (hb.measure_pos volume
    ⟨(3 / 8 : ℝ), by norm_num [B]⟩).ne'
  have hAb : A ⊆ Metric.ball 0 1 := fun z hz => by
    change ‖z‖ < 1 / 4 at hz
    simpa [Metric.mem_ball, dist_zero_right] using hz.trans (by norm_num : (1 / 4 : ℝ) < 1)
  have hBb : B ⊆ Metric.ball 0 1 := fun z hz => by
    change 1 / 4 < ‖z‖ ∧ ‖z‖ < 1 / 2 at hz
    simpa [Metric.mem_ball, dist_zero_right] using hz.2.trans (by norm_num : (1 / 2 : ℝ) < 1)
  have hat : volume A ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hAb)
  have hbt : volume B ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hBb)
  let μ (S : Set ℂ) : Measure ℂ := (volume S)⁻¹ • volume.restrict S
  have hprob (S : Set ℂ) (h0 : volume S ≠ 0) (ht : volume S ≠ ⊤) :
      IsProbabilityMeasure (μ S) := ⟨by simp [μ, ENNReal.inv_mul_cancel h0 ht]⟩
  let := hprob A ha0 hat
  let := hprob B hb0 hbt
  let : IsFiniteMeasure ((2 : ℝ≥0∞) • μ B) := ⟨by simp⟩
  have hrot (S : Set ℂ) (hr : ∀ u : Circle, rotate u ⁻¹' S = S)
      (u : Circle) : MeasurePreserving (rotate u) (μ S) (μ S) := by
    let e := rotate u
    refine ⟨e.continuous.measurable, ?_⟩
    change (μ S).map e = μ S
    dsimp only [μ]
    have hm : ((volume : Measure ℂ).map e).restrict S =
        (volume.restrict ((e : ℂ → ℂ) ⁻¹' S)).map e :=
      e.toHomeomorph.measurableEmbedding.restrict_map _ _
    rw [e.measurePreserving.map_eq, show (e : ℂ → ℂ) ⁻¹' S = S from hr u] at hm
    rw [Measure.map_smul, ← hm]
  have hrotA := hrot A (fun u => Set.ext fun z => by
    change ‖rotate u z‖ < 1 / 4 ↔ ‖z‖ < 1 / 4
    rw [(rotate u).norm_map])
  have hrotB := hrot B (fun u => Set.ext fun z => by
    change (1 / 4 < ‖rotate u z‖ ∧ ‖rotate u z‖ < 1 / 2) ↔ (1 / 4 < ‖z‖ ∧ ‖z‖ < 1 / 2)
    rw [(rotate u).norm_map])
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => lt_asymm ha hb.1
  have hnullA : μ B A = 0 := by
    simp [μ, Measure.restrict_apply ha.measurableSet, hdisj.inter_eq]
  have hnullAc : μ A Aᶜ = 0 := by
    simp [μ, Measure.restrict_apply ha.measurableSet.compl]
  let J : JordanDecomposition ℂ :=
    { posPart := (2 : ℝ≥0∞) • μ B
      negPart := μ A
      mutuallySingular := ⟨A, ha.measurableSet, by simp [hnullA], hnullAc⟩ }
  let P := J.toSignedMeasure
  have hj : P.toJordanDecomposition = J := toJordanDecomposition_toSignedMeasure J
  refine ⟨P, ?_, ?_, ⟨A, ha.measurableSet, ?_⟩, ?_⟩
  · rw [P.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, hj]
    norm_num [J, measureReal_def]
  · have hac (S : Set ℂ) : μ S ≪ volume :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    rw [SignedMeasure.totalVariation, hj]
    exact ((hac B).smul_left _).add_left (hac A)
  · have hA : μ A A = 1 := by
      simp [μ, Measure.restrict_apply_self, ENNReal.inv_mul_cancel ha0 hat]
    rw [P.apply_eq_posPart_real_sub_negPart_real ha.measurableSet, hj]
    norm_num [J, measureReal_def, hnullA, hA]
  · refine positive_of_diagonal b _ (signed_selfAdjoint b P) (fun i j hij => ?_) (fun n => ?_)
    · simp only [signedAverage, hj, J, sub_apply, inner_sub_right]
      have hrot2 (u : Circle) : MeasurePreserving (rotate u)
          ((2 : ℝ≥0∞) • μ B) ((2 : ℝ≥0∞) • μ B) := by
        exact ⟨(hrotB u).measurable, by rw [Measure.map_smul, (hrotB u).map_eq]⟩
      rw [average_offdiag b _ hrot2 hij, average_offdiag b _ hrotA hij, sub_self]
    · rw [signed_diagonal, signedMoment, hj]
      simp only [J, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
      simp_rw [norm_inner_symm (coherent b _), coherent_coords, coeff_sq]
      let c : ℝ := ((1 / 4 : ℝ) ^ 2) ^ n / (n.factorial : ℝ)
      have hc : 0 ≤ c := by positivity
      let f := fun z : ℂ => Real.exp (-‖z‖ ^ 2) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ))
      have hi (S : Set ℂ) [IsFiniteMeasure (μ S)] : Integrable f (μ S) := by
        have he : f = fun z => ‖coeff z n‖ ^ 2 := funext fun z => (coeff_sq z n).symm
        rw [he]
        refine Integrable.of_bound (by unfold coeff; fun_prop) 1 (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_hasSum (coeff_sq_sum z) n fun i _ => sq_nonneg _
      have hmem (S : Set ℂ) (hm : MeasurableSet S) : ∀ᵐ z ∂μ S, z ∈ S :=
        (Measure.smul_absolutelyContinuous.ae_le) (ae_restrict_mem hm)
      have hlo : c / 2 ≤ ∫ z, f z ∂μ B := by
        have heq : c / 2 = ∫ _ : ℂ, (c / 2) ∂μ B := by simp [measureReal_def]
        rw [heq]
        refine integral_mono_ae (integrable_const _) (hi B) ?_
        filter_upwards [hmem B hb.measurableSet] with z hz
        change 1 / 4 < ‖z‖ ∧ ‖z‖ < 1 / 2 at hz
        have hp : c ≤ (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz.1.le _) _)
            (by positivity)
        have he : (1 / 2 : ℝ) ≤ Real.exp (-‖z‖ ^ 2) := by
          nlinarith [Real.add_one_le_exp (-‖z‖ ^ 2), sq_nonneg (‖z‖ - 1 / 2), norm_nonneg z,
            mul_nonneg (sub_nonneg.mpr hz.2.le) (show 0 ≤ ‖z‖ + 1 / 2 by positivity)]
        change c / 2 ≤ _ * _
        calc
          c / 2 = (1 / 2 : ℝ) * c := by ring
          _ ≤ _ := mul_le_mul he hp hc (Real.exp_nonneg _)
      have hhi : (∫ z, f z ∂μ A) ≤ c := by
        have heq : c = ∫ _ : ℂ, c ∂μ A := by simp [measureReal_def]
        rw [heq]
        refine integral_mono_ae (hi A) (integrable_const _) ?_
        filter_upwards [hmem A ha.measurableSet] with z hz
        change ‖z‖ < 1 / 4 at hz
        have hp : (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) ≤ c :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) _)
            (by positivity)
        change _ * _ ≤ c
        calc
          _ ≤ 1 * c := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) hp
            (by positivity) (by norm_num)
          _ = c := one_mul _
      change 0 ≤ 2 * (∫ z, f z ∂μ B) - ∫ z, f z ∂μ A
      linarith

private theorem distribution_operator (b : HilbertBasis ℕ ℂ H) (D : 𝓢(ℂ, ℂ) →L[ℂ] ℂ)
    (K : ℕ → ℕ → 𝓢(ℂ, ℂ)) (N : ℕ) (w : ℕ → ℝ)
    (h : FiniteDiagonalMoments D K N w) :
    ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧
      (∀ c, PositiveTraceClass c T ∧ trace c T = 1) ∧
      ∀ m n, ⟪b m, T (b n)⟫_ℂ = D (K m n) := by
  classical
  rcases h with ⟨hw, hsum, hentries⟩
  let v := fun i => (Real.sqrt (w i) : ℂ) • b i
  let T := ∑ i ∈ Finset.range N, rankOne ℂ (v i) (v i)
  have hpos : T.IsPositive :=
    ContinuousLinearMap.isPositive_sum _ fun i _ => isPositive_rankOne_self (v i)
  refine ⟨T, hpos.isSelfAdjoint, ?_, ?_⟩
  · intro c
    have hs (i : ℕ) : HasSum (fun n => ‖⟪c n, v i⟫_ℂ‖ ^ 2) (w i) := by
      have hn : ‖v i‖ ^ 2 = w i := by
        simp [v, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _),
          b.orthonormal.norm_eq_one, Real.sq_sqrt (hw i)]
      exact hn ▸ parseval_sq c (v i)
    have ht : HasSum (fun n => (⟪c n, T (c n)⟫_ℂ).re) 1 := by
      rw [← hsum]
      simpa only [T, sum_apply, inner_sum, Complex.re_sum, rankOne_diagonal] using
        (hasSum_sum (s := Finset.range N) fun i _ => hs i)
    exact ⟨⟨hpos, ht.summable⟩, ht.tsum_eq⟩
  · intro m n
    have hb := orthonormal_iff_ite.mp b.orthonormal
    rw [hentries]
    simp only [T, sum_apply, inner_sum, rankOne_apply, inner_smul_right,
      v, inner_smul_left, Complex.conj_ofReal, hb]
    by_cases hmn : m = n
    · subst m
      by_cases hn : n ∈ Finset.range N
      · rw [Finset.sum_eq_single_of_mem n hn]
        · have hh : (Real.sqrt (w n) : ℂ) * (Real.sqrt (w n) : ℂ) = (w n : ℂ) := by
            exact_mod_cast (show Real.sqrt (w n) * Real.sqrt (w n) = w n by
              rw [← pow_two, Real.sq_sqrt (hw n)])
          simp [Finset.mem_range.mp hn, hh]
        · intro j _ hj
          simp [hj, Ne.symm hj]
      · rw [Finset.sum_eq_zero]
        · simp [show ¬ n < N from fun hlt => hn (Finset.mem_range.mpr hlt)]
        · intro j hj
          have hne : j ≠ n := fun e => hn (e ▸ hj)
          simp [hne, Ne.symm hne]
    · apply Eq.trans (Finset.sum_eq_zero fun j _ => ?_) (by simp [hmn])
      by_cases h : j = n
      · subst j
        simp [hmn]
      · simp [h]

private theorem localized_operator (b : HilbertBasis ℕ ℂ H) (D : 𝓢(ℂ, ℂ) →L[ℂ] ℂ)
    (U : Set ℂ) (χ : ℂ → ℂ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (N : ℕ) (w : ℕ → ℝ) (hχ : ∀ z ∈ U, χ z = 1)
    (hloc : ∀ f : 𝓢(ℂ, ℂ), (∀ z ∈ U, f z = 0) → D f = 0)
    (h : FiniteDiagonalMoments D (cutoffKernel χ hc hs) N w) :
    ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧
      (∀ c, PositiveTraceClass c T ∧ trace c T = 1) ∧
      ∀ (χ' : ℂ → ℂ) (hc' : HasCompactSupport χ') (hs' : ContDiff ℝ ∞ χ'),
        (∀ z ∈ U, χ' z = 1) →
        ∀ m n, ⟪b m, T (b n)⟫_ℂ = D (cutoffKernel χ' hc' hs' m n) := by
  obtain ⟨T, hT, htr, hmat⟩ := distribution_operator b D _ N w h
  refine ⟨T, hT, htr, fun χ' hc' hs' hχ' m n => ?_⟩
  rw [hmat, ← sub_eq_zero, ← map_sub]
  apply hloc
  intro z hz
  change χ z * matrixKernel m n z - χ' z * matrixKernel m n z = 0
  rw [hχ z hz, hχ' z hz, sub_self]

theorem result : type_of% @main := by
  intro H _ _ _
  refine ⟨?_, fun b => ⟨atomic_example b, spread_example b⟩, localized_operator⟩
  intro b P
  let p := P.toJordanDecomposition.posPart
  let q := P.toJordanDecomposition.negPart
  have hs := signed_selfAdjoint b P
  refine ⟨kernel_integrable b p, kernel_integrable b q, ?_, ?_, hs, ?_, moments_iff b P hs, ?_⟩
  · intro x
    rw [signedAverage, sub_apply]
    change ((∫ z, kernel b z ∂p) x - (∫ z, kernel b z ∂q) x) = _
    rw [ContinuousLinearMap.integral_apply (kernel_integrable b p),
      ContinuousLinearMap.integral_apply (kernel_integrable b q)]
    rfl
  · have hb (μ : Measure ℂ) [IsFiniteMeasure μ] : ‖average b μ‖ ≤ μ.real Set.univ := by
      simpa only [average, one_mul] using
        (norm_integral_le_of_norm_le_const (μ := μ) (f := kernel b) (C := 1)
          (ae_of_all _ fun z => by simp [kernel, coherent_norm]))
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hb p) (hb q))
  · intro c
    have ht := (average_trace b c p).sub (average_trace b c q)
    refine ⟨⟨average b p, average b q,
      ⟨average_positive b p, (average_trace b c p).summable⟩,
      ⟨average_positive b q, (average_trace b c q).summable⟩, rfl⟩, ?_⟩
    rw [P.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
    simpa only [trace, signedAverage, sub_apply, inner_sub_right,
      Complex.sub_re] using ht.tsum_eq
  · intro h
    simpa [signedAverage, h, average] using average_positive b p

end

end OMA.S_mo_262106

theorem OMA.solution : type_of% @OMA.S_mo_262106.main := OMA.S_mo_262106.result
