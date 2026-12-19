import OMAStatements.S_mo_460604

/-!
Independent symmetric variables with summable probabilities of being nonzero
can have constant positive second moments. They satisfy the registered almost
sure eventual bound. On the positive probability event where every variable
vanishes, the ratio is identically zero.
-/

open MeasureTheory Measure ProbabilityTheory Filter
open scoped ENNReal

namespace OMA.RareSpikes

private noncomputable def weight (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 3)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  simp [weight, pos_iff_ne_zero]

private theorem weight_lt_top (n : ℕ) : weight n < ∞ := by
  exact ENNReal.pow_lt_top (by simp [ENNReal.inv_lt_top])

private theorem sum_weights : (∑' n, (weight n + weight n)) = 2⁻¹ := by
  calc
    _ = ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * (2 * (2⁻¹ : ℝ≥0∞) ^ 3) := by
      congr 1
      funext n
      rw [← two_mul, weight, pow_add]
      ac_rfl
    _ = 2 * (2 * (2⁻¹ : ℝ≥0∞) ^ 3) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    _ = 2⁻¹ := by
      have hTwo : (2 : ℝ≥0∞) ≠ ∞ := by simp
      have hHalf : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top hTwo (ENNReal.mul_ne_top hTwo (ENNReal.pow_ne_top hHalf)))
        hHalf).mp
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow]

private theorem weight_pair_le_one (n : ℕ) : weight n + weight n ≤ 1 := by
  calc
    _ ≤ ∑' i, (weight i + weight i) := ENNReal.le_tsum n
    _ ≤ 1 := by rw [sum_weights]; norm_num

private noncomputable def amplitude (n : ℕ) : ℝ :=
  Real.sqrt (weight n).toReal⁻¹

private theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by
  exact Real.sqrt_pos.2 (inv_pos.2 (ENNReal.toReal_pos (weight_pos n).ne' (weight_lt_top n).ne))

private noncomputable def law (n : ℕ) : Measure ℝ :=
  (1 - (weight n + weight n)) • dirac 0 +
    (weight n • dirac (amplitude n) + weight n • dirac (-amplitude n))

private instance (n : ℕ) : IsProbabilityMeasure (law n) where
  measure_univ := by
    simpa [law, Measure.add_apply, Measure.smul_apply] using
      tsub_add_cancel_of_le (weight_pair_le_one n)

private theorem law_integrable (n : ℕ) (f : ℝ → ℝ) : Integrable f (law n) := by
  have h (x : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) : Integrable f (c • dirac x) :=
    (integrable_dirac enorm_lt_top).smul_measure hc
  have hz : 1 - (weight n + weight n) ≠ ∞ :=
    (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  exact (h 0 _ hz).add_measure <|
    (h (amplitude n) _ (weight_lt_top n).ne).add_measure
      (h (-amplitude n) _ (weight_lt_top n).ne)

private theorem law_integral (n : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(law n) =
      (1 - (weight n + weight n)).toReal * f 0 +
        ((weight n).toReal * f (amplitude n) + (weight n).toReal * f (-amplitude n)) := by
  have h := law_integrable n f
  unfold law at h ⊢
  rw [integral_add_measure h.left_of_add_measure h.right_of_add_measure,
    integral_add_measure h.right_of_add_measure.left_of_add_measure
      h.right_of_add_measure.right_of_add_measure]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]

private theorem law_secondMoment (n : ℕ) : ∫ x, x ^ 2 ∂(law n) = 2 := by
  rw [law_integral]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, neg_sq]
  rw [amplitude, Real.sq_sqrt (by positivity)]
  have hp : (weight n).toReal ≠ 0 :=
    (ENNReal.toReal_pos (weight_pos n).ne' (weight_lt_top n).ne).ne'
  rw [mul_inv_cancel₀ hp]
  norm_num

private theorem law_nonzero (n : ℕ) : law n {x | x ≠ 0} = weight n + weight n := by
  have hA : MeasurableSet {x : ℝ | x ≠ 0} := measurableSet_singleton (0 : ℝ) |>.compl
  simp [law, Measure.add_apply, Measure.smul_apply, hA, (amplitude_pos n).ne']

end OMA.RareSpikes

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460604.main) := by
  intro claimed
  open OMA.S_mo_460604 OMA.RareSpikes in
  obtain ⟨Ω, m, μ, X, hX, hLaw, hI, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ => ℝ) law
  have hInt (i : ℕ) : Integrable (X i) μ ∧ ∫ ω, X i ω ∂μ = 0 := by
    constructor
    · exact ((hLaw i).measurePreserving (hX i)).integrable_comp_of_integrable
        (law_integrable i id)
    · rw [(hLaw i).integral_eq, law_integral]
      ring
  have hSq (i : ℕ) : Integrable (fun ω => (X i ω) ^ 2) μ :=
    ((hLaw i).measurePreserving (hX i)).integrable_comp_of_integrable
      (law_integrable i (fun x => x ^ 2))
  have hVar (i : ℕ) : variance (X i) μ = 2 := by
    rw [variance_of_integral_eq_zero (hX i).aemeasurable (hInt i).2]
    exact ((hLaw i).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans
      (law_secondMoment i)
  have hS (n : ℕ) : s2 μ X n = 2 * n := by
    let T := ∑ i ∈ Finset.range n, X i
    have hTS : T = S X n := by ext ω; simp [T, S, Finset.sum_apply]
    have hTm : Measurable (S X n) := by
      unfold S
      fun_prop
    have hTi : ∫ ω, S X n ω ∂μ = 0 := by
      unfold S
      rw [integral_finsetSum _ (fun i _ => (hInt i).1)]
      simp [hInt]
    have hVarSum := IndepFun.variance_sum (μ := μ) (s := Finset.range n)
      (fun i _ => (memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).2 (hSq i))
      (fun _ _ _ _ hij => hI.indepFun hij)
    change variance T μ = _ at hVarSum
    rw [hTS, variance_of_integral_eq_zero hTm.aemeasurable hTi] at hVarSum
    simpa [s2, hVar, mul_comm] using hVarSum
  have hGrow : Tendsto (fun n => s μ X n) atTop atTop := by
    simp only [s, hS]
    exact Real.tendsto_sqrt_atTop.comp <|
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_natCast_atTop_atTop
  let E (n : ℕ) : Set Ω := {ω | X n ω ≠ 0}
  have hMeasure (n : ℕ) : μ (E n) = weight n + weight n := by
    rw [(hLaw n).measure_eq (p := fun x => x ≠ 0) (measurableSet_singleton (0 : ℝ)).compl]
    exact law_nonzero n
  have hSum : (∑' n, μ (E n)) = 2⁻¹ := by simp_rw [hMeasure, sum_weights]
  have hEventually : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |X n ω| ≤ M μ X n := by
    filter_upwards [ae_eventually_notMem (μ := μ) (s := E) (by simp [hSum])] with ω hω
    filter_upwards [hω] with n hn
    have hz : X n ω = 0 := not_ne_iff.mp hn
    rw [hz, abs_zero]
    unfold M s
    positivity
  have hClaim := claimed Ω μ X hX hI hInt hSq hGrow hEventually
  let bad : Set Ω := {ω | limsup (fun n => R X n ω) atTop ≠ 1}
  have hBad : μ bad = 0 := ae_iff.mp hClaim
  have hCover : Set.univ ⊆ (⋃ n, E n) ∪ bad := by
    intro ω _
    by_cases h : ω ∈ ⋃ n, E n
    · exact Or.inl h
    right
    have hz (n : ℕ) : X n ω = 0 := by
      by_contra hn
      exact h (Set.mem_iUnion.mpr ⟨n, hn⟩)
    simp [bad, R, S, hz, limsup_const]
  have hAll : μ Set.univ ≤ 2⁻¹ := calc
    _ ≤ μ ((⋃ n, E n) ∪ bad) := measure_mono hCover
    _ ≤ μ (⋃ n, E n) + μ bad := measure_union_le _ _
    _ ≤ 2⁻¹ := by simpa [hBad, hSum] using (measure_iUnion_le (μ := μ) E)
  rw [measure_univ] at hAll
  norm_num at hAll
