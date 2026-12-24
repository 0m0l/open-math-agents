import OMAStatements.S_mo_463787

open scoped Matrix.Norms.L2Operator
open OMA.S_mo_463787

namespace OMA_mo_463787_Proof

section Helpers

open Filter MeasureTheory Set Topology

private lemma norm_one_matrix_le (r : ℕ) :
    ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix (Fin r) (Fin r) ℂ)
  simp only [Matrix.conjTranspose_one, one_mul] at h
  nlinarith [norm_nonneg (1 : Matrix (Fin r) (Fin r) ℂ)]

/-- Real-linear continuous map for matrix transpose. -/
private noncomputable def transposeCLM (r : ℕ) :
    Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun A B => Matrix.transpose_add A B
      map_smul' := fun c A => by
        ext i j
        simp [Matrix.transpose_apply] }

/-- Real-linear continuous map for matrix conjugate transpose. -/
private noncomputable def conjTransposeCLM (r : ℕ) :
    Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := fun A B => Matrix.conjTranspose_add A B
      map_smul' := fun c A => by
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.conj_ofReal] }

/-- Peano-Baker / Dyson iterates for the linear ODE `U'(t) = -B(t) * U(t)` with `U(0) = 1`. -/
private noncomputable def dysonIter {r : ℕ}
    (B : ℝ → Matrix (Fin r) (Fin r) ℂ) : ℕ → ℝ → Matrix (Fin r) (Fin r) ℂ
  | 0, _ => 1
  | k + 1, t => -(∫ u in (0 : ℝ)..t, B u * dysonIter B k u)

/-- Peano-Baker / Dyson series solution of `U'(t) = -B(t) * U(t)` with `U(0) = 1`. -/
private noncomputable def dysonSol {r : ℕ}
    (B : ℝ → Matrix (Fin r) (Fin r) ℂ) (t : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  ∑' k : ℕ, dysonIter B k t

private lemma dysonIter_zero {r : ℕ} (B : ℝ → Matrix (Fin r) (Fin r) ℂ) (k : ℕ) :
    dysonIter B (k + 1) 0 = 0 := by
  simp [dysonIter]

private lemma dysonIter_continuousOn {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1)) :
    ∀ k : ℕ, ContinuousOn (dysonIter B k) (Icc (0 : ℝ) 1)
  | 0 => continuousOn_const
  | k + 1 => by
    have hprod : ContinuousOn (fun u => B u * dysonIter B k u) (Icc (0 : ℝ) 1) :=
      hB.mul (dysonIter_continuousOn hB k)
    have hint : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, B u * dysonIter B k u) (Icc (0 : ℝ) 1) := by
      intro t ht
      have hInt : IntervalIntegrable (fun u => B u * dysonIter B k u) volume 0 t :=
        (hprod.mono (uIcc_subset_Icc (by simp) ht)).intervalIntegrable
      have hMeas : StronglyMeasurableAtFilter (fun u => B u * dysonIter B k u)
          (𝓝[Icc (0 : ℝ) 1] t) volume :=
        hprod.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right hInt hMeas
        (hprod t ht)).continuousWithinAt
    exact hint.neg

private lemma norm_dysonIter_le {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ δ) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖dysonIter B k t‖ ≤ (δ * t) ^ k / (k.factorial : ℝ)
  | 0, t, _ => by
    simp only [dysonIter, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact norm_one_matrix_le r
  | k + 1, t, ht => by
    have hprod : ContinuousOn (fun u => B u * dysonIter B k u) (Icc (0 : ℝ) 1) :=
      hB.mul (dysonIter_continuousOn hB k)
    have hle1 : ‖dysonIter B (k + 1) t‖ ≤
        ∫ u in (0 : ℝ)..t, ‖B u * dysonIter B k u‖ := by
      simp only [dysonIter, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hle2 : ∫ u in (0 : ℝ)..t, ‖B u * dysonIter B k u‖ ≤
        ∫ u in (0 : ℝ)..t, δ * ((δ * u) ^ k / (k.factorial : ℝ)) := by
      refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ ?_
      · exact ((hprod.norm).mono (uIcc_subset_Icc (by simp) ht)).intervalIntegrable
      · exact (continuous_const.mul
          ((continuous_const.mul continuous_id).pow k |>.div_const _)).intervalIntegrable 0 t
      · intro u hu
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
        calc ‖B u * dysonIter B k u‖
            ≤ ‖B u‖ * ‖dysonIter B k u‖ := norm_mul_le _ _
          _ ≤ δ * ((δ * u) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul (hbound u hu') (norm_dysonIter_le hB hδ hbound k u hu')
                (norm_nonneg _) hδ
    have hcalc : ∫ u in (0 : ℝ)..t, δ * ((δ * u) ^ k / (k.factorial : ℝ)) =
        (δ * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hrew : (fun u : ℝ => δ * ((δ * u) ^ k / (k.factorial : ℝ))) =
          fun u : ℝ => (δ ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by
        ext u
        rw [mul_pow, pow_succ]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, mul_pow]
      field_simp
    exact (hle1.trans hle2).trans_eq hcalc

private lemma norm_dysonIter_le_const {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ δ)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖dysonIter B k t‖ ≤ δ ^ k / (k.factorial : ℝ) := by
  have hdt : δ * t ≤ δ := by
    calc δ * t ≤ δ * 1 := mul_le_mul_of_nonneg_left ht.2 hδ
      _ = δ := mul_one δ
  calc ‖dysonIter B k t‖
      ≤ (δ * t) ^ k / (k.factorial : ℝ) := norm_dysonIter_le hB hδ hbound k t ht
    _ ≤ δ ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hδ ht.1) hdt k) (Nat.cast_nonneg _)

private lemma dyson_summable {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ => dysonIter B k t) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => δ ^ k / (k.factorial : ℝ)) ?_ ?_
  · exact Real.summable_pow_div_factorial δ
  · intro k
    exact norm_dysonIter_le_const hB hδ hbound k ht

private lemma dysonSol_zero {r : ℕ} (B : ℝ → Matrix (Fin r) (Fin r) ℂ) :
    dysonSol B 0 = 1 := by
  unfold dysonSol
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact dysonIter_zero B m

private lemma dysonSol_norm_le {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖dysonSol B t‖ ≤ Real.exp δ := by
  unfold dysonSol
  calc ‖∑' k : ℕ, dysonIter B k t‖
      ≤ ∑' k : ℕ, ‖dysonIter B k t‖ := norm_tsum_le_tsum_norm (dyson_summable hB hδ hbound ht).norm
    _ ≤ ∑' k : ℕ, δ ^ k / (k.factorial : ℝ) :=
        (dyson_summable hB hδ hbound ht).norm.tsum_le_tsum
          (fun k => norm_dysonIter_le_const hB hδ hbound k ht)
          (Real.summable_pow_div_factorial δ)
    _ = Real.exp δ := by
        rw [Real.exp_eq_exp_ℝ]
        simp [NormedSpace.exp_eq_tsum_div]

private lemma dysonSol_continuousOn {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1)) :
    ContinuousOn (dysonSol B) (Icc (0 : ℝ) 1) := by
  obtain ⟨δ, hδ_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hδ0 : 0 ≤ max δ 0 := le_max_right _ _
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ max δ 0 :=
    fun t ht => (hδ_bound t ht).trans (le_max_left _ _)
  exact continuousOn_tsum (fun k => dysonIter_continuousOn hB k)
    (Real.summable_pow_div_factorial (max δ 0))
    (fun k t ht => norm_dysonIter_le_const hB hδ0 hb k ht)

private lemma tendsto_tail_real {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N => ∑' k : ℕ, f (k + N)) atTop (𝓝 0) := by
  have heq : (fun N => ∑' k : ℕ, f (k + N)) =
      fun N => (∑' k : ℕ, f k) - ∑ k ∈ Finset.range N, f k := by
    ext N
    exact eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add N)
  rw [heq]
  have h1 := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hf.hasSum.tendsto_sum_nat
  simpa using h1

private lemma dysonSol_integral_eq {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dysonSol B t = 1 - ∫ u in (0 : ℝ)..t, B u * dysonSol B u := by
  obtain ⟨δ0, hδ0_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  set δ := max δ0 0
  have hδ : 0 ≤ δ := le_max_right _ _
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1, ‖B u‖ ≤ δ :=
    fun u hu => (hδ0_bound u hu).trans (le_max_left _ _)
  let S : ℕ → ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun N u => ∑ k ∈ Finset.range N, dysonIter B k u
  have hS_step : ∀ N : ℕ, 1 - ∫ u in (0 : ℝ)..t, B u * S N u = S (N + 1) t := by
    intro N
    have hmul : (fun u => B u * S N u) = fun u => ∑ k ∈ Finset.range N, B u * dysonIter B k u := by
      ext u
      simp [S, Finset.mul_sum]
    rw [hmul, intervalIntegral.integral_finsetSum]
    · have hsum : 1 - ∑ k ∈ Finset.range N, ∫ u in (0 : ℝ)..t, B u * dysonIter B k u =
          (∑ k ∈ Finset.range N, dysonIter B (k + 1) t) + dysonIter B 0 t := by
        simp only [dysonIter, sub_eq_add_neg, Finset.sum_neg_distrib, add_comm]
      rw [hsum]
      simp only [S, Finset.sum_range_succ']
    · intro k _
      exact ((hB.mul (dysonIter_continuousOn hB k)).mono
        (uIcc_subset_Icc (by simp) ht)).intervalIntegrable
  have hS_tendsto : Tendsto (fun N => S (N + 1) t) atTop (𝓝 (dysonSol B t)) := by
    have h1 : Tendsto (fun N => S N t) atTop (𝓝 (dysonSol B t)) :=
      (dyson_summable hB hδ hbound ht).hasSum.tendsto_sum_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  have hLHS_tendsto : Tendsto (fun N => 1 - ∫ u in (0 : ℝ)..t, B u * S N u) atTop
      (𝓝 (1 - ∫ u in (0 : ℝ)..t, B u * dysonSol B u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Tendsto (fun N => ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ))
        atTop (𝓝 0) :=
      tendsto_tail_real (Real.summable_pow_div_factorial δ)
    have htail_mul : Tendsto (fun N => δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ))
        atTop (𝓝 (δ * 0)) := htail.const_mul δ
    rw [mul_zero] at htail_mul
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail_mul) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hdiff : (1 - ∫ u in (0 : ℝ)..t, B u * S N u) -
        (1 - ∫ u in (0 : ℝ)..t, B u * dysonSol B u) =
        ∫ u in (0 : ℝ)..t, B u * (dysonSol B u - S N u) := by
      have h1 : IntervalIntegrable (fun u => B u * dysonSol B u) volume 0 t :=
        ((hB.mul (dysonSol_continuousOn hB)).mono (uIcc_subset_Icc (by simp) ht)).intervalIntegrable
      have h2 : IntervalIntegrable (fun u => B u * S N u) volume 0 t := by
        have hSc : ContinuousOn (S N) (Icc (0 : ℝ) 1) :=
          continuousOn_finsetSum _ (fun k _ => dysonIter_continuousOn hB k)
        exact ((hB.mul hSc).mono (uIcc_subset_Icc (by simp) ht)).intervalIntegrable
      calc (1 - ∫ u in (0 : ℝ)..t, B u * S N u) - (1 - ∫ u in (0 : ℝ)..t, B u * dysonSol B u)
          = (∫ u in (0 : ℝ)..t, B u * dysonSol B u) - (∫ u in (0 : ℝ)..t, B u * S N u) := by abel
        _ = ∫ u in (0 : ℝ)..t, (B u * dysonSol B u - B u * S N u) :=
            (intervalIntegral.integral_sub h1 h2).symm
        _ = ∫ u in (0 : ℝ)..t, B u * (dysonSol B u - S N u) := by
            congr 1; ext u; rw [mul_sub]
    rw [hdiff]
    have hbound_u : ∀ u ∈ uIoc (0 : ℝ) t,
        ‖B u * (dysonSol B u - S N u)‖ ≤
          δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ) := by
      intro u hu
      rw [uIoc_of_le ht.1] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans ht.2⟩
      have hsum_u := dyson_summable hB hδ hbound hu'
      have hsub : dysonSol B u - S N u = ∑' k : ℕ, dysonIter B (k + N) u :=
        (eq_sub_of_add_eq' (hsum_u.sum_add_tsum_nat_add N)).symm
      have hnorm_sub : ‖dysonSol B u - S N u‖ ≤
          ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ) := by
        rw [hsub]
        have hsum_shift : Summable (fun k : ℕ => dysonIter B (k + N) u) :=
          hsum_u.comp_injective (add_left_injective N)
        have hsum_dom : Summable (fun k : ℕ => δ ^ (k + N) / ((k + N).factorial : ℝ)) :=
          (Real.summable_pow_div_factorial δ).comp_injective (add_left_injective N)
        calc ‖∑' k : ℕ, dysonIter B (k + N) u‖
            ≤ ∑' k : ℕ, ‖dysonIter B (k + N) u‖ := norm_tsum_le_tsum_norm hsum_shift.norm
          _ ≤ ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ) :=
              hsum_shift.norm.tsum_le_tsum
                (fun k => norm_dysonIter_le_const hB hδ hbound (k + N) hu') hsum_dom
      calc ‖B u * (dysonSol B u - S N u)‖
          ≤ ‖B u‖ * ‖dysonSol B u - S N u‖ := norm_mul_le _ _
        _ ≤ δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ) :=
            mul_le_mul (hbound u hu') hnorm_sub (norm_nonneg _) hδ
    have hnorm_int : ‖∫ u in (0 : ℝ)..t, B u * (dysonSol B u - S N u)‖ ≤
        (δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ)) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
    have habs : |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    have hnonneg : 0 ≤ δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ) :=
      mul_nonneg hδ (tsum_nonneg (fun k => div_nonneg (pow_nonneg hδ _) (Nat.cast_nonneg _)))
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
    calc ‖∫ u in (0 : ℝ)..t, B u * (dysonSol B u - S N u)‖
        ≤ (δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ)) * |t - 0| := hnorm_int
      _ ≤ (δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left habs hnonneg
      _ = δ * ∑' k : ℕ, δ ^ (k + N) / ((k + N).factorial : ℝ) := mul_one _
      _ < ε := hlt
  have hLHS_eq : (fun N => 1 - ∫ u in (0 : ℝ)..t, B u * S N u) = fun N => S (N + 1) t :=
    funext hS_step
  rw [hLHS_eq] at hLHS_tendsto
  exact tendsto_nhds_unique hS_tendsto hLHS_tendsto

private lemma dysonSol_hasDerivWithinAt {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (dysonSol B) (-(B t) * dysonSol B t) (Icc (0 : ℝ) 1) t := by
  have hprod : ContinuousOn (fun u => B u * dysonSol B u) (Icc (0 : ℝ) 1) :=
    hB.mul (dysonSol_continuousOn hB)
  have hInt : IntervalIntegrable (fun u => B u * dysonSol B u) volume 0 t :=
    (hprod.mono (uIcc_subset_Icc (by simp) ht)).intervalIntegrable
  have hMeas : StronglyMeasurableAtFilter (fun u => B u * dysonSol B u)
      (𝓝[Icc (0 : ℝ) 1] t) volume :=
    hprod.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
  have h0 := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0 : ℝ) 1) hInt hMeas
    (hprod t ht)
  have h1 : HasDerivWithinAt (fun s => 1 - ∫ u in (0 : ℝ)..s, B u * dysonSol B u)
      (-(B t) * dysonSol B t) (Icc (0 : ℝ) 1) t := by
    have h2 := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : Matrix (Fin r) (Fin r) ℂ)).sub h0
    rw [zero_sub, ← neg_mul] at h2
    exact h2
  exact h1.congr (fun s hs => dysonSol_integral_eq hB hs) (dysonSol_integral_eq hB ht)

/-- Right-adjoint Dyson solution `W(t)` solving `W'(t) = W(t) * B(t)` with `W(0) = 1`. -/
private noncomputable def dysonAdj {r : ℕ}
    (B : ℝ → Matrix (Fin r) (Fin r) ℂ) (t : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  (dysonSol (fun u => -(B u).transpose) t).transpose

private lemma dysonAdj_zero {r : ℕ} (B : ℝ → Matrix (Fin r) (Fin r) ℂ) :
    dysonAdj B 0 = 1 := by
  simp [dysonAdj, dysonSol_zero]

private lemma dysonAdj_hasDerivWithinAt {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (dysonAdj B) (dysonAdj B t * B t) (Icc (0 : ℝ) 1) t := by
  have hBt : ContinuousOn (fun u => -(B u).transpose) (Icc (0 : ℝ) 1) :=
    ((transposeCLM r).continuous.comp_continuousOn hB).neg
  have hsol := dysonSol_hasDerivWithinAt hBt ht
  have hcomp := (transposeCLM r).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hderiv_eq : transposeCLM r (-(-(B t).transpose) * dysonSol (fun u => -(B u).transpose) t) =
      dysonAdj B t * B t := by
    simp [dysonAdj, transposeCLM, Matrix.transpose_mul]
  rw [hderiv_eq] at hcomp
  exact hcomp

private lemma dysonAdj_norm_le {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖dysonAdj B t‖ ≤ ‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * δ) := by
  have hBt : ContinuousOn (fun u => -(B u).transpose) (Icc (0 : ℝ) 1) :=
    ((transposeCLM r).continuous.comp_continuousOn hB).neg
  have hb' : ∀ u ∈ Icc (0 : ℝ) 1, ‖-(B u).transpose‖ ≤ ‖transposeCLM r‖ * δ := by
    intro u hu
    rw [norm_neg]
    calc ‖(B u).transpose‖
        = ‖transposeCLM r (B u)‖ := rfl
      _ ≤ ‖transposeCLM r‖ * ‖B u‖ := (transposeCLM r).le_opNorm (B u)
      _ ≤ ‖transposeCLM r‖ * δ := mul_le_mul_of_nonneg_left (hbound u hu) (norm_nonneg _)
  have h1 := dysonSol_norm_le hBt (mul_nonneg (norm_nonneg _) hδ) hb' ht
  calc ‖dysonAdj B t‖
      = ‖transposeCLM r (dysonSol (fun u => -(B u).transpose) t)‖ := rfl
    _ ≤ ‖transposeCLM r‖ * ‖dysonSol (fun u => -(B u).transpose) t‖ := (transposeCLM r).le_opNorm _
    _ ≤ ‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * δ) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

private lemma linearODE_unique {r : ℕ}
    {B U : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (-(B t) * U t) (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dysonAdj B t * U t = U 0 := by
  have hprod_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => dysonAdj B u * U u) 0 (Icc (0 : ℝ) 1) s := by
    intro s hs
    have h1 := (dysonAdj_hasDerivWithinAt hB hs).mul (hU s hs)
    have hzero : (dysonAdj B s * B s) * U s + dysonAdj B s * (-(B s) * U s) = 0 := by
      simp [mul_assoc]
    rw [hzero] at h1
    exact h1
  have hdiff : DifferentiableOn ℝ (fun u => dysonAdj B u * U u) (Icc (0 : ℝ) 1) :=
    fun s hs => (hprod_deriv s hs).differentiableWithinAt
  have hfderiv_zero : ∀ s ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ (fun u => dysonAdj B u * U u) (Icc (0 : ℝ) 1) s = 0 := by
    intro s hs
    have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s :=
      uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
    rw [(hprod_deriv s hs).hasFDerivWithinAt.fderivWithin huniq]
    ext
    simp
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv_zero ht
    (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
  simpa [dysonAdj_zero] using hconst

private lemma dysonAdj_mul_dysonSol {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dysonAdj B t * dysonSol B t = 1 := by
  have := linearODE_unique hB (fun s hs => dysonSol_hasDerivWithinAt hB hs) ht
  simpa [dysonSol_zero] using this

private lemma dysonSol_mul_dysonAdj {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dysonSol B t * dysonAdj B t = 1 :=
  mul_eq_one_comm.1 (dysonAdj_mul_dysonSol hB ht)

private lemma dysonSol_isUnit {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (dysonSol B t) :=
  ⟨⟨dysonSol B t, dysonAdj B t, dysonSol_mul_dysonAdj hB ht, dysonAdj_mul_dysonSol hB ht⟩, rfl⟩

private lemma linearODE_eq_dysonSol_mul {r : ℕ}
    {B U : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (-(B t) * U t) (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    U t = dysonSol B t * U 0 := by
  have h1 := linearODE_unique hB hU ht
  calc U t = 1 * U t := (one_mul _).symm
    _ = (dysonSol B t * dysonAdj B t) * U t := by rw [dysonSol_mul_dysonAdj hB ht]
    _ = dysonSol B t * (dysonAdj B t * U t) := by rw [mul_assoc]
    _ = dysonSol B t * U 0 := by rw [h1]

private lemma linearODE_unitary {r : ℕ}
    {B U : ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hskew : ∀ t ∈ Icc (0 : ℝ) 1, (B t).conjTranspose = -(B t))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (-(B t) * U t) (Icc (0 : ℝ) 1) t)
    (hU0 : (U 0).conjTranspose * U 0 = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (U t).conjTranspose * U t = 1 := by
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => (U u).conjTranspose * U u) 0 (Icc (0 : ℝ) 1) s := by
    intro s hs
    have hc : HasDerivWithinAt (fun u => (U u).conjTranspose)
        ((-(B s) * U s).conjTranspose) (Icc (0 : ℝ) 1) s :=
      (conjTransposeCLM r).hasFDerivAt.comp_hasDerivWithinAt s (hU s hs)
    have hprod := hc.mul (hU s hs)
    have hzero : (-(B s) * U s).conjTranspose * U s + (U s).conjTranspose * (-(B s) * U s) = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hskew s hs, neg_neg]
      simp [mul_assoc]
    rw [hzero] at hprod
    exact hprod
  have hdiff : DifferentiableOn ℝ (fun u => (U u).conjTranspose * U u) (Icc (0 : ℝ) 1) :=
    fun s hs => (hderiv s hs).differentiableWithinAt
  have hfderiv_zero : ∀ s ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ (fun u => (U u).conjTranspose * U u) (Icc (0 : ℝ) 1) s = 0 := by
    intro s hs
    have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s :=
      uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
    rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin huniq]
    ext
    simp
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv_zero ht
    (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
  exact hconst.trans hU0

private lemma dysonSol_second_order_rem {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ δ) :
    ‖dysonSol B 1 - (1 + dysonIter B 1 1 + dysonIter B 2 1)‖ ≤ δ ^ 3 * Real.exp δ := by
  have hsum := dyson_summable hB hδ hbound (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hsplit : ∑ k ∈ Finset.range 3, dysonIter B k 1 +
      ∑' k : ℕ, dysonIter B (k + 3) 1 = dysonSol B 1 :=
    hsum.sum_add_tsum_nat_add 3
  have hrange3 : ∑ k ∈ Finset.range 3, dysonIter B k 1 =
      1 + dysonIter B 1 1 + dysonIter B 2 1 := by
    simp [Finset.sum_range_succ, dysonIter]
  have hdiff : dysonSol B 1 - (1 + dysonIter B 1 1 + dysonIter B 2 1) =
      ∑' k : ℕ, dysonIter B (k + 3) 1 := by
    rw [← hrange3]
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [hdiff]
  have hshift : Summable (fun k : ℕ => dysonIter B (k + 3) 1) :=
    hsum.comp_injective (add_left_injective 3)
  have hdom : Summable (fun k : ℕ => δ ^ 3 * (δ ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial δ).mul_left (δ ^ 3)
  calc ‖∑' k : ℕ, dysonIter B (k + 3) 1‖
      ≤ ∑' k : ℕ, ‖dysonIter B (k + 3) 1‖ := norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑' k : ℕ, δ ^ 3 * (δ ^ k / (k.factorial : ℝ)) := by
        refine hshift.norm.tsum_le_tsum (fun k => ?_) hdom
        have h1 := norm_dysonIter_le_const hB hδ hbound (k + 3) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
        have hfact : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_add_right k 3)
        have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos k
        calc ‖dysonIter B (k + 3) 1‖
            ≤ δ ^ (k + 3) / ((k + 3).factorial : ℝ) := h1
          _ ≤ δ ^ (k + 3) / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_left (pow_nonneg hδ _) hfact_pos hfact
          _ = δ ^ 3 * (δ ^ k / (k.factorial : ℝ)) := by
              rw [pow_add]
              ring
    _ = δ ^ 3 * ∑' k : ℕ, δ ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = δ ^ 3 * Real.exp δ := by
        rw [Real.exp_eq_exp_ℝ]
        simp [NormedSpace.exp_eq_tsum_div]

private lemma dysonIter_one_eq {r : ℕ} (B : ℝ → Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    dysonIter B 1 t = -(∫ u in (0 : ℝ)..t, B u) := by
  simp [dysonIter]

private lemma dysonIter_two_eq {r : ℕ} (B : ℝ → Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    dysonIter B 2 t = ∫ u in (0 : ℝ)..t, B u * ∫ v in (0 : ℝ)..u, B v := by
  simp [dysonIter, intervalIntegral.integral_neg]

/-- Second-order Taylor bound from `ContDiffAt ℝ 2` at `0`: locally `fderiv` is Lipschitz (hence
continuous) and `‖f q - f 0 - fderiv ℝ f 0 q‖ ≤ K * ‖q‖^2`. -/
private lemma contDiffAt_two_taylor_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ ρ > 0, ∃ K ≥ 0,
      (∀ q ∈ Metric.ball (0 : E) ρ, DifferentiableAt ℝ f q) ∧
      ContinuousOn (fderiv ℝ f) (Metric.ball (0 : E) ρ) ∧
      (∀ q ∈ Metric.ball (0 : E) ρ, ‖fderiv ℝ f q - fderiv ℝ f 0‖ ≤ K * ‖q‖) ∧
      (∀ q ∈ Metric.ball (0 : E) ρ, ‖f q - f 0 - fderiv ℝ f 0 q‖ ≤ K * ‖q‖ ^ 2) := by
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  obtain ⟨L, s₁, hs₁, hLip⟩ := hfd_c1.exists_lipschitzOnWith
  have hdiff_ev : ∀ᶠ q in 𝓝 (0 : E), DifferentiableAt ℝ f q :=
    (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono
      (fun q hq => hq.differentiableAt (by norm_num))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs₁ hdiff_ev)
  refine ⟨ρ, hρ_pos, (L : ℝ), NNReal.coe_nonneg L, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact (hρ_sub hq).2
  · exact (hLip.mono (fun q hq => (hρ_sub hq).1)).continuousOn
  · intro q hq
    have h := hLip.norm_sub_le (hρ_sub hq).1 (hρ_sub (Metric.mem_ball_self hρ_pos)).1
    simpa using h
  · intro q hq
    let g : E → F := fun x => f x - f 0 - fderiv ℝ f 0 x
    have hsub_ball : Metric.closedBall (0 : E) ‖q‖ ⊆ Metric.ball (0 : E) ρ := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hq)
    have hg_diff : ∀ x ∈ Metric.closedBall (0 : E) ‖q‖,
        HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f 0) x := by
      intro x hx
      have hfx := ((hρ_sub (hsub_ball hx)).2).hasFDerivAt
      exact (hfx.sub_const (f 0)).sub (fderiv ℝ f 0).hasFDerivAt
    have hg_bound : ∀ x ∈ Metric.closedBall (0 : E) ‖q‖,
        ‖fderiv ℝ g x‖ ≤ (L : ℝ) * ‖q‖ := by
      intro x hx
      rw [(hg_diff x hx).fderiv]
      have h1 := hLip.norm_sub_le (hρ_sub (hsub_ball hx)).1
        (hρ_sub (Metric.mem_ball_self hρ_pos)).1
      simp only [sub_zero] at h1
      have hx_le : ‖x‖ ≤ ‖q‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact h1.trans (mul_le_mul_of_nonneg_left hx_le (NNReal.coe_nonneg L))
    have hq_mem : q ∈ Metric.closedBall (0 : E) ‖q‖ := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) ‖q‖ :=
      Metric.mem_closedBall_self (norm_nonneg q)
    have hmvt := (convex_closedBall (0 : E) ‖q‖).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hg_diff x hx).differentiableAt) hg_bound h0_mem hq_mem
    have hg0 : g 0 = 0 := by simp [g]
    simpa [g, hg0, sq, mul_assoc] using hmvt

private lemma deriv_gamma1 {m : ℕ} (Z : Fin m → ℝ) (t : ℝ) :
    deriv (gamma1 Z) t = (Z, 0) := by
  have h : HasDerivAt (gamma1 Z) (Z, 0) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • Z) ((1 : ℝ) • Z) t :=
      (hasDerivAt_id t).smul_const Z
    have h2 := h1.prodMk (hasDerivAt_const t (0 : ℝ))
    rw [one_smul] at h2
    exact h2
  exact h.deriv

private lemma deriv_gamma2 {m : ℕ} (Z : Fin m → ℝ) (x : ℝ) (t : ℝ) :
    deriv (gamma2 Z x) t = (0, x) := by
  have h : HasDerivAt (gamma2 Z x) (0, x) t := by
    have h2 : HasDerivAt (fun s : ℝ => s * x) (1 * x) t :=
      (hasDerivAt_id t).mul_const x
    have h3 := (hasDerivAt_const t Z).prodMk h2
    rw [one_mul] at h3
    exact h3
  exact h.deriv

private lemma hasDerivAt_radialGeodesic {m : ℕ} {Φ Ψ : Coord m → Coord m}
    {p : Coord m} {t : ℝ} (hΦ : DifferentiableAt ℝ Φ (t • Ψ p)) :
    HasDerivAt (radialGeodesic Φ Ψ p) (fderiv ℝ Φ (t • Ψ p) (Ψ p)) t := by
  have hlin : HasDerivAt (fun s : ℝ => s • Ψ p) (Ψ p) t := by
    simpa using (hasDerivAt_id t).smul_const (Ψ p)
  exact hΦ.hasFDerivAt.comp_hasDerivAt t hlin

private lemma norm_fst_zero_le {m : ℕ} (p : Coord m) : ‖((p.1, (0 : ℝ)) : Coord m)‖ ≤ ‖p‖ := by
  simp [Prod.norm_def]

private lemma norm_zero_snd_le {m : ℕ} (p : Coord m) : ‖(((0 : Fin m → ℝ), p.2) : Coord m)‖ ≤ ‖p‖ := by
  simp [Prod.norm_def]

private lemma integral_id_smul_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : E) :
    ∫ t in (0 : ℝ)..1, t • x = ((1 / 2 : ℝ) • x) := by
  rw [intervalIntegral.integral_smul_const]
  have h : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    rw [integral_id]
    norm_num
  rw [h]

private lemma curvatureAtZero_smul_right {m r : ℕ}
    (A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (u v : Coord m) (c : ℝ) :
    curvatureAtZero A u (c • v) = c • curvatureAtZero A u v := by
  unfold curvatureAtZero
  simp only [map_smul, smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]

private lemma real_smul_eq_complex_smul {r : ℕ} (a : ℝ) (M : Matrix (Fin r) (Fin r) ℂ) :
    a • M = (a : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-- Helper to bound the second Dyson iterate `∫_0^1 B(t) * (∫_0^t B(u) du) dt` when `B(t) ≈ C₀`. -/
private lemma norm_dysonIter_two_sub_half_sq {r : ℕ}
    {B : ℝ → Matrix (Fin r) (Fin r) ℂ} (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    {C₀ : Matrix (Fin r) (Fin r) ℂ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hB_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ ≤ M₁)
    (hC₀_le : ‖C₀‖ ≤ M₁)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t - C₀‖ ≤ M₂) :
    ‖dysonIter B 2 1 - (1 / 2 : ℝ) • (C₀ * C₀)‖ ≤ 2 * M₁ * M₂ := by
  rw [dysonIter_two_eq]
  have hC₀_int : ∫ t in (0 : ℝ)..1, t • (C₀ * C₀) = (1 / 2 : ℝ) • (C₀ * C₀) :=
    integral_id_smul_zero_one (C₀ * C₀)
  rw [← hC₀_int]
  have hcont_inner : ContinuousOn (fun t => ∫ v in (0 : ℝ)..t, B v) (Icc (0 : ℝ) 1) :=
    ((dysonIter_continuousOn hB 1).neg).congr (fun t _ => by simp [dysonIter])
  have hInt1 : IntervalIntegrable (fun t => B t * ∫ v in (0 : ℝ)..t, B v) volume 0 1 :=
    (hB.mul hcont_inner).intervalIntegrable_of_Icc (by norm_num)
  have hInt2 : IntervalIntegrable (fun t => t • (C₀ * C₀)) volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hInt1 hInt2]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖B t * (∫ v in (0 : ℝ)..t, B v) - t • (C₀ * C₀)‖ ≤ 2 * M₁ * M₂ := by
    intro t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hint_le : ‖∫ v in (0 : ℝ)..t, B v‖ ≤ M₁ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := B) (a := 0) (b := t)
        (C := M₁) (fun v hv => by
          rw [uIoc_of_le htI.1] at hv
          exact hB_le v ⟨hv.1.le, hv.2.trans htI.2⟩)
      have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg htI.1]; exact htI.2
      calc ‖∫ v in (0 : ℝ)..t, B v‖ ≤ M₁ * |t - 0| := h1
        _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left habs hM₁
        _ = M₁ := mul_one M₁
    have hint_sub : ‖(∫ v in (0 : ℝ)..t, B v) - t • C₀‖ ≤ M₂ := by
      have htC : ∫ v in (0 : ℝ)..t, C₀ = t • C₀ := by
        rw [intervalIntegral.integral_const, sub_zero]
      rw [← htC, ← intervalIntegral.integral_sub
        ((hB.mono (uIcc_subset_Icc (by simp) htI)).intervalIntegrable)
        (continuous_const.intervalIntegrable 0 t)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun v => B v - C₀) (a := 0) (b := t) (C := M₂) (fun v hv => by
          rw [uIoc_of_le htI.1] at hv
          exact hdiff v ⟨hv.1.le, hv.2.trans htI.2⟩)
      have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg htI.1]; exact htI.2
      calc ‖∫ v in (0 : ℝ)..t, (B v - C₀)‖ ≤ M₂ * |t - 0| := h1
        _ ≤ M₂ * 1 := mul_le_mul_of_nonneg_left habs hM₂
        _ = M₂ := mul_one M₂
    have hsplit : B t * (∫ v in (0 : ℝ)..t, B v) - t • (C₀ * C₀) =
        (B t - C₀) * (∫ v in (0 : ℝ)..t, B v) + C₀ * ((∫ v in (0 : ℝ)..t, B v) - t • C₀) := by
      rw [sub_mul, mul_sub, mul_smul_comm]
      abel
    rw [hsplit]
    calc ‖(B t - C₀) * (∫ v in (0 : ℝ)..t, B v) + C₀ * ((∫ v in (0 : ℝ)..t, B v) - t • C₀)‖
        ≤ ‖(B t - C₀) * (∫ v in (0 : ℝ)..t, B v)‖ + ‖C₀ * ((∫ v in (0 : ℝ)..t, B v) - t • C₀)‖ :=
          norm_add_le _ _
      _ ≤ ‖B t - C₀‖ * ‖∫ v in (0 : ℝ)..t, B v‖ + ‖C₀‖ * ‖(∫ v in (0 : ℝ)..t, B v) - t • C₀‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ M₂ * M₁ + M₁ * M₂ :=
          add_le_add (mul_le_mul (hdiff t htI) hint_le (norm_nonneg _) hM₂)
            (mul_le_mul hC₀_le hint_sub (norm_nonneg _) hM₁)
      _ = 2 * M₁ * M₂ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hnorm

/-- Algebraic cancellation of the second-order expansion:
`F_approx - (G2_approx * G1_approx) = (1/2) • curvature + cubic/quartic terms`. -/
private lemma second_order_cancel {r : ℕ}
    (X₁ X₂ D₁₁ D₁₂ D₂₁ D₂₂ : Matrix (Fin r) (Fin r) ℂ) :
    let F₂ := 1 - (X₁ + X₂) - (1 / 2 : ℝ) • (D₁₁ + D₁₂ + D₂₁ + D₂₂) +
        (1 / 2 : ℝ) • ((X₁ + X₂) * (X₁ + X₂))
    let R₁ := -(1 / 2 : ℝ) • D₁₁ + (1 / 2 : ℝ) • (X₁ * X₁)
    let R₂ := -D₁₂ - (1 / 2 : ℝ) • D₂₂ + (1 / 2 : ℝ) • (X₂ * X₂)
    let G₁₂ := 1 - X₁ + R₁
    let G₂₂ := 1 - X₂ + R₂
    F₂ - G₂₂ * G₁₂ =
      (1 / 2 : ℝ) • (D₁₂ - D₂₁ + X₁ * X₂ - X₂ * X₁) +
      (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) := by
  intro F₂ R₁ R₂ G₁₂ G₂₂
  have hprod : G₂₂ * G₁₂ =
      1 - (X₁ + X₂) + X₂ * X₁ + R₁ + R₂ - (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) := by
    simp only [G₂₂, G₁₂]
    noncomm_ring
  rw [hprod]
  have hmain : F₂ - (1 - (X₁ + X₂) + X₂ * X₁ + R₁ + R₂) =
      (1 / 2 : ℝ) • (D₁₂ - D₂₁ + X₁ * X₂ - X₂ * X₁) := by
    simp only [F₂, R₁, R₂]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.one_apply, Complex.real_smul, add_mul, mul_add]
    push_cast
    ring
  calc F₂ - (1 - (X₁ + X₂) + X₂ * X₁ + R₁ + R₂ - (X₂ * R₁ + R₂ * X₁ - R₂ * R₁))
      = (F₂ - (1 - (X₁ + X₂) + X₂ * X₁ + R₁ + R₂)) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) := by abel
    _ = (1 / 2 : ℝ) • (D₁₂ - D₂₁ + X₁ * X₂ - X₂ * X₁) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) := by
        rw [hmain]

/-- Bundled local regularity data near `0` extracted from `ContDiffAt ℝ 2` hypotheses. -/
private structure LocalData {m r : ℕ} (Φ Ψ : Coord m → Coord m)
    (A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ) where
  ρ₀ : ℝ
  ρA : ℝ
  KA : ℝ
  Kσ : ℝ
  LA : ℝ
  MA : ℝ
  hρ₀_pos : 0 < ρ₀
  hρ₀_le1 : ρ₀ ≤ 1
  hKA : 0 ≤ KA
  hKσ : 0 ≤ Kσ
  hLA : 0 ≤ LA
  hMA : 0 ≤ MA
  hinv_p : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, Φ (Ψ p) = p
  hΦ_diff_tΨ : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    DifferentiableAt ℝ Φ (t • Ψ p)
  hΦ_fd_cont_tΨ : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀,
    ContinuousOn (fun t : ℝ => fderiv ℝ Φ (t • Ψ p) (Ψ p)) (Icc (0 : ℝ) 1)
  hσ_sub_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖radialGeodesic Φ Ψ p t - t • p‖ ≤ Kσ * ‖p‖ ^ 2
  hσ_norm_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖radialGeodesic Φ Ψ p t‖ ≤ 3 * ‖p‖
  hderiv_σ_eq : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (radialGeodesic Φ Ψ p) t = fderiv ℝ Φ (t • Ψ p) (Ψ p)
  hderiv_σ_sub_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖deriv (radialGeodesic Φ Ψ p) t - p‖ ≤ Kσ * ‖p‖ ^ 2
  hderiv_σ_norm_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖deriv (radialGeodesic Φ Ψ p) t‖ ≤ 3 * ‖p‖
  hσ_mem_A : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    radialGeodesic Φ Ψ p t ∈ Metric.ball (0 : Coord m) ρA
  hγ₁_mem_A : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    gamma1 p.1 t ∈ Metric.ball (0 : Coord m) ρA
  hγ₂_mem_A : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
    gamma2 p.1 p.2 t ∈ Metric.ball (0 : Coord m) ρA
  hA_tay : ∀ q ∈ Metric.ball (0 : Coord m) ρA, ‖A q - A 0 - fderiv ℝ A 0 q‖ ≤ KA * ‖q‖ ^ 2
  hA_sub_A0 : ∀ q ∈ Metric.ball (0 : Coord m) ρA, ‖A q - A 0‖ ≤ LA * ‖q‖
  hA_norm_le : ∀ q ∈ Metric.ball (0 : Coord m) ρA, ‖A q‖ ≤ MA
  hB₁_cont : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀,
    ContinuousOn (fun t => A (gamma1 p.1 t) (deriv (gamma1 p.1) t)) (Icc (0 : ℝ) 1)
  hB₂_cont : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀,
    ContinuousOn (fun t => A (gamma2 p.1 p.2 t) (deriv (gamma2 p.1 p.2) t)) (Icc (0 : ℝ) 1)
  hBσ_cont : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀,
    ContinuousOn (fun t => A (radialGeodesic Φ Ψ p t) (deriv (radialGeodesic Φ Ψ p) t))
      (Icc (0 : ℝ) 1)

private lemma mkLocalData {m r : ℕ} {Φ Ψ : Coord m → Coord m}
    {A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ}
    (hΦ_c2 : ContDiffAt ℝ 2 Φ 0)
    (hΨ_c2 : ContDiffAt ℝ 2 Ψ 0)
    (hΦ0 : Φ 0 = 0)
    (hΨ0 : Ψ 0 = 0)
    (hinv : ∀ᶠ p in nhds (0 : Coord m), Φ (Ψ p) = p ∧ Ψ (Φ p) = p)
    (hΦ_deriv : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Coord m)) 0)
    (hA_c2 : ContDiffAt ℝ 2 A 0) :
    Nonempty (LocalData Φ Ψ A) := by
  have hΨ_deriv : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ (Coord m)) 0 := by
    have hΨ_diff : DifferentiableAt ℝ Ψ 0 := hΨ_c2.differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun p => Φ (Ψ p))
        ((ContinuousLinearMap.id ℝ (Coord m)).comp (fderiv ℝ Ψ 0)) 0 := by
      have hΦ' : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Coord m)) (Ψ 0) := by
        simpa [hΨ0] using hΦ_deriv
      exact hΦ'.comp 0 hΨ_diff.hasFDerivAt
    have hid : HasFDerivAt (fun p => Φ (Ψ p)) (ContinuousLinearMap.id ℝ (Coord m)) 0 := by
      refine (hasFDerivAt_id (0 : Coord m)).congr_of_eventuallyEq ?_
      exact hinv.mono (fun p hp => hp.1)
    have heq := hcomp.unique hid
    simp only [ContinuousLinearMap.id_comp] at heq
    simpa [heq] using hΨ_diff.hasFDerivAt
  obtain ⟨ρΦ, hρΦ_pos, KΦ, hKΦ, hΦ_diff, hΦ_fd_cont, hΦ_fd, hΦ_tay⟩ :=
    contDiffAt_two_taylor_bounds hΦ_c2
  obtain ⟨ρΨ, hρΨ_pos, KΨ, hKΨ, _, _, _, hΨ_tay⟩ :=
    contDiffAt_two_taylor_bounds hΨ_c2
  obtain ⟨ρA, hρA_pos, KA, hKA, hA_diff, _, _, hA_tay⟩ :=
    contDiffAt_two_taylor_bounds hA_c2
  obtain ⟨ρinv, hρinv_pos, hρinv⟩ := Metric.mem_nhds_iff.1 hinv
  have hΦ_fd0 : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ (Coord m) := hΦ_deriv.fderiv
  have hΨ_fd0 : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ (Coord m) := hΨ_deriv.fderiv
  have hΦ_cont : ContinuousOn Φ (Metric.ball 0 ρΦ) :=
    fun x hx => (hΦ_diff x hx).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn A (Metric.ball 0 ρA) :=
    fun x hx => (hA_diff x hx).continuousAt.continuousWithinAt
  let ρ₁ : ℝ := min (min ρΦ ρΨ) (min ρA ρinv)
  have hρ₁_pos : 0 < ρ₁ := lt_min (lt_min hρΦ_pos hρΨ_pos) (lt_min hρA_pos hρinv_pos)
  let ρ₀ : ℝ := min (min (ρ₁ / 8) 1) (min (1 / (2 * (KΨ + 1))) (1 / (8 * (KΦ + 1))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (by linarith) zero_lt_one) (lt_min (by positivity) (by positivity))
  have hρ₀_le1 : ρ₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_le_ρ₁8 : ρ₀ ≤ ρ₁ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_KΨ : ρ₀ ≤ 1 / (2 * (KΨ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀_le_KΦ : ρ₀ ≤ 1 / (8 * (KΦ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hΨ_sub_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ‖Ψ p - p‖ ≤ KΨ * ‖p‖ ^ 2 := by
    intro p hp
    have hpΨ : p ∈ Metric.ball (0 : Coord m) ρΨ := by
      rw [Metric.mem_ball, dist_zero_right] at hp ⊢
      have : ρ₁ ≤ ρΨ := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    simpa [hΨ0, hΨ_fd0] using hΨ_tay p hpΨ
  have hΨ_norm_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ‖Ψ p‖ ≤ 2 * ‖p‖ := by
    intro p hp
    have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hKΨp : KΨ * ‖p‖ ≤ 1 := by
      have h2 : KΨ * ‖p‖ ≤ (KΨ + 1) * ρ₀ := by nlinarith [norm_nonneg p]
      have h3 : (KΨ + 1) * ρ₀ ≤ (KΨ + 1) * (1 / (2 * (KΨ + 1))) :=
        mul_le_mul_of_nonneg_left hρ₀_le_KΨ (by linarith)
      have h4 : (KΨ + 1) * (1 / (2 * (KΨ + 1))) = 1 / 2 := by field_simp
      linarith
    have h1 := hΨ_sub_le p hp
    calc ‖Ψ p‖ = ‖(Ψ p - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖Ψ p - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ KΨ * ‖p‖ ^ 2 + ‖p‖ := add_le_add h1 le_rfl
      _ = (KΨ * ‖p‖) * ‖p‖ + ‖p‖ := by ring
      _ ≤ 1 * ‖p‖ + ‖p‖ := add_le_add (mul_le_mul_of_nonneg_right hKΨp (norm_nonneg p)) le_rfl
      _ = 2 * ‖p‖ := by ring
  have htΨ_mem : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      t • Ψ p ∈ Metric.ball (0 : Coord m) ρΦ := by
    intro p hp t ht
    have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have h2 : t * ‖Ψ p‖ ≤ 1 * (2 * ‖p‖) :=
      mul_le_mul ht.2 (hΨ_norm_le p hp) (norm_nonneg _) zero_le_one
    have hρ₁Φ : ρ₁ ≤ ρΦ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hcoeff_small : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, (4 * KΦ + KΨ) * ‖p‖ ≤ 2 := by
    intro p hp
    have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hKΦp : 4 * KΦ * ‖p‖ ≤ 1 := by
      have ha : 4 * KΦ * ‖p‖ ≤ 4 * (KΦ + 1) * ρ₀ := by nlinarith [norm_nonneg p]
      have hb : 4 * (KΦ + 1) * ρ₀ ≤ 4 * (KΦ + 1) * (1 / (8 * (KΦ + 1))) :=
        mul_le_mul_of_nonneg_left hρ₀_le_KΦ (by linarith)
      have hc : 4 * (KΦ + 1) * (1 / (8 * (KΦ + 1))) = 1 / 2 := by field_simp; ring
      linarith
    have hKΨp : KΨ * ‖p‖ ≤ 1 := by
      have ha : KΨ * ‖p‖ ≤ (KΨ + 1) * ρ₀ := by nlinarith [norm_nonneg p]
      have hb : (KΨ + 1) * ρ₀ ≤ (KΨ + 1) * (1 / (2 * (KΨ + 1))) :=
        mul_le_mul_of_nonneg_left hρ₀_le_KΨ (by linarith)
      have hc : (KΨ + 1) * (1 / (2 * (KΨ + 1))) = 1 / 2 := by field_simp
      linarith
    linarith
  have hσ_sub_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖radialGeodesic Φ Ψ p t - t • p‖ ≤ (4 * KΦ + KΨ) * ‖p‖ ^ 2 := by
    intro p hp t ht
    have hΦ1 := hΦ_tay (t • Ψ p) (htΨ_mem p hp t ht)
    simp only [hΦ0, sub_zero, hΦ_fd0, ContinuousLinearMap.id_apply] at hΦ1
    have hnorm_tΨ : ‖t • Ψ p‖ ≤ 2 * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖Ψ p‖ ≤ 1 * (2 * ‖p‖) := mul_le_mul ht.2 (hΨ_norm_le p hp) (norm_nonneg _) zero_le_one
        _ = 2 * ‖p‖ := one_mul _
    calc ‖radialGeodesic Φ Ψ p t - t • p‖
        = ‖(Φ (t • Ψ p) - t • Ψ p) + t • (Ψ p - p)‖ := by
          simp only [radialGeodesic, smul_sub]; abel_nf
      _ ≤ ‖Φ (t • Ψ p) - t • Ψ p‖ + ‖t • (Ψ p - p)‖ := norm_add_le _ _
      _ ≤ KΦ * ‖t • Ψ p‖ ^ 2 + t * ‖Ψ p - p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact add_le_add hΦ1 le_rfl
      _ ≤ KΦ * (2 * ‖p‖) ^ 2 + 1 * (KΨ * ‖p‖ ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_tΨ 2) hKΦ)
            (mul_le_mul ht.2 (hΨ_sub_le p hp) (norm_nonneg _) zero_le_one)
      _ = (4 * KΦ + KΨ) * ‖p‖ ^ 2 := by ring
  have hσ_norm_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖radialGeodesic Φ Ψ p t‖ ≤ 3 * ‖p‖ := by
    intro p hp t ht
    have htp : ‖t • p‖ ≤ ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg p)
        _ = ‖p‖ := one_mul _
    calc ‖radialGeodesic Φ Ψ p t‖
        = ‖(radialGeodesic Φ Ψ p t - t • p) + t • p‖ := by rw [sub_add_cancel]
      _ ≤ ‖radialGeodesic Φ Ψ p t - t • p‖ + ‖t • p‖ := norm_add_le _ _
      _ ≤ (4 * KΦ + KΨ) * ‖p‖ ^ 2 + ‖p‖ := add_le_add (hσ_sub_le p hp t ht) htp
      _ = ((4 * KΦ + KΨ) * ‖p‖) * ‖p‖ + ‖p‖ := by ring
      _ ≤ 2 * ‖p‖ + ‖p‖ := add_le_add (mul_le_mul_of_nonneg_right (hcoeff_small p hp) (norm_nonneg p)) le_rfl
      _ = 3 * ‖p‖ := by ring
  have hderiv_σ_eq : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (radialGeodesic Φ Ψ p) t = fderiv ℝ Φ (t • Ψ p) (Ψ p) :=
    fun p hp t ht => (hasDerivAt_radialGeodesic (hΦ_diff (t • Ψ p) (htΨ_mem p hp t ht))).deriv
  have hderiv_σ_sub_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (radialGeodesic Φ Ψ p) t - p‖ ≤ (4 * KΦ + KΨ) * ‖p‖ ^ 2 := by
    intro p hp t ht
    rw [hderiv_σ_eq p hp t ht]
    have hfd := hΦ_fd (t • Ψ p) (htΨ_mem p hp t ht)
    rw [hΦ_fd0] at hfd
    have hnorm_tΨ : ‖t • Ψ p‖ ≤ 2 * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖Ψ p‖ ≤ 1 * (2 * ‖p‖) := mul_le_mul ht.2 (hΨ_norm_le p hp) (norm_nonneg _) zero_le_one
        _ = 2 * ‖p‖ := one_mul _
    calc ‖fderiv ℝ Φ (t • Ψ p) (Ψ p) - p‖
        = ‖(fderiv ℝ Φ (t • Ψ p) - ContinuousLinearMap.id ℝ (Coord m)) (Ψ p) + (Ψ p - p)‖ := by
          simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
          abel_nf
      _ ≤ ‖(fderiv ℝ Φ (t • Ψ p) - ContinuousLinearMap.id ℝ (Coord m)) (Ψ p)‖ + ‖Ψ p - p‖ :=
          norm_add_le _ _
      _ ≤ ‖fderiv ℝ Φ (t • Ψ p) - ContinuousLinearMap.id ℝ (Coord m)‖ * ‖Ψ p‖ + ‖Ψ p - p‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
      _ ≤ (KΦ * ‖t • Ψ p‖) * (2 * ‖p‖) + KΨ * ‖p‖ ^ 2 :=
          add_le_add (mul_le_mul hfd (hΨ_norm_le p hp) (norm_nonneg _) (mul_nonneg hKΦ (norm_nonneg _)))
            (hΨ_sub_le p hp)
      _ ≤ (KΦ * (2 * ‖p‖)) * (2 * ‖p‖) + KΨ * ‖p‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_tΨ hKΦ) (by linarith [norm_nonneg p]))
            le_rfl
      _ = (4 * KΦ + KΨ) * ‖p‖ ^ 2 := by ring
  have hderiv_σ_norm_le : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (radialGeodesic Φ Ψ p) t‖ ≤ 3 * ‖p‖ := by
    intro p hp t ht
    calc ‖deriv (radialGeodesic Φ Ψ p) t‖
        = ‖(deriv (radialGeodesic Φ Ψ p) t - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖deriv (radialGeodesic Φ Ψ p) t - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ (4 * KΦ + KΨ) * ‖p‖ ^ 2 + ‖p‖ := add_le_add (hderiv_σ_sub_le p hp t ht) le_rfl
      _ = ((4 * KΦ + KΨ) * ‖p‖) * ‖p‖ + ‖p‖ := by ring
      _ ≤ 2 * ‖p‖ + ‖p‖ := add_le_add (mul_le_mul_of_nonneg_right (hcoeff_small p hp) (norm_nonneg p)) le_rfl
      _ = 3 * ‖p‖ := by ring
  have hσ_mem_A : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      radialGeodesic Φ Ψ p t ∈ Metric.ball (0 : Coord m) ρA := by
    intro p hp t ht
    have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    rw [Metric.mem_ball, dist_zero_right]
    have hρ₁A : ρ₁ ≤ ρA := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hσ_norm_le p hp t ht]
  have hγ₁_mem_A : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      gamma1 p.1 t ∈ Metric.ball (0 : Coord m) ρA := by
    intro p hp t ht
    have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : gamma1 p.1 t = t • (p.1, (0 : ℝ)) := by ext <;> simp [gamma1]
    have hnorm : ‖gamma1 p.1 t‖ ≤ ‖p‖ := by
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖((p.1, (0 : ℝ)) : Coord m)‖ ≤ 1 * ‖p‖ :=
            mul_le_mul ht.2 (norm_fst_zero_le p) (norm_nonneg _) zero_le_one
        _ = ‖p‖ := one_mul _
    have hρ₁A : ρ₁ ≤ ρA := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hγ₂_mem_A : ∀ p ∈ Metric.ball (0 : Coord m) ρ₀, ∀ t ∈ Icc (0 : ℝ) 1,
      gamma2 p.1 p.2 t ∈ Metric.ball (0 : Coord m) ρA := by
    intro p hp t ht
    have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : gamma2 p.1 p.2 t = (p.1, (0 : ℝ)) + t • ((0 : Fin m → ℝ), p.2) := by
      ext <;> simp [gamma2]
    have hnorm : ‖gamma2 p.1 p.2 t‖ ≤ 2 * ‖p‖ := by
      rw [h1]
      calc ‖((p.1, (0 : ℝ)) : Coord m) + t • (((0 : Fin m → ℝ), p.2) : Coord m)‖
          ≤ ‖((p.1, (0 : ℝ)) : Coord m)‖ + ‖t • (((0 : Fin m → ℝ), p.2) : Coord m)‖ := norm_add_le _ _
        _ ≤ ‖p‖ + ‖p‖ := by
            refine add_le_add (norm_fst_zero_le p) ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            calc t * ‖(((0 : Fin m → ℝ), p.2) : Coord m)‖ ≤ 1 * ‖p‖ :=
                  mul_le_mul ht.2 (norm_zero_snd_le p) (norm_nonneg _) zero_le_one
              _ = ‖p‖ := one_mul _
        _ = 2 * ‖p‖ := by ring
    have hρ₁A : ρ₁ ≤ ρA := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hA_sub_A0 : ∀ q ∈ Metric.ball (0 : Coord m) ρA,
      ‖A q - A 0‖ ≤ (‖fderiv ℝ A 0‖ + KA * ρA) * ‖q‖ := by
    intro q hq
    have hq_lt : ‖q‖ < ρA := by simpa [Metric.mem_ball, dist_zero_right] using hq
    calc ‖A q - A 0‖
        = ‖(A q - A 0 - fderiv ℝ A 0 q) + fderiv ℝ A 0 q‖ := by abel_nf
      _ ≤ ‖A q - A 0 - fderiv ℝ A 0 q‖ + ‖fderiv ℝ A 0 q‖ := norm_add_le _ _
      _ ≤ KA * ‖q‖ ^ 2 + ‖fderiv ℝ A 0‖ * ‖q‖ :=
          add_le_add (hA_tay q hq) ((fderiv ℝ A 0).le_opNorm q)
      _ ≤ KA * (ρA * ‖q‖) + ‖fderiv ℝ A 0‖ * ‖q‖ := by
          refine add_le_add ?_ le_rfl
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq_lt.le (norm_nonneg q)) hKA
      _ = (‖fderiv ℝ A 0‖ + KA * ρA) * ‖q‖ := by ring
  refine ⟨{
    ρ₀ := ρ₀
    ρA := ρA
    KA := KA
    Kσ := 4 * KΦ + KΨ
    LA := ‖fderiv ℝ A 0‖ + KA * ρA
    MA := ‖A 0‖ + (‖fderiv ℝ A 0‖ + KA * ρA) * ρA
    hρ₀_pos := hρ₀_pos
    hρ₀_le1 := hρ₀_le1
    hKA := hKA
    hKσ := by positivity
    hLA := by positivity
    hMA := by positivity
    hinv_p := fun p hp => by
      have hp_lt : ‖p‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
      have hp_inv : p ∈ Metric.ball (0 : Coord m) ρinv := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ρ₁ ≤ ρinv := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      exact (hρinv hp_inv).1
    hΦ_diff_tΨ := fun p hp t ht => hΦ_diff (t • Ψ p) (htΨ_mem p hp t ht)
    hΦ_fd_cont_tΨ := fun p hp =>
      (hΦ_fd_cont.comp (continuous_id.smul continuous_const).continuousOn
        (fun t ht => htΨ_mem p hp t ht)).clm_apply continuousOn_const
    hσ_sub_le := hσ_sub_le
    hσ_norm_le := hσ_norm_le
    hderiv_σ_eq := hderiv_σ_eq
    hderiv_σ_sub_le := hderiv_σ_sub_le
    hderiv_σ_norm_le := hderiv_σ_norm_le
    hσ_mem_A := hσ_mem_A
    hγ₁_mem_A := hγ₁_mem_A
    hγ₂_mem_A := hγ₂_mem_A
    hA_tay := hA_tay
    hA_sub_A0 := hA_sub_A0
    hA_norm_le := fun q hq => by
      have hq_lt : ‖q‖ < ρA := by simpa [Metric.mem_ball, dist_zero_right] using hq
      calc ‖A q‖ = ‖A 0 + (A q - A 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖A 0‖ + ‖A q - A 0‖ := norm_add_le _ _
        _ ≤ ‖A 0‖ + (‖fderiv ℝ A 0‖ + KA * ρA) * ‖q‖ := add_le_add le_rfl (hA_sub_A0 q hq)
        _ ≤ ‖A 0‖ + (‖fderiv ℝ A 0‖ + KA * ρA) * ρA :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_lt.le (by positivity))
    hB₁_cont := fun p hp => by
      have hγc : ContinuousOn (gamma1 p.1) (Icc (0 : ℝ) 1) :=
        ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
      have hAc : ContinuousOn (fun t => A (gamma1 p.1 t)) (Icc (0 : ℝ) 1) :=
        hA_cont.comp hγc (fun t ht => hγ₁_mem_A p hp t ht)
      exact (hAc.clm_apply (continuousOn_const (c := (p.1, (0 : ℝ))))).congr
        (fun t _ => by simp [deriv_gamma1])
    hB₂_cont := fun p hp => by
      have hγc : ContinuousOn (gamma2 p.1 p.2) (Icc (0 : ℝ) 1) :=
        (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
      have hAc : ContinuousOn (fun t => A (gamma2 p.1 p.2 t)) (Icc (0 : ℝ) 1) :=
        hA_cont.comp hγc (fun t ht => hγ₂_mem_A p hp t ht)
      exact (hAc.clm_apply (continuousOn_const (c := ((0 : Fin m → ℝ), p.2)))).congr
        (fun t _ => by simp [deriv_gamma2])
    hBσ_cont := fun p hp => by
      have hlin : ContinuousOn (fun t : ℝ => t • Ψ p) (Icc (0 : ℝ) 1) :=
        (continuous_id.smul continuous_const).continuousOn
      have hσc : ContinuousOn (radialGeodesic Φ Ψ p) (Icc (0 : ℝ) 1) :=
        hΦ_cont.comp hlin (fun t ht => htΨ_mem p hp t ht)
      have hAc : ContinuousOn (fun t => A (radialGeodesic Φ Ψ p t)) (Icc (0 : ℝ) 1) :=
        hA_cont.comp hσc (fun t ht => hσ_mem_A p hp t ht)
      have hdc : ContinuousOn (fun t => fderiv ℝ Φ (t • Ψ p) (Ψ p)) (Icc (0 : ℝ) 1) :=
        (hΦ_fd_cont.comp hlin (fun t ht => htΨ_mem p hp t ht)).clm_apply continuousOn_const
      exact (hAc.clm_apply hdc).congr (fun t ht => by simp [hderiv_σ_eq p hp t ht])
  }⟩

/-- Second-order approximation for radial parallel transport `F = dysonSol (Bσ p) 1`. -/
private lemma radial_approx_err {m r : ℕ} {Φ Ψ : Coord m → Coord m}
    {A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ}
    (hΦ0 : Φ 0 = 0) (D : LocalData Φ Ψ A)
    {p : Coord m} (hp : p ∈ Metric.ball (0 : Coord m) D.ρ₀) :
    let Bσ := fun t => A (radialGeodesic Φ Ψ p t) (deriv (radialGeodesic Φ Ψ p) t)
    let E_exp := Real.exp (3 * D.MA * D.ρ₀)
    ‖dysonSol Bσ 1 -
      (1 - A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p + (1 / 2 : ℝ) • (A 0 p * A 0 p))‖ ≤
      ((3 * D.MA) ^ 3 * E_exp + (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) +
        2 * (3 * D.MA + ‖A 0‖) * (‖A 0‖ * D.Kσ + 9 * D.LA)) * ‖p‖ ^ 3 := by
  intro Bσ E_exp
  have hKA := D.hKA
  have hKσ := D.hKσ
  have hLA := D.hLA
  have hMA := D.hMA
  have hρ₀_pos := D.hρ₀_pos
  have hp_lt : ‖p‖ < D.ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg p
  have hcσ : ContinuousOn Bσ (Icc (0 : ℝ) 1) := D.hBσ_cont p hp
  have hBσ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖Bσ t‖ ≤ (3 * D.MA) * ‖p‖ := by
    intro t ht
    calc ‖Bσ t‖
        ≤ ‖A (radialGeodesic Φ Ψ p t)‖ * ‖deriv (radialGeodesic Φ Ψ p) t‖ := (A _).le_opNorm _
      _ ≤ D.MA * (3 * ‖p‖) :=
          mul_le_mul (D.hA_norm_le _ (D.hσ_mem_A p hp t ht)) (D.hderiv_σ_norm_le p hp t ht)
            (norm_nonneg _) D.hMA
      _ = (3 * D.MA) * ‖p‖ := by ring
  have hrem' : ‖dysonSol Bσ 1 - (1 + dysonIter Bσ 1 1 + dysonIter Bσ 2 1)‖ ≤
      (3 * D.MA) ^ 3 * E_exp * ‖p‖ ^ 3 := by
    have hrem := dysonSol_second_order_rem hcσ (by positivity) hBσ_le
    have hexp_le : Real.exp (3 * D.MA * ‖p‖) ≤ E_exp :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp_lt.le (by positivity))
    calc ‖dysonSol Bσ 1 - (1 + dysonIter Bσ 1 1 + dysonIter Bσ 2 1)‖
        ≤ (3 * D.MA * ‖p‖) ^ 3 * Real.exp (3 * D.MA * ‖p‖) := hrem
      _ ≤ (3 * D.MA * ‖p‖) ^ 3 * E_exp :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by positivity) 3)
      _ = (3 * D.MA) ^ 3 * E_exp * ‖p‖ ^ 3 := by ring
  have hiter1 : ‖dysonIter Bσ 1 1 - (-A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p)‖ ≤
      (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) * ‖p‖ ^ 3 := by
    rw [dysonIter_one_eq]
    have hrew : -(∫ t in (0 : ℝ)..1, Bσ t) - (-A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p) =
        -((∫ t in (0 : ℝ)..1, Bσ t) - (A 0 p + (1 / 2 : ℝ) • fderiv ℝ A 0 p p)) := by abel
    rw [hrew, norm_neg]
    have hcont_d : ContinuousOn (fun t => A 0 (deriv (radialGeodesic Φ Ψ p) t)) (Icc (0 : ℝ) 1) :=
      ((A 0).continuous.comp_continuousOn (D.hΦ_fd_cont_tΨ p hp)).congr
        (fun t ht => by simp [D.hderiv_σ_eq p hp t ht])
    have hIntA0 : IntervalIntegrable (fun t => A 0 (deriv (radialGeodesic Φ Ψ p) t)) volume 0 1 :=
      hcont_d.intervalIntegrable_of_Icc (by norm_num)
    have hFTC : ∫ t in (0 : ℝ)..1, A 0 (deriv (radialGeodesic Φ Ψ p) t) = A 0 p := by
      have hderiv_A0 : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => A 0 (radialGeodesic Φ Ψ p s))
            (A 0 (deriv (radialGeodesic Φ Ψ p) t)) t := by
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have h1 := hasDerivAt_radialGeodesic (D.hΦ_diff_tΨ p hp t ht)
        rw [D.hderiv_σ_eq p hp t ht]
        exact (A 0).hasFDerivAt.comp_hasDerivAt t h1
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_A0 hIntA0
      simpa [radialGeodesic, hΦ0, D.hinv_p p hp] using h1
    have hhalf : ∫ t in (0 : ℝ)..1, t • fderiv ℝ A 0 p p = (1 / 2 : ℝ) • fderiv ℝ A 0 p p :=
      integral_id_smul_zero_one _
    have hIntH : IntervalIntegrable (fun t : ℝ => t • fderiv ℝ A 0 p p) volume 0 1 :=
      (continuous_id.smul continuous_const).intervalIntegrable 0 1
    rw [← hFTC, ← hhalf, ← intervalIntegral.integral_add hIntA0 hIntH,
      ← intervalIntegral.integral_sub (hcσ.intervalIntegrable_of_Icc (by norm_num)) (hIntA0.add hIntH)]
    have hpt : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖Bσ t - (A 0 (deriv (radialGeodesic Φ Ψ p) t) + t • fderiv ℝ A 0 p p)‖ ≤
          (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) * ‖p‖ ^ 3 := by
      intro t ht
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      let q := radialGeodesic Φ Ψ p t
      let v := deriv (radialGeodesic Φ Ψ p) t
      have hsplit : Bσ t - (A 0 v + t • fderiv ℝ A 0 p p) =
          (A q - A 0 - fderiv ℝ A 0 q) v +
          fderiv ℝ A 0 (q - t • p) v +
          fderiv ℝ A 0 (t • p) (v - p) := by
        simp only [Bσ, q, v, FunLike.coe_sub, Pi.sub_apply, map_sub, map_smul,
          FunLike.coe_smul, Pi.smul_apply]
        abel
      rw [hsplit]
      have h1 : ‖(A q - A 0 - fderiv ℝ A 0 q) v‖ ≤ 27 * D.KA * ‖p‖ ^ 3 := by
        calc ‖(A q - A 0 - fderiv ℝ A 0 q) v‖
            ≤ ‖A q - A 0 - fderiv ℝ A 0 q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D.KA * ‖q‖ ^ 2) * (3 * ‖p‖) :=
              mul_le_mul (D.hA_tay q (D.hσ_mem_A p hp t htI)) (D.hderiv_σ_norm_le p hp t htI)
                (norm_nonneg _) (mul_nonneg D.hKA (sq_nonneg _))
          _ ≤ (D.KA * (3 * ‖p‖) ^ 2) * (3 * ‖p‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (D.hσ_norm_le p hp t htI) 2) D.hKA) (by linarith)
          _ = 27 * D.KA * ‖p‖ ^ 3 := by ring
      have h2 : ‖fderiv ℝ A 0 (q - t • p) v‖ ≤ 3 * ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 := by
        calc ‖fderiv ℝ A 0 (q - t • p) v‖
            ≤ ‖fderiv ℝ A 0 (q - t • p)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ A 0‖ * ‖q - t • p‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ A 0).le_opNorm _) (norm_nonneg _)
          _ ≤ (‖fderiv ℝ A 0‖ * (D.Kσ * ‖p‖ ^ 2)) * (3 * ‖p‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (D.hσ_sub_le p hp t htI)
                (norm_nonneg (fderiv ℝ A 0)))
                (D.hderiv_σ_norm_le p hp t htI) (norm_nonneg _)
                (mul_nonneg (norm_nonneg (fderiv ℝ A 0)) (by positivity))
          _ = 3 * ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 := by ring
      have h3 : ‖fderiv ℝ A 0 (t • p) (v - p)‖ ≤ ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 := by
        have htp : ‖t • p‖ ≤ ‖p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1]
          calc t * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right htI.2 hp_nn
            _ = ‖p‖ := one_mul _
        calc ‖fderiv ℝ A 0 (t • p) (v - p)‖
            ≤ ‖fderiv ℝ A 0 (t • p)‖ * ‖v - p‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ A 0‖ * ‖t • p‖) * ‖v - p‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ A 0).le_opNorm _) (norm_nonneg _)
          _ ≤ (‖fderiv ℝ A 0‖ * ‖p‖) * (D.Kσ * ‖p‖ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htp (norm_nonneg (fderiv ℝ A 0)))
                (D.hderiv_σ_sub_le p hp t htI) (norm_nonneg _)
                (mul_nonneg (norm_nonneg (fderiv ℝ A 0)) hp_nn)
          _ = ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 := by ring
      have hnn : 0 ≤ ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 := by positivity
      calc ‖(A q - A 0 - fderiv ℝ A 0 q) v + fderiv ℝ A 0 (q - t • p) v +
              fderiv ℝ A 0 (t • p) (v - p)‖
          ≤ ‖(A q - A 0 - fderiv ℝ A 0 q) v‖ + ‖fderiv ℝ A 0 (q - t • p) v‖ +
            ‖fderiv ℝ A 0 (t • p) (v - p)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 27 * D.KA * ‖p‖ ^ 3 + 3 * ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 +
            ‖fderiv ℝ A 0‖ * D.Kσ * ‖p‖ ^ 3 := add_le_add (add_le_add h1 h2) h3
        _ ≤ (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) * ‖p‖ ^ 3 := by linarith
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hiter2 : ‖dysonIter Bσ 2 1 - (1 / 2 : ℝ) • (A 0 p * A 0 p)‖ ≤
      2 * (3 * D.MA + ‖A 0‖) * (‖A 0‖ * D.Kσ + 9 * D.LA) * ‖p‖ ^ 3 := by
    have hBσ_diff : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖Bσ t - A 0 p‖ ≤ (‖A 0‖ * D.Kσ + 9 * D.LA) * ‖p‖ ^ 2 := by
      intro t ht
      let q := radialGeodesic Φ Ψ p t
      let v := deriv (radialGeodesic Φ Ψ p) t
      have hsp : Bσ t - A 0 p = A 0 (v - p) + (A q - A 0) v := by
        simp only [Bσ, q, v, map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
      rw [hsp]
      calc ‖A 0 (v - p) + (A q - A 0) v‖
          ≤ ‖A 0 (v - p)‖ + ‖(A q - A 0) v‖ := norm_add_le _ _
        _ ≤ ‖A 0‖ * ‖v - p‖ + ‖A q - A 0‖ * ‖v‖ :=
            add_le_add ((A 0).le_opNorm _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ ‖A 0‖ * (D.Kσ * ‖p‖ ^ 2) + (D.LA * (3 * ‖p‖)) * (3 * ‖p‖) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (D.hderiv_σ_sub_le p hp t ht) (norm_nonneg _)) ?_
            have hAq : ‖A q - A 0‖ ≤ D.LA * (3 * ‖p‖) :=
              (D.hA_sub_A0 q (D.hσ_mem_A p hp t ht)).trans
                (mul_le_mul_of_nonneg_left (D.hσ_norm_le p hp t ht) D.hLA)
            exact mul_le_mul hAq (D.hderiv_σ_norm_le p hp t ht) (norm_nonneg _) (by positivity)
        _ = (‖A 0‖ * D.Kσ + 9 * D.LA) * ‖p‖ ^ 2 := by ring
    have h1 := norm_dysonIter_two_sub_half_sq hcσ (C₀ := A 0 p)
      (M₁ := (3 * D.MA + ‖A 0‖) * ‖p‖) (M₂ := (‖A 0‖ * D.Kσ + 9 * D.LA) * ‖p‖ ^ 2)
      (by positivity) (by positivity)
      (fun t ht => (hBσ_le t ht).trans (by nlinarith [norm_nonneg (A 0), hp_nn]))
      (((A 0).le_opNorm p).trans (by nlinarith [D.hMA, hp_nn]))
      hBσ_diff
    exact h1.trans_eq (by ring)
  have htot : dysonSol Bσ 1 - (1 - A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p + (1 / 2 : ℝ) • (A 0 p * A 0 p)) =
      (dysonSol Bσ 1 - (1 + dysonIter Bσ 1 1 + dysonIter Bσ 2 1)) +
      (dysonIter Bσ 1 1 - (-A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p)) +
      (dysonIter Bσ 2 1 - (1 / 2 : ℝ) • (A 0 p * A 0 p)) := by abel
  rw [htot]
  calc ‖(dysonSol Bσ 1 - (1 + dysonIter Bσ 1 1 + dysonIter Bσ 2 1)) +
          (dysonIter Bσ 1 1 - (-A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p)) +
          (dysonIter Bσ 2 1 - (1 / 2 : ℝ) • (A 0 p * A 0 p))‖
      ≤ ‖dysonSol Bσ 1 - (1 + dysonIter Bσ 1 1 + dysonIter Bσ 2 1)‖ +
        ‖dysonIter Bσ 1 1 - (-A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p)‖ +
        ‖dysonIter Bσ 2 1 - (1 / 2 : ℝ) • (A 0 p * A 0 p)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (3 * D.MA) ^ 3 * E_exp * ‖p‖ ^ 3 +
        (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) * ‖p‖ ^ 3 +
        2 * (3 * D.MA + ‖A 0‖) * (‖A 0‖ * D.Kσ + 9 * D.LA) * ‖p‖ ^ 3 :=
        add_le_add (add_le_add hrem' hiter1) hiter2
    _ = ((3 * D.MA) ^ 3 * E_exp + (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) +
        2 * (3 * D.MA + ‖A 0‖) * (‖A 0‖ * D.Kσ + 9 * D.LA)) * ‖p‖ ^ 3 := by ring

/-- Second-order approximation for boundary parallel transport `G₁ = dysonSol (B₁ p) 1`. -/
private lemma gamma1_approx_err {m r : ℕ} {Φ Ψ : Coord m → Coord m}
    {A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ}
    (D : LocalData Φ Ψ A)
    {p : Coord m} (hp : p ∈ Metric.ball (0 : Coord m) D.ρ₀) :
    let w₁ : Coord m := (p.1, 0)
    let B₁ := fun t => A (gamma1 p.1 t) (deriv (gamma1 p.1) t)
    let E_exp := Real.exp (3 * D.MA * D.ρ₀)
    ‖dysonSol B₁ 1 -
      (1 - A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁ + (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁))‖ ≤
      (D.MA ^ 3 * E_exp + D.KA + 2 * (D.MA + ‖A 0‖) * D.LA) * ‖p‖ ^ 3 := by
  intro w₁ B₁ E_exp
  have hKA := D.hKA
  have hLA := D.hLA
  have hMA := D.hMA
  have hρ₀_pos := D.hρ₀_pos
  have hp_lt : ‖p‖ < D.ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg p
  have hw₁_le : ‖w₁‖ ≤ ‖p‖ := norm_fst_zero_le p
  have hc1 : ContinuousOn B₁ (Icc (0 : ℝ) 1) := D.hB₁_cont p hp
  have hB₁_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖B₁ t‖ ≤ D.MA * ‖p‖ := by
    intro t ht
    simp only [B₁, deriv_gamma1]
    calc ‖A (gamma1 p.1 t) w₁‖ ≤ ‖A (gamma1 p.1 t)‖ * ‖w₁‖ := (A _).le_opNorm _
      _ ≤ D.MA * ‖p‖ := mul_le_mul (D.hA_norm_le _ (D.hγ₁_mem_A p hp t ht)) hw₁_le
          (norm_nonneg _) D.hMA
  have hrem' : ‖dysonSol B₁ 1 - (1 + dysonIter B₁ 1 1 + dysonIter B₁ 2 1)‖ ≤
      D.MA ^ 3 * E_exp * ‖p‖ ^ 3 := by
    have hrem := dysonSol_second_order_rem hc1 (mul_nonneg D.hMA hp_nn) hB₁_le
    have hexp_le : Real.exp (D.MA * ‖p‖) ≤ E_exp :=
      Real.exp_le_exp.2 (by nlinarith [D.hMA, hp_lt.le, hp_nn])
    calc ‖dysonSol B₁ 1 - (1 + dysonIter B₁ 1 1 + dysonIter B₁ 2 1)‖
        ≤ (D.MA * ‖p‖) ^ 3 * Real.exp (D.MA * ‖p‖) := hrem
      _ ≤ (D.MA * ‖p‖) ^ 3 * E_exp :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (mul_nonneg D.hMA hp_nn) 3)
      _ = D.MA ^ 3 * E_exp * ‖p‖ ^ 3 := by ring
  have hiter1 : ‖dysonIter B₁ 1 1 - (-A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁)‖ ≤
      D.KA * ‖p‖ ^ 3 := by
    rw [dysonIter_one_eq]
    have hrew : -(∫ t in (0 : ℝ)..1, B₁ t) - (-A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁) =
        -((∫ t in (0 : ℝ)..1, B₁ t) - (A 0 w₁ + (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁)) := by abel
    rw [hrew, norm_neg]
    have hsub_int : (∫ t in (0 : ℝ)..1, B₁ t) - (A 0 w₁ + (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁) =
        ∫ t in (0 : ℝ)..1, (B₁ t - (A 0 w₁ + t • fderiv ℝ A 0 w₁ w₁)) := by
      have hIntC : IntervalIntegrable (fun _t : ℝ => A 0 w₁) MeasureTheory.volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hIntS : IntervalIntegrable (fun t : ℝ => t • fderiv ℝ A 0 w₁ w₁) MeasureTheory.volume 0 1 :=
        (continuous_id.smul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc (by norm_num))
        (hIntC.add hIntS),
        intervalIntegral.integral_add hIntC hIntS,
        intervalIntegral.integral_const, integral_id_smul_zero_one]
      simp
    rw [hsub_int]
    have hpt : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖B₁ t - (A 0 w₁ + t • fderiv ℝ A 0 w₁ w₁)‖ ≤ D.KA * ‖p‖ ^ 3 := by
      intro t ht
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hγeq : gamma1 p.1 t = t • w₁ := by ext <;> simp [gamma1, w₁]
      have hsp : B₁ t - (A 0 w₁ + t • fderiv ℝ A 0 w₁ w₁) =
          (A (t • w₁) - A 0 - fderiv ℝ A 0 (t • w₁)) w₁ := by
        simp only [B₁, deriv_gamma1, hγeq, FunLike.coe_sub, Pi.sub_apply, map_smul,
          FunLike.coe_smul, Pi.smul_apply, w₁]
        abel
      rw [hsp]
      have htw_le : ‖t • w₁‖ ≤ ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1]
        calc t * ‖w₁‖ ≤ 1 * ‖p‖ := mul_le_mul htI.2 hw₁_le (norm_nonneg _) zero_le_one
          _ = ‖p‖ := one_mul _
      calc ‖(A (t • w₁) - A 0 - fderiv ℝ A 0 (t • w₁)) w₁‖
          ≤ ‖A (t • w₁) - A 0 - fderiv ℝ A 0 (t • w₁)‖ * ‖w₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D.KA * ‖t • w₁‖ ^ 2) * ‖p‖ := by
            have hmem : t • w₁ ∈ Metric.ball (0 : Coord m) D.ρA := by
              rw [← hγeq]; exact D.hγ₁_mem_A p hp t htI
            exact mul_le_mul (D.hA_tay _ hmem) hw₁_le (norm_nonneg _)
              (mul_nonneg D.hKA (sq_nonneg _))
        _ ≤ (D.KA * ‖p‖ ^ 2) * ‖p‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htw_le 2) D.hKA) hp_nn
        _ = D.KA * ‖p‖ ^ 3 := by ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hiter2 : ‖dysonIter B₁ 2 1 - (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁)‖ ≤
      2 * (D.MA + ‖A 0‖) * D.LA * ‖p‖ ^ 3 := by
    have hdiff1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖B₁ t - A 0 w₁‖ ≤ D.LA * ‖p‖ ^ 2 := by
      intro t ht
      have hγeq : gamma1 p.1 t = t • w₁ := by ext <;> simp [gamma1, w₁]
      have hsp : B₁ t - A 0 w₁ = (A (gamma1 p.1 t) - A 0) w₁ := by
        simp [B₁, deriv_gamma1, w₁]
      rw [hsp]
      have htw_le : ‖gamma1 p.1 t‖ ≤ ‖p‖ := by
        rw [hγeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖w₁‖ ≤ 1 * ‖p‖ := mul_le_mul ht.2 hw₁_le (norm_nonneg _) zero_le_one
          _ = ‖p‖ := one_mul _
      calc ‖(A (gamma1 p.1 t) - A 0) w₁‖
          ≤ ‖A (gamma1 p.1 t) - A 0‖ * ‖w₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D.LA * ‖gamma1 p.1 t‖) * ‖p‖ :=
            mul_le_mul (D.hA_sub_A0 _ (D.hγ₁_mem_A p hp t ht)) hw₁_le (norm_nonneg _) (by positivity)
        _ ≤ (D.LA * ‖p‖) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htw_le D.hLA) hp_nn
        _ = D.LA * ‖p‖ ^ 2 := by ring
    have h1 := norm_dysonIter_two_sub_half_sq hc1 (C₀ := A 0 w₁)
      (M₁ := (D.MA + ‖A 0‖) * ‖p‖) (M₂ := D.LA * ‖p‖ ^ 2)
      (by positivity) (by positivity)
      (fun t ht => (hB₁_le t ht).trans (by nlinarith [norm_nonneg (A 0), hp_nn]))
      (((A 0).le_opNorm w₁).trans (by nlinarith [D.hMA, hw₁_le, norm_nonneg (A 0), hp_nn]))
      hdiff1
    exact h1.trans_eq (by ring)
  have htot : dysonSol B₁ 1 - (1 - A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁ + (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁)) =
      (dysonSol B₁ 1 - (1 + dysonIter B₁ 1 1 + dysonIter B₁ 2 1)) +
      (dysonIter B₁ 1 1 - (-A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁)) +
      (dysonIter B₁ 2 1 - (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁)) := by abel
  rw [htot]
  calc ‖(dysonSol B₁ 1 - (1 + dysonIter B₁ 1 1 + dysonIter B₁ 2 1)) +
          (dysonIter B₁ 1 1 - (-A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁)) +
          (dysonIter B₁ 2 1 - (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁))‖
      ≤ ‖dysonSol B₁ 1 - (1 + dysonIter B₁ 1 1 + dysonIter B₁ 2 1)‖ +
        ‖dysonIter B₁ 1 1 - (-A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁)‖ +
        ‖dysonIter B₁ 2 1 - (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ D.MA ^ 3 * E_exp * ‖p‖ ^ 3 + D.KA * ‖p‖ ^ 3 + 2 * (D.MA + ‖A 0‖) * D.LA * ‖p‖ ^ 3 :=
        add_le_add (add_le_add hrem' hiter1) hiter2
    _ = (D.MA ^ 3 * E_exp + D.KA + 2 * (D.MA + ‖A 0‖) * D.LA) * ‖p‖ ^ 3 := by ring

/-- Second-order approximation for normal parallel transport `G₂_rel = dysonSol (B₂ p) 1`. -/
private lemma gamma2_approx_err {m r : ℕ} {Φ Ψ : Coord m → Coord m}
    {A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ}
    (D : LocalData Φ Ψ A)
    {p : Coord m} (hp : p ∈ Metric.ball (0 : Coord m) D.ρ₀) :
    let w₁ : Coord m := (p.1, 0)
    let w₂ : Coord m := (0, p.2)
    let B₂ := fun t => A (gamma2 p.1 p.2 t) (deriv (gamma2 p.1 p.2) t)
    let E_exp := Real.exp (3 * D.MA * D.ρ₀)
    ‖dysonSol B₂ 1 -
      (1 - A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂ +
        (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂))‖ ≤
      (D.MA ^ 3 * E_exp + 4 * D.KA + 2 * (D.MA + ‖A 0‖) * (2 * D.LA)) * ‖p‖ ^ 3 := by
  intro w₁ w₂ B₂ E_exp
  have hKA := D.hKA
  have hLA := D.hLA
  have hMA := D.hMA
  have hρ₀_pos := D.hρ₀_pos
  have hp_lt : ‖p‖ < D.ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg p
  have hw₁_le : ‖w₁‖ ≤ ‖p‖ := norm_fst_zero_le p
  have hw₂_le : ‖w₂‖ ≤ ‖p‖ := norm_zero_snd_le p
  have hc2 : ContinuousOn B₂ (Icc (0 : ℝ) 1) := D.hB₂_cont p hp
  have hB₂_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖B₂ t‖ ≤ D.MA * ‖p‖ := by
    intro t ht
    simp only [B₂, deriv_gamma2]
    calc ‖A (gamma2 p.1 p.2 t) w₂‖ ≤ ‖A (gamma2 p.1 p.2 t)‖ * ‖w₂‖ := (A _).le_opNorm _
      _ ≤ D.MA * ‖p‖ := mul_le_mul (D.hA_norm_le _ (D.hγ₂_mem_A p hp t ht)) hw₂_le
          (norm_nonneg _) D.hMA
  have hrem' : ‖dysonSol B₂ 1 - (1 + dysonIter B₂ 1 1 + dysonIter B₂ 2 1)‖ ≤
      D.MA ^ 3 * E_exp * ‖p‖ ^ 3 := by
    have hrem := dysonSol_second_order_rem hc2 (mul_nonneg D.hMA hp_nn) hB₂_le
    have hexp_le : Real.exp (D.MA * ‖p‖) ≤ E_exp :=
      Real.exp_le_exp.2 (by nlinarith [D.hMA, hp_lt.le, hp_nn])
    calc ‖dysonSol B₂ 1 - (1 + dysonIter B₂ 1 1 + dysonIter B₂ 2 1)‖
        ≤ (D.MA * ‖p‖) ^ 3 * Real.exp (D.MA * ‖p‖) := hrem
      _ ≤ (D.MA * ‖p‖) ^ 3 * E_exp :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (mul_nonneg D.hMA hp_nn) 3)
      _ = D.MA ^ 3 * E_exp * ‖p‖ ^ 3 := by ring
  have hiter1 : ‖dysonIter B₂ 1 1 -
      (-A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂)‖ ≤
      4 * D.KA * ‖p‖ ^ 3 := by
    rw [dysonIter_one_eq]
    have hrew : -(∫ t in (0 : ℝ)..1, B₂ t) -
        (-A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂) =
        -((∫ t in (0 : ℝ)..1, B₂ t) -
          ((A 0 w₂ + fderiv ℝ A 0 w₁ w₂) + (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂)) := by abel
    rw [hrew, norm_neg]
    have hsub_int : (∫ t in (0 : ℝ)..1, B₂ t) -
        ((A 0 w₂ + fderiv ℝ A 0 w₁ w₂) + (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂) =
        ∫ t in (0 : ℝ)..1, (B₂ t - ((A 0 w₂ + fderiv ℝ A 0 w₁ w₂) + t • fderiv ℝ A 0 w₂ w₂)) := by
      have hIntC : IntervalIntegrable (fun _t : ℝ => A 0 w₂ + fderiv ℝ A 0 w₁ w₂)
          MeasureTheory.volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hIntS : IntervalIntegrable (fun t : ℝ => t • fderiv ℝ A 0 w₂ w₂)
          MeasureTheory.volume 0 1 :=
        (continuous_id.smul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (hc2.intervalIntegrable_of_Icc (by norm_num))
        (hIntC.add hIntS),
        intervalIntegral.integral_add hIntC hIntS,
        intervalIntegral.integral_const, integral_id_smul_zero_one]
      simp
    rw [hsub_int]
    have hpt : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖B₂ t - ((A 0 w₂ + fderiv ℝ A 0 w₁ w₂) + t • fderiv ℝ A 0 w₂ w₂)‖ ≤
          4 * D.KA * ‖p‖ ^ 3 := by
      intro t ht
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hγeq : gamma2 p.1 p.2 t = w₁ + t • w₂ := by ext <;> simp [gamma2, w₁, w₂]
      have hsp : B₂ t - ((A 0 w₂ + fderiv ℝ A 0 w₁ w₂) + t • fderiv ℝ A 0 w₂ w₂) =
          (A (w₁ + t • w₂) - A 0 - fderiv ℝ A 0 (w₁ + t • w₂)) w₂ := by
        simp only [B₂, deriv_gamma2, hγeq, FunLike.coe_sub, Pi.sub_apply, map_add,
          map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, w₂]
        abel
      rw [hsp]
      have hq_le : ‖w₁ + t • w₂‖ ≤ 2 * ‖p‖ := by
        calc ‖w₁ + t • w₂‖ ≤ ‖w₁‖ + ‖t • w₂‖ := norm_add_le _ _
          _ ≤ ‖p‖ + ‖p‖ := by
              refine add_le_add hw₁_le ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1]
              calc t * ‖w₂‖ ≤ 1 * ‖p‖ := mul_le_mul htI.2 hw₂_le (norm_nonneg _) zero_le_one
                _ = ‖p‖ := one_mul _
          _ = 2 * ‖p‖ := by ring
      calc ‖(A (w₁ + t • w₂) - A 0 - fderiv ℝ A 0 (w₁ + t • w₂)) w₂‖
          ≤ ‖A (w₁ + t • w₂) - A 0 - fderiv ℝ A 0 (w₁ + t • w₂)‖ * ‖w₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D.KA * ‖w₁ + t • w₂‖ ^ 2) * ‖p‖ := by
            have hmem : w₁ + t • w₂ ∈ Metric.ball (0 : Coord m) D.ρA := by
              rw [← hγeq]; exact D.hγ₂_mem_A p hp t htI
            exact mul_le_mul (D.hA_tay _ hmem) hw₂_le (norm_nonneg _)
              (mul_nonneg D.hKA (sq_nonneg _))
        _ ≤ (D.KA * (2 * ‖p‖) ^ 2) * ‖p‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_le 2) D.hKA) hp_nn
        _ = 4 * D.KA * ‖p‖ ^ 3 := by ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hiter2 : ‖dysonIter B₂ 2 1 - (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂)‖ ≤
      2 * (D.MA + ‖A 0‖) * (2 * D.LA) * ‖p‖ ^ 3 := by
    have hdiff2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖B₂ t - A 0 w₂‖ ≤ 2 * D.LA * ‖p‖ ^ 2 := by
      intro t ht
      have hγeq : gamma2 p.1 p.2 t = w₁ + t • w₂ := by ext <;> simp [gamma2, w₁, w₂]
      have hsp : B₂ t - A 0 w₂ = (A (gamma2 p.1 p.2 t) - A 0) w₂ := by
        simp [B₂, deriv_gamma2, w₂]
      rw [hsp]
      have hq_le : ‖gamma2 p.1 p.2 t‖ ≤ 2 * ‖p‖ := by
        rw [hγeq]
        calc ‖w₁ + t • w₂‖ ≤ ‖w₁‖ + ‖t • w₂‖ := norm_add_le _ _
          _ ≤ ‖p‖ + ‖p‖ := by
              refine add_le_add hw₁_le ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
              calc t * ‖w₂‖ ≤ 1 * ‖p‖ := mul_le_mul ht.2 hw₂_le (norm_nonneg _) zero_le_one
                _ = ‖p‖ := one_mul _
          _ = 2 * ‖p‖ := by ring
      calc ‖(A (gamma2 p.1 p.2 t) - A 0) w₂‖
          ≤ ‖A (gamma2 p.1 p.2 t) - A 0‖ * ‖w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D.LA * ‖gamma2 p.1 p.2 t‖) * ‖p‖ :=
            mul_le_mul (D.hA_sub_A0 _ (D.hγ₂_mem_A p hp t ht)) hw₂_le (norm_nonneg _) (by positivity)
        _ ≤ (D.LA * (2 * ‖p‖)) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le D.hLA) hp_nn
        _ = 2 * D.LA * ‖p‖ ^ 2 := by ring
    have h1 := norm_dysonIter_two_sub_half_sq hc2 (C₀ := A 0 w₂)
      (M₁ := (D.MA + ‖A 0‖) * ‖p‖) (M₂ := 2 * D.LA * ‖p‖ ^ 2)
      (by positivity) (by positivity)
      (fun t ht => (hB₂_le t ht).trans (by nlinarith [norm_nonneg (A 0), hp_nn]))
      (((A 0).le_opNorm w₂).trans (by nlinarith [D.hMA, hw₂_le, norm_nonneg (A 0), hp_nn]))
      hdiff2
    exact h1.trans_eq (by ring)
  have htot : dysonSol B₂ 1 -
      (1 - A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂ +
        (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂)) =
      (dysonSol B₂ 1 - (1 + dysonIter B₂ 1 1 + dysonIter B₂ 2 1)) +
      (dysonIter B₂ 1 1 - (-A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂)) +
      (dysonIter B₂ 2 1 - (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂)) := by abel
  rw [htot]
  calc ‖(dysonSol B₂ 1 - (1 + dysonIter B₂ 1 1 + dysonIter B₂ 2 1)) +
          (dysonIter B₂ 1 1 - (-A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂)) +
          (dysonIter B₂ 2 1 - (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂))‖
      ≤ ‖dysonSol B₂ 1 - (1 + dysonIter B₂ 1 1 + dysonIter B₂ 2 1)‖ +
        ‖dysonIter B₂ 1 1 - (-A 0 w₂ - fderiv ℝ A 0 w₁ w₂ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂)‖ +
        ‖dysonIter B₂ 2 1 - (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ D.MA ^ 3 * E_exp * ‖p‖ ^ 3 + 4 * D.KA * ‖p‖ ^ 3 +
        2 * (D.MA + ‖A 0‖) * (2 * D.LA) * ‖p‖ ^ 3 :=
        add_le_add (add_le_add hrem' hiter1) hiter2
    _ = (D.MA ^ 3 * E_exp + 4 * D.KA + 2 * (D.MA + ‖A 0‖) * (2 * D.LA)) * ‖p‖ ^ 3 := by ring

/-- Combine the three second-order Dyson approximations to obtain the `O(‖p‖^3)` expansion of `P`. -/
private lemma taylor_expansion_P {m r : ℕ} {Φ Ψ : Coord m → Coord m}
    {A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ}
    (hΦ0 : Φ 0 = 0) (D : LocalData Φ Ψ A) :
    let P : Coord m → Matrix (Fin r) (Fin r) ℂ := fun p =>
      (dysonAdj (fun t => A (gamma1 p.1 t) (deriv (gamma1 p.1) t)) 1 *
       dysonAdj (fun t => A (gamma2 p.1 p.2 t) (deriv (gamma2 p.1 p.2) t)) 1 *
       dysonSol (fun t => A (radialGeodesic Φ Ψ p t) (deriv (radialGeodesic Φ Ψ p) t)) 1).transpose
    (fun p : Coord m =>
      P p - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) •
        (curvatureAtZero A (p.1, 0) (0, 1)).transpose))
      =O[nhds (0 : Coord m)] (fun p : Coord m => ‖p‖ ^ 3) := by
  intro P
  have hKA := D.hKA
  have hKσ := D.hKσ
  have hLA := D.hLA
  have hMA := D.hMA
  have hρ₀_pos := D.hρ₀_pos
  rw [Asymptotics.isBigO_iff]
  let E_exp : ℝ := Real.exp (3 * D.MA * D.ρ₀)
  have hE_exp : 0 ≤ E_exp := (Real.exp_pos _).le
  let C_Frem : ℝ := (3 * D.MA) ^ 3 * E_exp + (27 * D.KA + 6 * ‖fderiv ℝ A 0‖ * D.Kσ) +
      2 * (3 * D.MA + ‖A 0‖) * (‖A 0‖ * D.Kσ + 9 * D.LA)
  have hC_Frem : 0 ≤ C_Frem := by positivity
  let C_G1rem : ℝ := D.MA ^ 3 * E_exp + D.KA + 2 * (D.MA + ‖A 0‖) * D.LA
  have hC_G1rem : 0 ≤ C_G1rem := by positivity
  let C_G2rem : ℝ := D.MA ^ 3 * E_exp + 4 * D.KA + 2 * (D.MA + ‖A 0‖) * (2 * D.LA)
  have hC_G2rem : 0 ≤ C_G2rem := by positivity
  let C_R1 : ℝ := (1 / 2) * ‖fderiv ℝ A 0‖ + (1 / 2) * ‖A 0‖ ^ 2
  have hC_R1 : 0 ≤ C_R1 := by positivity
  let C_R2 : ℝ := (3 / 2) * ‖fderiv ℝ A 0‖ + (1 / 2) * ‖A 0‖ ^ 2
  have hC_R2 : 0 ≤ C_R2 := by positivity
  let C_G1_bd : ℝ := 1 + ‖A 0‖ + C_R1
  have hC_G1_bd : 0 ≤ C_G1_bd := add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hC_R1
  let C_Q3 : ℝ := ‖A 0‖ * C_R1 + C_R2 * ‖A 0‖ + C_R2 * C_R1
  have hC_Q3 : 0 ≤ C_Q3 :=
    add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hC_R1) (mul_nonneg hC_R2 (norm_nonneg _)))
      (mul_nonneg hC_R2 hC_R1)
  let C_FG : ℝ := C_Frem + C_Q3 + C_G2rem * C_G1_bd + E_exp * C_G1rem
  have hC_FG : 0 ≤ C_FG :=
    add_nonneg (add_nonneg (add_nonneg hC_Frem hC_Q3) (mul_nonneg hC_G2rem hC_G1_bd))
      (mul_nonneg hE_exp hC_G1rem)
  let C_curv : ℝ := ‖fderiv ℝ A 0‖ + ‖A 0‖ ^ 2
  have hC_curv : 0 ≤ C_curv := by positivity
  let C_FG2 : ℝ := C_curv + C_FG
  have hC_FG2 : 0 ≤ C_FG2 := add_nonneg hC_curv hC_FG
  let C_Ginv : ℝ := (‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * (D.MA * D.ρ₀))) ^ 2
  have hC_Ginv : 0 ≤ C_Ginv := sq_nonneg _
  let C_1subG : ℝ := 2 * ‖A 0‖ + C_R1 + C_R2 + ‖A 0‖ ^ 2 + C_Q3 +
      C_G2rem * C_G1_bd + E_exp * C_G1rem
  have hC_1subG : 0 ≤ C_1subG :=
    add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hC_R1) hC_R2)
            (sq_nonneg _))
          hC_Q3)
        (mul_nonneg hC_G2rem hC_G1_bd))
      (mul_nonneg hE_exp hC_G1rem)
  let C_tot : ℝ := ‖transposeCLM r‖ * (C_FG + C_Ginv * C_1subG * C_FG2)
  refine ⟨C_tot, Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Coord m) D.hρ₀_pos) ?_⟩
  intro p hp
  have hp_lt : ‖p‖ < D.ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hp_le1 : ‖p‖ ≤ 1 := hp_lt.le.trans D.hρ₀_le1
  have hp_nn : 0 ≤ ‖p‖ := norm_nonneg p
  have hp_sq_le : ‖p‖ ^ 2 ≤ ‖p‖ := by
    simpa [sq] using mul_le_mul_of_nonneg_left hp_le1 hp_nn
  have hp_cu_le_sq : ‖p‖ ^ 3 ≤ ‖p‖ ^ 2 := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left hp_le1 (sq_nonneg ‖p‖)
  have hp_cu_le : ‖p‖ ^ 3 ≤ ‖p‖ := hp_cu_le_sq.trans hp_sq_le
  let B₁ := fun t => A (gamma1 p.1 t) (deriv (gamma1 p.1) t)
  let B₂ := fun t => A (gamma2 p.1 p.2 t) (deriv (gamma2 p.1 p.2) t)
  let Bσ := fun t => A (radialGeodesic Φ Ψ p t) (deriv (radialGeodesic Φ Ψ p) t)
  have hc1 : ContinuousOn B₁ (Icc (0 : ℝ) 1) := D.hB₁_cont p hp
  have hc2 : ContinuousOn B₂ (Icc (0 : ℝ) 1) := D.hB₂_cont p hp
  let w₁ : Coord m := (p.1, 0)
  let w₂ : Coord m := (0, p.2)
  have hw_sum : p = w₁ + w₂ := by ext <;> simp [w₁, w₂]
  have hw₁_le : ‖w₁‖ ≤ ‖p‖ := norm_fst_zero_le p
  have hw₂_le : ‖w₂‖ ≤ ‖p‖ := norm_zero_snd_le p
  have hB₁_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖B₁ t‖ ≤ D.MA * ‖p‖ := by
    intro t ht
    simp only [B₁, deriv_gamma1]
    calc ‖A (gamma1 p.1 t) w₁‖ ≤ ‖A (gamma1 p.1 t)‖ * ‖w₁‖ := (A _).le_opNorm _
      _ ≤ D.MA * ‖p‖ := mul_le_mul (D.hA_norm_le _ (D.hγ₁_mem_A p hp t ht)) hw₁_le
          (norm_nonneg _) D.hMA
  have hB₂_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖B₂ t‖ ≤ D.MA * ‖p‖ := by
    intro t ht
    simp only [B₂, deriv_gamma2]
    calc ‖A (gamma2 p.1 p.2 t) w₂‖ ≤ ‖A (gamma2 p.1 p.2 t)‖ * ‖w₂‖ := (A _).le_opNorm _
      _ ≤ D.MA * ‖p‖ := mul_le_mul (D.hA_norm_le _ (D.hγ₂_mem_A p hp t ht)) hw₂_le
          (norm_nonneg _) D.hMA
  let F_approx := 1 - A 0 p - (1 / 2 : ℝ) • fderiv ℝ A 0 p p + (1 / 2 : ℝ) • (A 0 p * A 0 p)
  let G1_approx := 1 - A 0 w₁ - (1 / 2 : ℝ) • fderiv ℝ A 0 w₁ w₁ + (1 / 2 : ℝ) • (A 0 w₁ * A 0 w₁)
  let G2_approx := 1 - A 0 w₂ - fderiv ℝ A 0 w₁ w₂ -
      (1 / 2 : ℝ) • fderiv ℝ A 0 w₂ w₂ + (1 / 2 : ℝ) • (A 0 w₂ * A 0 w₂)
  have hF_err : ‖dysonSol Bσ 1 - F_approx‖ ≤ C_Frem * ‖p‖ ^ 3 :=
    radial_approx_err hΦ0 D hp
  have hG1_err : ‖dysonSol B₁ 1 - G1_approx‖ ≤ C_G1rem * ‖p‖ ^ 3 :=
    gamma1_approx_err D hp
  have hG2_err : ‖dysonSol B₂ 1 - G2_approx‖ ≤ C_G2rem * ‖p‖ ^ 3 :=
    gamma2_approx_err D hp
  let X₁ := A 0 w₁
  let X₂ := A 0 w₂
  let D₁₁ := fderiv ℝ A 0 w₁ w₁
  let D₁₂ := fderiv ℝ A 0 w₁ w₂
  let D₂₁ := fderiv ℝ A 0 w₂ w₁
  let D₂₂ := fderiv ℝ A 0 w₂ w₂
  let R₁ := -(1 / 2 : ℝ) • D₁₁ + (1 / 2 : ℝ) • (X₁ * X₁)
  let R₂ := -D₁₂ - (1 / 2 : ℝ) • D₂₂ + (1 / 2 : ℝ) • (X₂ * X₂)
  have hX₁_le : ‖X₁‖ ≤ ‖A 0‖ * ‖p‖ :=
    ((A 0).le_opNorm w₁).trans (mul_le_mul_of_nonneg_left hw₁_le (norm_nonneg _))
  have hX₂_le : ‖X₂‖ ≤ ‖A 0‖ * ‖p‖ :=
    ((A 0).le_opNorm w₂).trans (mul_le_mul_of_nonneg_left hw₂_le (norm_nonneg _))
  have hD_le : ∀ u v : Coord m, ‖u‖ ≤ ‖p‖ → ‖v‖ ≤ ‖p‖ →
      ‖fderiv ℝ A 0 u v‖ ≤ ‖fderiv ℝ A 0‖ * ‖p‖ ^ 2 := by
    intro u v hu hv
    calc ‖fderiv ℝ A 0 u v‖ ≤ ‖fderiv ℝ A 0 u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ A 0‖ * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ A 0).le_opNorm _) (norm_nonneg _)
      _ ≤ (‖fderiv ℝ A 0‖ * ‖p‖) * ‖p‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg (fderiv ℝ A 0))) hv (norm_nonneg _)
            (mul_nonneg (norm_nonneg (fderiv ℝ A 0)) hp_nn)
      _ = ‖fderiv ℝ A 0‖ * ‖p‖ ^ 2 := by ring
  have hR₁_le : ‖R₁‖ ≤ C_R1 * ‖p‖ ^ 2 := by
    calc ‖R₁‖ ≤ ‖-(1 / 2 : ℝ) • D₁₁‖ + ‖(1 / 2 : ℝ) • (X₁ * X₁)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖D₁₁‖ + (1 / 2) * ‖X₁ * X₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2) * (‖fderiv ℝ A 0‖ * ‖p‖ ^ 2) + (1 / 2) * ((‖A 0‖ * ‖p‖) * (‖A 0‖ * ‖p‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hD_le w₁ w₁ hw₁_le hw₁_le) (by norm_num))
            (mul_le_mul_of_nonneg_left
              ((norm_mul_le _ _).trans (mul_le_mul hX₁_le hX₁_le (norm_nonneg _) (by positivity)))
              (by norm_num))
      _ = C_R1 * ‖p‖ ^ 2 := by simp only [C_R1]; ring
  have hR₂_le : ‖R₂‖ ≤ C_R2 * ‖p‖ ^ 2 := by
    calc ‖R₂‖ ≤ ‖-D₁₂ - (1 / 2 : ℝ) • D₂₂‖ + ‖(1 / 2 : ℝ) • (X₂ * X₂)‖ := norm_add_le _ _
      _ ≤ (‖D₁₂‖ + (1 / 2) * ‖D₂₂‖) + (1 / 2) * ‖X₂ * X₂‖ := by
          refine add_le_add ?_ ?_
          · calc ‖-D₁₂ - (1 / 2 : ℝ) • D₂₂‖
                ≤ ‖-D₁₂‖ + ‖(1 / 2 : ℝ) • D₂₂‖ := norm_sub_le _ _
              _ = ‖D₁₂‖ + (1 / 2) * ‖D₂₂‖ := by
                  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      _ ≤ (‖fderiv ℝ A 0‖ * ‖p‖ ^ 2 + (1 / 2) * (‖fderiv ℝ A 0‖ * ‖p‖ ^ 2)) +
            (1 / 2) * ((‖A 0‖ * ‖p‖) * (‖A 0‖ * ‖p‖)) :=
          add_le_add
            (add_le_add (hD_le w₁ w₂ hw₁_le hw₂_le)
              (mul_le_mul_of_nonneg_left (hD_le w₂ w₂ hw₂_le hw₂_le) (by norm_num)))
            (mul_le_mul_of_nonneg_left
              ((norm_mul_le _ _).trans (mul_le_mul hX₂_le hX₂_le (norm_nonneg _) (by positivity)))
              (by norm_num))
      _ = C_R2 * ‖p‖ ^ 2 := by simp only [C_R2]; ring
  have hG1_approx_le : ‖G1_approx‖ ≤ C_G1_bd := by
    have hG1eq : G1_approx = 1 - X₁ + R₁ := by
      simp only [G1_approx, X₁, R₁, D₁₁, neg_smul]; abel
    rw [hG1eq]
    calc ‖1 - X₁ + R₁‖ ≤ ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ + ‖X₁‖ + ‖R₁‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 1 + ‖A 0‖ * ‖p‖ + C_R1 * ‖p‖ ^ 2 :=
          add_le_add (add_le_add (norm_one_matrix_le r) hX₁_le) hR₁_le
      _ ≤ 1 + ‖A 0‖ * 1 + C_R1 * 1 := by
          have h1 : ‖p‖ ^ 2 ≤ 1 := hp_sq_le.trans hp_le1
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_le1 (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left h1 hC_R1)
      _ = C_G1_bd := by simp only [C_G1_bd]; ring
  have hG2_sol_le : ‖dysonSol B₂ 1‖ ≤ E_exp := by
    have hMAp : D.MA * ‖p‖ ≤ 3 * D.MA * D.ρ₀ := by
      have h1 : D.MA * ‖p‖ ≤ D.MA * D.ρ₀ := mul_le_mul_of_nonneg_left hp_lt.le D.hMA
      have h2 : 0 ≤ D.MA * D.ρ₀ := mul_nonneg D.hMA D.hρ₀_pos.le
      linarith only [h1, h2]
    calc ‖dysonSol B₂ 1‖ ≤ Real.exp (D.MA * ‖p‖) :=
          dysonSol_norm_le hc2 (mul_nonneg D.hMA hp_nn) hB₂_le (by simp)
      _ ≤ E_exp := Real.exp_le_exp.2 hMAp
  have hF_approx_eq : F_approx = 1 - (X₁ + X₂) - (1 / 2 : ℝ) • (D₁₁ + D₁₂ + D₂₁ + D₂₂) +
      (1 / 2 : ℝ) • ((X₁ + X₂) * (X₁ + X₂)) := by
    have hfd_p : fderiv ℝ A 0 p p = D₁₁ + D₁₂ + D₂₁ + D₂₂ := by
      simp only [hw_sum, map_add, FunLike.coe_add, Pi.add_apply, D₁₁, D₁₂, D₂₁, D₂₂]
      abel
    have hA_p : A 0 p = X₁ + X₂ := by
      simp only [hw_sum, map_add, X₁, X₂]
    simp only [F_approx, hfd_p, hA_p]
  have hG1_approx_eq : G1_approx = 1 - X₁ + R₁ := by
    simp only [G1_approx, X₁, R₁, D₁₁, neg_smul]; abel
  have hG2_approx_eq : G2_approx = 1 - X₂ + R₂ := by simp only [G2_approx, X₂, R₂, D₁₂, D₂₂]; abel
  have hcancel := second_order_cancel X₁ X₂ D₁₁ D₁₂ D₂₁ D₂₂
  have hQ3_le : ‖X₂ * R₁ + R₂ * X₁ - R₂ * R₁‖ ≤ C_Q3 * ‖p‖ ^ 3 := by
    have hp4 : ‖p‖ ^ 4 ≤ ‖p‖ ^ 3 := by
      rw [pow_succ]
      simpa using mul_le_mul_of_nonneg_left hp_le1 (pow_nonneg hp_nn 3)
    calc ‖X₂ * R₁ + R₂ * X₁ - R₂ * R₁‖
        ≤ ‖X₂ * R₁‖ + ‖R₂ * X₁‖ + ‖R₂ * R₁‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖X₂‖ * ‖R₁‖ + ‖R₂‖ * ‖X₁‖ + ‖R₂‖ * ‖R₁‖ :=
          add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)
      _ ≤ (‖A 0‖ * ‖p‖) * (C_R1 * ‖p‖ ^ 2) + (C_R2 * ‖p‖ ^ 2) * (‖A 0‖ * ‖p‖) +
          (C_R2 * ‖p‖ ^ 2) * (C_R1 * ‖p‖ ^ 2) :=
          add_le_add
            (add_le_add (mul_le_mul hX₂_le hR₁_le (norm_nonneg _) (mul_nonneg (norm_nonneg _) hp_nn))
              (mul_le_mul hR₂_le hX₁_le (norm_nonneg _) (mul_nonneg hC_R2 (sq_nonneg _))))
            (mul_le_mul hR₂_le hR₁_le (norm_nonneg _) (mul_nonneg hC_R2 (sq_nonneg _)))
      _ = ‖A 0‖ * C_R1 * ‖p‖ ^ 3 + C_R2 * ‖A 0‖ * ‖p‖ ^ 3 + (C_R2 * C_R1) * ‖p‖ ^ 4 := by ring
      _ ≤ ‖A 0‖ * C_R1 * ‖p‖ ^ 3 + C_R2 * ‖A 0‖ * ‖p‖ ^ 3 + (C_R2 * C_R1) * ‖p‖ ^ 3 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hp4 (mul_nonneg hC_R2 hC_R1))
      _ = C_Q3 * ‖p‖ ^ 3 := by simp only [C_Q3]; ring
  let Fmat := dysonSol Bσ 1
  let Gmat := dysonSol B₂ 1 * dysonSol B₁ 1
  let Ginv := dysonAdj B₁ 1 * dysonAdj B₂ 1
  have hFG_sub : ‖(Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂‖ ≤ C_FG * ‖p‖ ^ 3 := by
    have hcurv_eq : curvatureAtZero A w₁ w₂ = D₁₂ - D₂₁ + X₁ * X₂ - X₂ * X₁ := rfl
    have hsplit : (Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂ =
        (Fmat - F_approx) +
        (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) +
        (G2_approx - dysonSol B₂ 1) * G1_approx +
        dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1) := by
      have h1 : F_approx - G2_approx * G1_approx =
          (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂ + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) := by
        rw [hF_approx_eq, hG1_approx_eq, hG2_approx_eq, hcurv_eq]
        exact hcancel
      have h2 : G2_approx * G1_approx - Gmat =
          (G2_approx - dysonSol B₂ 1) * G1_approx +
          dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1) := by
        simp only [Gmat]; noncomm_ring
      calc (Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂
          = (Fmat - F_approx) + (F_approx - G2_approx * G1_approx -
              (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂) + (G2_approx * G1_approx - Gmat) := by abel
        _ = (Fmat - F_approx) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) +
            (G2_approx - dysonSol B₂ 1) * G1_approx +
            dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1) := by
            rw [h1, h2]; abel
    rw [hsplit]
    have h3 : ‖(G2_approx - dysonSol B₂ 1) * G1_approx‖ ≤ C_G2rem * C_G1_bd * ‖p‖ ^ 3 := by
      calc ‖(G2_approx - dysonSol B₂ 1) * G1_approx‖
          ≤ ‖G2_approx - dysonSol B₂ 1‖ * ‖G1_approx‖ := norm_mul_le _ _
        _ = ‖dysonSol B₂ 1 - G2_approx‖ * ‖G1_approx‖ := by rw [norm_sub_rev]
        _ ≤ (C_G2rem * ‖p‖ ^ 3) * C_G1_bd :=
            mul_le_mul hG2_err hG1_approx_le (norm_nonneg _) (mul_nonneg hC_G2rem (pow_nonneg hp_nn 3))
        _ = C_G2rem * C_G1_bd * ‖p‖ ^ 3 := by ring
    have h4 : ‖dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖ ≤ E_exp * C_G1rem * ‖p‖ ^ 3 := by
      calc ‖dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖
          ≤ ‖dysonSol B₂ 1‖ * ‖G1_approx - dysonSol B₁ 1‖ := norm_mul_le _ _
        _ = ‖dysonSol B₂ 1‖ * ‖dysonSol B₁ 1 - G1_approx‖ := by rw [norm_sub_rev]
        _ ≤ E_exp * (C_G1rem * ‖p‖ ^ 3) :=
            mul_le_mul hG2_sol_le hG1_err (norm_nonneg _) hE_exp
        _ = E_exp * C_G1rem * ‖p‖ ^ 3 := by ring
    calc ‖(Fmat - F_approx) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) +
            (G2_approx - dysonSol B₂ 1) * G1_approx +
            dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖
        ≤ ‖Fmat - F_approx‖ + ‖X₂ * R₁ + R₂ * X₁ - R₂ * R₁‖ +
          ‖(G2_approx - dysonSol B₂ 1) * G1_approx‖ +
          ‖dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ C_Frem * ‖p‖ ^ 3 + C_Q3 * ‖p‖ ^ 3 + C_G2rem * C_G1_bd * ‖p‖ ^ 3 +
          E_exp * C_G1rem * ‖p‖ ^ 3 :=
          add_le_add (add_le_add (add_le_add hF_err hQ3_le) h3) h4
      _ = C_FG * ‖p‖ ^ 3 := by simp only [C_FG]; ring
  have hcurv_le : ‖(1 / 2 : ℝ) • curvatureAtZero A w₁ w₂‖ ≤ C_curv * ‖p‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hc : ‖curvatureAtZero A w₁ w₂‖ ≤ 2 * C_curv * ‖p‖ ^ 2 := by
      unfold curvatureAtZero
      calc ‖fderiv ℝ A 0 w₁ w₂ - fderiv ℝ A 0 w₂ w₁ + A 0 w₁ * A 0 w₂ - A 0 w₂ * A 0 w₁‖
          ≤ ‖fderiv ℝ A 0 w₁ w₂‖ + ‖fderiv ℝ A 0 w₂ w₁‖ +
            ‖A 0 w₁ * A 0 w₂‖ + ‖A 0 w₂ * A 0 w₁‖ :=
            (norm_sub_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
        _ ≤ ‖fderiv ℝ A 0‖ * ‖p‖ ^ 2 + ‖fderiv ℝ A 0‖ * ‖p‖ ^ 2 +
            (‖A 0‖ * ‖p‖) * (‖A 0‖ * ‖p‖) + (‖A 0‖ * ‖p‖) * (‖A 0‖ * ‖p‖) :=
            add_le_add
              (add_le_add
                (add_le_add (hD_le w₁ w₂ hw₁_le hw₂_le) (hD_le w₂ w₁ hw₂_le hw₁_le))
                ((norm_mul_le _ _).trans (mul_le_mul hX₁_le hX₂_le (norm_nonneg _) (by positivity))))
              ((norm_mul_le _ _).trans (mul_le_mul hX₂_le hX₁_le (norm_nonneg _) (by positivity)))
        _ = 2 * C_curv * ‖p‖ ^ 2 := by simp only [C_curv]; ring
    linarith only [hc]
  have hFG_norm : ‖Fmat - Gmat‖ ≤ C_FG2 * ‖p‖ ^ 2 := by
    calc ‖Fmat - Gmat‖
        = ‖(1 / 2 : ℝ) • curvatureAtZero A w₁ w₂ +
            ((Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂)‖ := by abel_nf
      _ ≤ ‖(1 / 2 : ℝ) • curvatureAtZero A w₁ w₂‖ +
          ‖(Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂‖ := norm_add_le _ _
      _ ≤ C_curv * ‖p‖ ^ 2 + C_FG * ‖p‖ ^ 3 := add_le_add hcurv_le hFG_sub
      _ ≤ C_curv * ‖p‖ ^ 2 + C_FG * ‖p‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_cu_le_sq hC_FG)
      _ = C_FG2 * ‖p‖ ^ 2 := by simp only [C_FG2]; ring
  have hGinv_norm : ‖Ginv‖ ≤ C_Ginv := by
    have ha1 := dysonAdj_norm_le hc1 (mul_nonneg D.hMA hp_nn) hB₁_le (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    have ha2 := dysonAdj_norm_le hc2 (mul_nonneg D.hMA hp_nn) hB₂_le (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    have hexp : Real.exp (‖transposeCLM r‖ * (D.MA * ‖p‖)) ≤
        Real.exp (‖transposeCLM r‖ * (D.MA * D.ρ₀)) :=
      Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_lt.le D.hMA) (norm_nonneg _))
    have ha1' : ‖dysonAdj B₁ 1‖ ≤
        ‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * (D.MA * D.ρ₀)) :=
      ha1.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
    have ha2' : ‖dysonAdj B₂ 1‖ ≤
        ‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * (D.MA * D.ρ₀)) :=
      ha2.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
    calc ‖Ginv‖ ≤ ‖dysonAdj B₁ 1‖ * ‖dysonAdj B₂ 1‖ := norm_mul_le _ _
      _ ≤ (‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * (D.MA * D.ρ₀))) *
          (‖transposeCLM r‖ * Real.exp (‖transposeCLM r‖ * (D.MA * D.ρ₀))) :=
          mul_le_mul ha1' ha2' (norm_nonneg _) (by positivity)
      _ = C_Ginv := by simp only [C_Ginv]; ring
  have h1subG_norm : ‖1 - Gmat‖ ≤ C_1subG * ‖p‖ := by
    have hsp : 1 - Gmat =
        (X₁ + X₂ - X₂ * X₁ - R₁ - R₂) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) +
        (G2_approx - dysonSol B₂ 1) * G1_approx +
        dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1) := by
      have hprod : G2_approx * G1_approx =
          1 - (X₁ + X₂) + X₂ * X₁ + R₁ + R₂ - (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) := by
        rw [hG2_approx_eq, hG1_approx_eq]; noncomm_ring
      have h2 : G2_approx * G1_approx - Gmat =
          (G2_approx - dysonSol B₂ 1) * G1_approx +
          dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1) := by
        simp only [Gmat]; noncomm_ring
      calc 1 - Gmat = (1 - G2_approx * G1_approx) + (G2_approx * G1_approx - Gmat) := by abel
        _ = (X₁ + X₂ - X₂ * X₁ - R₁ - R₂) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) +
            (G2_approx - dysonSol B₂ 1) * G1_approx +
            dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1) := by
            rw [h2, hprod]; abel
    rw [hsp]
    have hlead : ‖X₁ + X₂ - X₂ * X₁ - R₁ - R₂‖ ≤
        (2 * ‖A 0‖ + C_R1 + C_R2 + ‖A 0‖ ^ 2) * ‖p‖ := by
      calc ‖X₁ + X₂ - X₂ * X₁ - R₁ - R₂‖
          ≤ ‖X₁‖ + ‖X₂‖ + ‖X₂ * X₁‖ + ‖R₁‖ + ‖R₂‖ :=
            (norm_sub_le _ _).trans (add_le_add
              ((norm_sub_le _ _).trans (add_le_add
                ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
        _ ≤ ‖A 0‖ * ‖p‖ + ‖A 0‖ * ‖p‖ + (‖A 0‖ * ‖p‖) * (‖A 0‖ * ‖p‖) +
            C_R1 * ‖p‖ ^ 2 + C_R2 * ‖p‖ ^ 2 :=
            add_le_add (add_le_add (add_le_add (add_le_add hX₁_le hX₂_le)
              ((norm_mul_le _ _).trans (mul_le_mul hX₂_le hX₁_le (norm_nonneg _) (by positivity))))
              hR₁_le) hR₂_le
        _ ≤ ‖A 0‖ * ‖p‖ + ‖A 0‖ * ‖p‖ + ‖A 0‖ ^ 2 * ‖p‖ + C_R1 * ‖p‖ + C_R2 * ‖p‖ := by
            have h1 : (‖A 0‖ * ‖p‖) * (‖A 0‖ * ‖p‖) = ‖A 0‖ ^ 2 * ‖p‖ ^ 2 := by ring
            rw [h1]
            exact add_le_add (add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hp_sq_le (sq_nonneg _)))
              (mul_le_mul_of_nonneg_left hp_sq_le hC_R1))
              (mul_le_mul_of_nonneg_left hp_sq_le hC_R2)
        _ = (2 * ‖A 0‖ + C_R1 + C_R2 + ‖A 0‖ ^ 2) * ‖p‖ := by ring
    have h3 : ‖(G2_approx - dysonSol B₂ 1) * G1_approx‖ ≤ C_G2rem * C_G1_bd * ‖p‖ := by
      calc ‖(G2_approx - dysonSol B₂ 1) * G1_approx‖
          ≤ ‖dysonSol B₂ 1 - G2_approx‖ * ‖G1_approx‖ := by
            rw [← norm_sub_rev]; exact norm_mul_le _ _
        _ ≤ (C_G2rem * ‖p‖ ^ 3) * C_G1_bd :=
            mul_le_mul hG2_err hG1_approx_le (norm_nonneg _) (mul_nonneg hC_G2rem (pow_nonneg hp_nn 3))
        _ = C_G2rem * C_G1_bd * ‖p‖ ^ 3 := by ring
        _ ≤ C_G2rem * C_G1_bd * ‖p‖ :=
            mul_le_mul_of_nonneg_left hp_cu_le (mul_nonneg hC_G2rem hC_G1_bd)
    have h4 : ‖dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖ ≤ E_exp * C_G1rem * ‖p‖ := by
      calc ‖dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖
          ≤ ‖dysonSol B₂ 1‖ * ‖dysonSol B₁ 1 - G1_approx‖ := by
            rw [← norm_sub_rev]; exact norm_mul_le _ _
        _ ≤ E_exp * (C_G1rem * ‖p‖ ^ 3) :=
            mul_le_mul hG2_sol_le hG1_err (norm_nonneg _) hE_exp
        _ = E_exp * C_G1rem * ‖p‖ ^ 3 := by ring
        _ ≤ E_exp * C_G1rem * ‖p‖ :=
            mul_le_mul_of_nonneg_left hp_cu_le (mul_nonneg hE_exp hC_G1rem)
    calc ‖(X₁ + X₂ - X₂ * X₁ - R₁ - R₂) + (X₂ * R₁ + R₂ * X₁ - R₂ * R₁) +
            (G2_approx - dysonSol B₂ 1) * G1_approx +
            dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖
        ≤ ‖X₁ + X₂ - X₂ * X₁ - R₁ - R₂‖ + ‖X₂ * R₁ + R₂ * X₁ - R₂ * R₁‖ +
          ‖(G2_approx - dysonSol B₂ 1) * G1_approx‖ +
          ‖dysonSol B₂ 1 * (G1_approx - dysonSol B₁ 1)‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (2 * ‖A 0‖ + C_R1 + C_R2 + ‖A 0‖ ^ 2) * ‖p‖ + C_Q3 * ‖p‖ +
          C_G2rem * C_G1_bd * ‖p‖ + E_exp * C_G1rem * ‖p‖ :=
          add_le_add (add_le_add (add_le_add hlead
            (hQ3_le.trans (mul_le_mul_of_nonneg_left hp_cu_le hC_Q3))) h3) h4
      _ = C_1subG * ‖p‖ := by simp only [C_1subG]; ring
  have hGinv_mul_G : Ginv * Gmat = 1 := by
    calc (dysonAdj B₁ 1 * dysonAdj B₂ 1) * (dysonSol B₂ 1 * dysonSol B₁ 1)
        = dysonAdj B₁ 1 * ((dysonAdj B₂ 1 * dysonSol B₂ 1) * dysonSol B₁ 1) := by
          simp [mul_assoc]
      _ = dysonAdj B₁ 1 * dysonSol B₁ 1 := by
          rw [dysonAdj_mul_dysonSol hc2 (by simp), one_mul]
      _ = 1 := dysonAdj_mul_dysonSol hc1 (by simp)
  have hH_err : ‖Ginv * Fmat - (1 + (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂)‖ ≤
      (C_FG + C_Ginv * C_1subG * C_FG2) * ‖p‖ ^ 3 := by
    have hsp : Ginv * Fmat - (1 + (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂) =
        ((Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂) +
        (Ginv * (1 - Gmat)) * (Fmat - Gmat) := by
      have hGinv_sub : Ginv - 1 = Ginv * (1 - Gmat) := by
        rw [mul_sub, mul_one, hGinv_mul_G]
      calc Ginv * Fmat - (1 + (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂)
          = Ginv * (Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂ := by
            rw [mul_sub, hGinv_mul_G]; abel
        _ = ((Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂) +
            (Ginv - 1) * (Fmat - Gmat) := by noncomm_ring
        _ = ((Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂) +
            (Ginv * (1 - Gmat)) * (Fmat - Gmat) := by rw [hGinv_sub]
    rw [hsp]
    calc ‖((Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂) +
            (Ginv * (1 - Gmat)) * (Fmat - Gmat)‖
        ≤ ‖(Fmat - Gmat) - (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂‖ +
          ‖(Ginv * (1 - Gmat)) * (Fmat - Gmat)‖ := norm_add_le _ _
      _ ≤ C_FG * ‖p‖ ^ 3 + (‖Ginv‖ * ‖1 - Gmat‖) * ‖Fmat - Gmat‖ :=
          add_le_add hFG_sub ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      _ ≤ C_FG * ‖p‖ ^ 3 + (C_Ginv * (C_1subG * ‖p‖)) * (C_FG2 * ‖p‖ ^ 2) :=
          add_le_add le_rfl (mul_le_mul
            (mul_le_mul hGinv_norm h1subG_norm (norm_nonneg _) hC_Ginv)
            hFG_norm (norm_nonneg _) (mul_nonneg hC_Ginv (mul_nonneg hC_1subG hp_nn)))
      _ = (C_FG + C_Ginv * C_1subG * C_FG2) * ‖p‖ ^ 3 := by ring
  have hsmul_curv : (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂ =
      ((1 / 2 : ℂ) * (p.2 : ℂ)) • curvatureAtZero A (p.1, 0) (0, 1) := by
    have hw₂_eq : w₂ = p.2 • (((0 : Fin m → ℝ), (1 : ℝ)) : Coord m) := by
      ext <;> simp [w₂]
    rw [hw₂_eq, curvatureAtZero_smul_right, smul_smul, real_smul_eq_complex_smul]
    push_cast
    rfl
  have htrans_eq : P p - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) •
      (curvatureAtZero A (p.1, 0) (0, 1)).transpose) =
      transposeCLM r (Ginv * Fmat - (1 + (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂)) := by
    have hPp : P p = (Ginv * Fmat).transpose := rfl
    rw [hPp, hsmul_curv]
    change (Ginv * Fmat).transpose - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) •
        (curvatureAtZero A (p.1, 0) (0, 1)).transpose) =
      (Ginv * Fmat - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) • curvatureAtZero A (p.1, 0) (0, 1))).transpose
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  show ‖P p - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) •
      (curvatureAtZero A (p.1, 0) (0, 1)).transpose)‖ ≤ C_tot * ‖‖p‖ ^ 3‖
  rw [htrans_eq, Real.norm_of_nonneg (pow_nonneg hp_nn 3)]
  calc ‖transposeCLM r (Ginv * Fmat - (1 + (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂))‖
      ≤ ‖transposeCLM r‖ * ‖Ginv * Fmat - (1 + (1 / 2 : ℝ) • curvatureAtZero A w₁ w₂)‖ :=
        (transposeCLM r).le_opNorm _
    _ ≤ ‖transposeCLM r‖ * ((C_FG + C_Ginv * C_1subG * C_FG2) * ‖p‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hH_err (norm_nonneg _)
    _ = C_tot * ‖p‖ ^ 3 := by simp only [C_tot]; ring

end Helpers

theorem main_proof :
    ∀ (m r : ℕ) (Φ Ψ : Coord m → Coord m)
      (A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ),
      ContDiffAt ℝ 2 Φ 0 →
      ContDiffAt ℝ 2 Ψ 0 →
      Φ 0 = 0 →
      Ψ 0 = 0 →
      (∀ᶠ p in nhds (0 : Coord m), Φ (Ψ p) = p ∧ Ψ (Φ p) = p) →
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Coord m)) 0 →
      ContDiffAt ℝ 2 A 0 →
      ∃ P : Coord m → Matrix (Fin r) (Fin r) ℂ,
        P 0 = 1 ∧
        (∀ᶠ p in nhds (0 : Coord m),
          ∃ G₁ G₂ F : ℝ → Matrix (Fin r) (Fin r) ℂ,
            G₁ 0 = 1 ∧ IsParallelTransport A (gamma1 p.1) G₁ ∧
            G₂ 0 = G₁ 1 ∧ IsParallelTransport A (gamma2 p.1 p.2) G₂ ∧
            F 0 = 1 ∧ IsParallelTransport A (radialGeodesic Φ Ψ p) F ∧
            IsUnit (G₂ 1) ∧
            (∀ i j, F 1 j i = ∑ k, P p i k * G₂ 1 j k) ∧
            (∀ G₁' G₂' F' : ℝ → Matrix (Fin r) (Fin r) ℂ,
              G₁' 0 = 1 → IsParallelTransport A (gamma1 p.1) G₁' →
              G₂' 0 = G₁' 1 → IsParallelTransport A (gamma2 p.1 p.2) G₂' →
              F' 0 = 1 → IsParallelTransport A (radialGeodesic Φ Ψ p) F' →
              ∀ Q : Matrix (Fin r) (Fin r) ℂ,
                (∀ i j, F' 1 j i = ∑ k, Q i k * G₂' 1 j k) → Q = P p)) ∧
        ((∀ᶠ q in nhds (0 : Coord m), ∀ v, (A q v).conjTranspose = -(A q v)) →
          ∀ᶠ p in nhds (0 : Coord m), (P p).conjTranspose * P p = 1) ∧
        (fun p : Coord m =>
          P p - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) •
            (curvatureAtZero A (p.1, 0) (0, 1)).transpose))
          =O[nhds (0 : Coord m)] (fun p : Coord m => ‖p‖ ^ 3) := by
  intro m r Φ Ψ A hΦ_c2 hΨ_c2 hΦ0 hΨ0 hinv hΦ_deriv hA_c2
  open Filter MeasureTheory Set Topology in
  obtain ⟨D⟩ := mkLocalData hΦ_c2 hΨ_c2 hΦ0 hΨ0 hinv hΦ_deriv hA_c2
  let B₁ : Coord m → ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun p t => A (gamma1 p.1 t) (deriv (gamma1 p.1) t)
  let B₂ : Coord m → ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun p t => A (gamma2 p.1 p.2 t) (deriv (gamma2 p.1 p.2) t)
  let Bσ : Coord m → ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun p t => A (radialGeodesic Φ Ψ p t) (deriv (radialGeodesic Φ Ψ p) t)
  let P : Coord m → Matrix (Fin r) (Fin r) ℂ :=
    fun p => (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1 * dysonSol (Bσ p) 1).transpose
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  -- Part 1: P 0 = 1
  · have hB₁0 : B₁ 0 = fun _ => 0 := by
      funext t
      simp only [B₁, deriv_gamma1, Prod.fst_zero, Prod.mk_zero_zero, map_zero]
    have hB₂0 : B₂ 0 = fun _ => 0 := by
      funext t
      simp only [B₂, deriv_gamma2, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero, map_zero]
    have hBσ0 : Bσ 0 = fun _ => 0 := by
      funext t
      have hrg : radialGeodesic Φ Ψ 0 = fun _ => 0 := by
        funext s; simp [radialGeodesic, hΨ0, hΦ0]
      simp [Bσ, hrg]
    have hdyson_zero_fn : dysonSol (fun _ : ℝ => (0 : Matrix (Fin r) (Fin r) ℂ)) 1 = 1 := by
      have h0 : ∀ k, dysonIter (fun _ : ℝ => (0 : Matrix (Fin r) (Fin r) ℂ)) (k + 1) 1 = 0 := by
        intro k; simp [dysonIter]
      unfold dysonSol
      rw [tsum_eq_single 0]
      · rfl
      · intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        exact h0 j
    have hadj_zero_fn : dysonAdj (fun _ : ℝ => (0 : Matrix (Fin r) (Fin r) ℂ)) 1 = 1 := by
      simp [dysonAdj, hdyson_zero_fn]
    simp [P, hB₁0, hB₂0, hBσ0, hdyson_zero_fn, hadj_zero_fn]
  -- Part 2: Existence, invertibility, transition relation, and uniqueness of parallel transport
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Coord m) D.hρ₀_pos) ?_
    intro p hp
    have hc1 := D.hB₁_cont p hp
    have hc2 := D.hB₂_cont p hp
    have hcσ := D.hBσ_cont p hp
    let G₁ := dysonSol (B₁ p)
    let G₂ := fun t => dysonSol (B₂ p) t * G₁ 1
    let F := dysonSol (Bσ p)
    have hG₁_pt : IsParallelTransport A (gamma1 p.1) G₁ :=
      fun t ht => dysonSol_hasDerivWithinAt hc1 ht
    have hG₂_pt : IsParallelTransport A (gamma2 p.1 p.2) G₂ := by
      intro t ht
      have h := (dysonSol_hasDerivWithinAt hc2 ht).mul_const (G₁ 1)
      simpa [G₂, B₂, mul_assoc] using h
    have hF_pt : IsParallelTransport A (radialGeodesic Φ Ψ p) F :=
      fun t ht => dysonSol_hasDerivWithinAt hcσ ht
    have hG₂_unit : IsUnit (G₂ 1) :=
      (dysonSol_isUnit hc2 (by simp)).mul (dysonSol_isUnit hc1 (by simp))
    have hG₂_inv_mul : (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1) * G₂ 1 = 1 := by
      calc (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1) * (dysonSol (B₂ p) 1 * dysonSol (B₁ p) 1)
          = dysonAdj (B₁ p) 1 * ((dysonAdj (B₂ p) 1 * dysonSol (B₂ p) 1) * dysonSol (B₁ p) 1) := by
            simp [mul_assoc]
        _ = dysonAdj (B₁ p) 1 * (1 * dysonSol (B₁ p) 1) := by
            rw [dysonAdj_mul_dysonSol hc2 (by simp)]
        _ = dysonAdj (B₁ p) 1 * dysonSol (B₁ p) 1 := by rw [one_mul]
        _ = 1 := dysonAdj_mul_dysonSol hc1 (by simp)
    have hG₂_mul_inv : G₂ 1 * (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1) = 1 :=
      mul_eq_one_comm.1 hG₂_inv_mul
    have hrel_mat : F 1 = G₂ 1 * (P p).transpose := by
      simp only [P, Matrix.transpose_transpose]
      calc F 1 = 1 * F 1 := (one_mul _).symm
        _ = (G₂ 1 * (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1)) * F 1 := by rw [hG₂_mul_inv]
        _ = G₂ 1 * (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1 * F 1) := by simp [mul_assoc]
    refine ⟨G₁, G₂, F, dysonSol_zero _, hG₁_pt, by simp [G₂, dysonSol_zero], hG₂_pt,
      dysonSol_zero _, hF_pt, hG₂_unit, ?_, ?_⟩
    · intro i j
      have h := congr_fun (congr_fun hrel_mat j) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using h
    · intro G₁' G₂' F' hG₁'0 hG₁'pt hG₂'0 hG₂'pt hF'0 hF'pt Q hQ
      have hG₁'_eq : G₁' 1 = G₁ 1 := by
        have := linearODE_eq_dysonSol_mul hc1 hG₁'pt (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
        simpa [G₁, hG₁'0] using this
      have hG₂'_eq : G₂' 1 = G₂ 1 := by
        have := linearODE_eq_dysonSol_mul hc2 hG₂'pt (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
        simpa [G₂, hG₂'0, hG₁'_eq] using this
      have hF'_eq : F' 1 = F 1 := by
        have := linearODE_eq_dysonSol_mul hcσ hF'pt (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
        simpa [F, hF'0] using this
      have hQmat : F 1 = G₂ 1 * Q.transpose := by
        ext j i
        rw [← hF'_eq, ← hG₂'_eq]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hQ i j
      have hQt : Q.transpose = (P p).transpose := by
        calc Q.transpose = 1 * Q.transpose := (one_mul _).symm
          _ = ((dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1) * G₂ 1) * Q.transpose := by
              rw [hG₂_inv_mul]
          _ = (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1) * (G₂ 1 * Q.transpose) := by
              rw [mul_assoc]
          _ = (dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1) * F 1 := by rw [← hQmat]
          _ = (P p).transpose := by simp [P, F]
      exact Matrix.transpose_injective hQt
  -- Part 3: Unitarity when A is skew-Hermitian near 0
  · intro hskew_ev
    obtain ⟨ρs, hρs_pos, hρs⟩ := Metric.mem_nhds_iff.1 hskew_ev
    let ρu := min D.ρ₀ (ρs / 4)
    have hρu_pos : 0 < ρu := lt_min D.hρ₀_pos (by linarith)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Coord m) hρu_pos) ?_
    intro p hp
    have hp0 : p ∈ Metric.ball (0 : Coord m) D.ρ₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hp
    have hp_lt : ‖p‖ < ρs / 4 := by
      have : ‖p‖ < ρu := by simpa [Metric.mem_ball, dist_zero_right] using hp
      exact this.trans_le (min_le_right _ _)
    have hB₁_skew : ∀ t ∈ Icc (0 : ℝ) 1, (B₁ p t).conjTranspose = -(B₁ p t) := by
      intro t ht
      have hmem : gamma1 p.1 t ∈ Metric.ball (0 : Coord m) ρs := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : gamma1 p.1 t = t • (p.1, (0 : ℝ)) := by ext <;> simp [gamma1]
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have : t * ‖((p.1, (0 : ℝ)) : Coord m)‖ ≤ ‖p‖ := by
          calc t * ‖((p.1, (0 : ℝ)) : Coord m)‖ ≤ 1 * ‖p‖ :=
                mul_le_mul ht.2 (norm_fst_zero_le p) (norm_nonneg _) zero_le_one
            _ = ‖p‖ := one_mul _
        linarith
      exact hρs hmem _
    have hB₂_skew : ∀ t ∈ Icc (0 : ℝ) 1, (B₂ p t).conjTranspose = -(B₂ p t) := by
      intro t ht
      have hmem : gamma2 p.1 p.2 t ∈ Metric.ball (0 : Coord m) ρs := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : gamma2 p.1 p.2 t = (p.1, (0 : ℝ)) + t • ((0 : Fin m → ℝ), p.2) := by
          ext <;> simp [gamma2]
        rw [h1]
        have : ‖((p.1, (0 : ℝ)) : Coord m) + t • (((0 : Fin m → ℝ), p.2) : Coord m)‖ ≤ 2 * ‖p‖ := by
          calc ‖((p.1, (0 : ℝ)) : Coord m) + t • (((0 : Fin m → ℝ), p.2) : Coord m)‖
              ≤ ‖((p.1, (0 : ℝ)) : Coord m)‖ + ‖t • (((0 : Fin m → ℝ), p.2) : Coord m)‖ :=
                norm_add_le _ _
            _ ≤ ‖p‖ + ‖p‖ := by
                refine add_le_add (norm_fst_zero_le p) ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
                calc t * ‖(((0 : Fin m → ℝ), p.2) : Coord m)‖ ≤ 1 * ‖p‖ :=
                      mul_le_mul ht.2 (norm_zero_snd_le p) (norm_nonneg _) zero_le_one
                  _ = ‖p‖ := one_mul _
            _ = 2 * ‖p‖ := by ring
        linarith
      exact hρs hmem _
    have hBσ_skew : ∀ t ∈ Icc (0 : ℝ) 1, (Bσ p t).conjTranspose = -(Bσ p t) := by
      intro t ht
      have hmem : radialGeodesic Φ Ψ p t ∈ Metric.ball (0 : Coord m) ρs := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [D.hσ_norm_le p hp0 t ht]
      exact hρs hmem _
    have hc1 := D.hB₁_cont p hp0
    have hc2 := D.hB₂_cont p hp0
    have hcσ := D.hBσ_cont p hp0
    have hu1 : (dysonSol (B₁ p) 1).conjTranspose * dysonSol (B₁ p) 1 = 1 :=
      linearODE_unitary hB₁_skew (fun t ht => dysonSol_hasDerivWithinAt hc1 ht)
        (by simp [dysonSol_zero]) (by simp)
    have hu2 : (dysonSol (B₂ p) 1).conjTranspose * dysonSol (B₂ p) 1 = 1 :=
      linearODE_unitary hB₂_skew (fun t ht => dysonSol_hasDerivWithinAt hc2 ht)
        (by simp [dysonSol_zero]) (by simp)
    have huσ : (dysonSol (Bσ p) 1).conjTranspose * dysonSol (Bσ p) 1 = 1 :=
      linearODE_unitary hBσ_skew (fun t ht => dysonSol_hasDerivWithinAt hcσ ht)
        (by simp [dysonSol_zero]) (by simp)
    have hadj1 : dysonAdj (B₁ p) 1 = (dysonSol (B₁ p) 1).conjTranspose := by
      calc dysonAdj (B₁ p) 1 = 1 * dysonAdj (B₁ p) 1 := (one_mul _).symm
        _ = ((dysonSol (B₁ p) 1).conjTranspose * dysonSol (B₁ p) 1) * dysonAdj (B₁ p) 1 := by
            rw [hu1]
        _ = (dysonSol (B₁ p) 1).conjTranspose * (dysonSol (B₁ p) 1 * dysonAdj (B₁ p) 1) := by
            rw [mul_assoc]
        _ = (dysonSol (B₁ p) 1).conjTranspose := by
            rw [dysonSol_mul_dysonAdj hc1 (by simp), mul_one]
    have hadj2 : dysonAdj (B₂ p) 1 = (dysonSol (B₂ p) 1).conjTranspose := by
      calc dysonAdj (B₂ p) 1 = 1 * dysonAdj (B₂ p) 1 := (one_mul _).symm
        _ = ((dysonSol (B₂ p) 1).conjTranspose * dysonSol (B₂ p) 1) * dysonAdj (B₂ p) 1 := by
            rw [hu2]
        _ = (dysonSol (B₂ p) 1).conjTranspose * (dysonSol (B₂ p) 1 * dysonAdj (B₂ p) 1) := by
            rw [mul_assoc]
        _ = (dysonSol (B₂ p) 1).conjTranspose := by
            rw [dysonSol_mul_dysonAdj hc2 (by simp), mul_one]
    let H := dysonAdj (B₁ p) 1 * dysonAdj (B₂ p) 1 * dysonSol (Bσ p) 1
    have hH_unit : H.conjTranspose * H = 1 := by
      have hu1' : dysonSol (B₁ p) 1 * (dysonSol (B₁ p) 1).conjTranspose = 1 :=
        mul_eq_one_comm.1 hu1
      have hu2' : dysonSol (B₂ p) 1 * (dysonSol (B₂ p) 1).conjTranspose = 1 :=
        mul_eq_one_comm.1 hu2
      have hHc : H.conjTranspose =
          (dysonSol (Bσ p) 1).conjTranspose * dysonSol (B₂ p) 1 * dysonSol (B₁ p) 1 := by
        simp [H, hadj1, hadj2, Matrix.conjTranspose_mul, mul_assoc]
      calc H.conjTranspose * H
          = (dysonSol (Bσ p) 1).conjTranspose * dysonSol (B₂ p) 1 *
              (dysonSol (B₁ p) 1 * (dysonSol (B₁ p) 1).conjTranspose) *
              (dysonSol (B₂ p) 1).conjTranspose * dysonSol (Bσ p) 1 := by
            rw [hHc]; simp [H, hadj1, hadj2, mul_assoc]
        _ = (dysonSol (Bσ p) 1).conjTranspose *
              (dysonSol (B₂ p) 1 * (dysonSol (B₂ p) 1).conjTranspose) * dysonSol (Bσ p) 1 := by
            rw [hu1', mul_one]; simp [mul_assoc]
        _ = (dysonSol (Bσ p) 1).conjTranspose * dysonSol (Bσ p) 1 := by
            rw [hu2', mul_one]
        _ = 1 := huσ
    have hH_unit' : H * H.conjTranspose = 1 := mul_eq_one_comm.1 hH_unit
    have hHt : H.transpose.conjTranspose = H.conjTranspose.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hPt : (P p).conjTranspose * P p = (H * H.conjTranspose).transpose := by
      change H.transpose.conjTranspose * H.transpose = (H * H.conjTranspose).transpose
      rw [hHt, ← Matrix.transpose_mul]
    show (P p).conjTranspose * P p = 1
    rw [hPt, hH_unit', Matrix.transpose_one]
  -- Part 4: Second-order Taylor expansion with O(‖p‖^3) error
  · exact taylor_expansion_P hΦ0 D

end OMA_mo_463787_Proof

theorem OMA.solution : type_of% @OMA.S_mo_463787.main :=
  OMA_mo_463787_Proof.main_proof
