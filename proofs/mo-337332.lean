import OMAStatements.S_mo_337332

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_337332.main := by
  intro Ω _ μ _ n X a p c t _hn _hc ht h_indep hmeas h01 hmean ha
  dsimp only
  let S : Ω → ℝ := fun ω ↦ ∑ i, (c * a i) * X i ω
  let G : Ω → ℝ := fun ω ↦ Real.exp (S ω)
  let m : ℝ := ∑ i, (c * a i) * p
  let g : ℝ := ∫ ω, G ω ∂μ
  let Z : Fin n → Ω → ℝ := fun i ω ↦ (c * a i) * X i ω
  let Y : Fin n → Ω → ℝ := fun i ω ↦ Z i ω - (c * a i) * p
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = (c * a i) * p := by
    intro i
    show ∫ ω, (c * a i) * X i ω ∂μ = (c * a i) * p
    rw [integral_const_mul, hmean i]
  have hY_indep : iIndepFun Y μ := by
    have hcomp := h_indep.comp (fun i (x : ℝ) ↦ (c * a i) * x - (c * a i) * p)
      (fun i ↦ (measurable_id.const_mul _).sub_const _)
    exact hcomp
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (Y i) ((‖c‖₊ / 2) ^ 2) μ := by
    intro i _
    have hZ_mem : ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (min 0 (c * a i)) (max 0 (c * a i)) := by
      filter_upwards [h01 i] with ω hω
      rcases hω with h0 | h1
      · simp [Z, h0]
      · simp [Z, h1]
    have hsub := hasSubgaussianMGF_of_mem_Icc ((hmeas i).const_mul (c * a i)).aemeasurable hZ_mem
    have hnorm : ‖max 0 (c * a i) - min 0 (c * a i)‖₊ = ‖c‖₊ := by
      apply NNReal.coe_injective
      simp only [coe_nnnorm, Real.norm_eq_abs]
      have hmaxmin : max (0 : ℝ) (c * a i) - min 0 (c * a i) = |c * a i| := by
        rcases le_total 0 (c * a i) with h | h
        · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
        · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]
      rw [hmaxmin, abs_abs, abs_mul]
      rcases ha i with ha1 | ha1 <;> simp [ha1]
    rw [hnorm] at hsub
    have hYeq : (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) = Y i := by
      ext ω
      simp only [Y, hZ_mean i]
    rwa [hYeq] at hsub
  have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, Y i ω)
      (∑ i ∈ (Finset.univ : Finset (Fin n)), ((‖c‖₊ / 2) ^ 2)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
  have hsum_eq : ∀ ω, ∑ i : Fin n, Y i ω = S ω - m := by
    intro ω
    simp only [Y, Z, S, m, Finset.sum_sub_distrib]
  have hX_int : ∀ i, Integrable (X i) μ := by
    intro i
    refine Integrable.of_mem_Icc 0 1 (hmeas i).aemeasurable ?_
    filter_upwards [h01 i] with ω hω
    rcases hω with h | h <;> simp [h]
  have hS_int : Integrable S μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hX_int i).const_mul (c * a i)
  have hS_mean : ∫ ω, S ω ∂μ = m := by
    show ∫ ω, ∑ i : Fin n, Z i ω ∂μ = m
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hX_int i).const_mul (c * a i)]
    exact Finset.sum_congr rfl fun i _ ↦ hZ_mean i
  have hG_int : Integrable G μ := by
    have h1 := (hsum_subG.integrable_exp_mul 1).const_mul (Real.exp m)
    refine h1.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [G, hsum_eq ω, one_mul, ← Real.exp_add, add_sub_cancel]
  have hjensen : Real.exp m ≤ g := by
    have h := ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hS_int hG_int
    rwa [hS_mean] at h
  have hgt_pos : 0 < g + t := by
    linarith [Real.exp_pos m]
  have hε_nonneg : 0 ≤ Real.log (g + t) - m := by
    have hle : Real.exp m ≤ g + t := by linarith
    have hlog := Real.log_le_log (Real.exp_pos m) hle
    rw [Real.log_exp] at hlog
    linarith
  have hsub : {ω | t < G ω - g} ⊆ {ω | Real.log (g + t) - m ≤ ∑ i : Fin n, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hsum_eq ω]
    have hlt : g + t < Real.exp (S ω) := by linarith
    have hlog := Real.log_lt_log hgt_pos hlt
    rw [Real.log_exp] at hlog
    linarith
  have hmono : μ.real {ω | t < G ω - g} ≤
      μ.real {ω | Real.log (g + t) - m ≤ ∑ i : Fin n, Y i ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG hε_nonneg
  refine hmono.trans (hhoeff.trans_eq ?_)
  congr 1
  have hden : (2 : ℝ) * ((∑ _i : Fin n, ((‖c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ) =
      (n : ℝ) * c ^ 2 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnnorm, Real.norm_eq_abs]
    rw [div_pow, sq_abs]
    ring
  rw [hden]
