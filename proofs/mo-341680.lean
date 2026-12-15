import OMAStatements.S_mo_341680
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA341680

open OMA.S_mo_341680

theorem supp_bound : ∀ (n a b r : ℕ), r ∈ (maxGapLaw n a b).support → r ≤ max a b := by
  intro n
  induction n with
  | zero =>
    intro a b r hr
    simp only [maxGapLaw, PMF.support_pure, Set.mem_singleton_iff] at hr
    omega
  | succ n ih =>
    intro a b r hr
    simp only [maxGapLaw] at hr
    rw [PMF.mem_support_bind_iff] at hr
    obtain ⟨ij, _, hr⟩ := hr
    rw [PMF.support_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have h1 := ih ij.1 ij.2 r' hr'
    have hi := ij.1.isLt
    have hj := ij.2.isLt
    simp only [gap]
    omega

theorem zero_mem : ∀ (n a b : ℕ), (0 : ℕ) ∈ (maxGapLaw n a b).support := by
  intro n
  induction n with
  | zero => intro a b; simp [maxGapLaw]
  | succ n ih =>
    intro a b
    simp only [maxGapLaw]
    rw [PMF.mem_support_bind_iff]
    refine ⟨(0, 0), PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [PMF.support_map]
    exact ⟨0, ih 0 0, by simp [gap]⟩

end OMA341680

open OMA.S_mo_341680 OMA341680 in
theorem OMA.solution : type_of% @OMA.S_mo_341680.main := by
  intro n a b t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gapCDF, maxGapLaw]
    rw [PMF.toMeasure_pure]
    simp
  · simp only [gapCDF]
    conv_lhs => rw [maxGapLaw]
    rw [PMF.toMeasure_bind_apply _ _ _ (MeasurableSet.of_discrete), tsum_fintype]
    apply Finset.sum_congr rfl
    intro ij _
    rw [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      PMF.toMeasure_map_apply _ _ _ (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    push_cast
    congr 1
    split_ifs with h
    · congr 1
      ext r
      simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff]
      tauto
    · have : (max (gap ij.1 ij.2)) ⁻¹' Set.Iic t = ∅ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff, Set.mem_empty_iff_false, iff_false]
        tauto
      rw [this, measure_empty]
  · intro z
    simp only [gapCDF]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, extendedLog]
    split_ifs with h
    · subst h; simp
    · have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [EReal.coe_le_coe_iff, Real.log_le_iff_le_exp hr, Nat.le_floor_iff (Real.exp_pos z).le]
  · intro μ pos neg
    have hneg : neg = ⊤ := by
      apply top_unique
      have h0 : (maxGapLaw (n + 1) a b) 0 ≠ 0 :=
        (PMF.mem_support_iff _ _).mp (zero_mem (n + 1) a b)
      calc (⊤ : ℝ≥0∞) = (-extendedLog 0).toENNReal * μ {0} := by
            rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]
            simp [extendedLog, ENNReal.top_mul h0]
        _ = ∫⁻ r in {0}, (-extendedLog r).toENNReal ∂μ := by rw [lintegral_singleton]
        _ ≤ neg := setLIntegral_le_lintegral _ _
    refine ⟨?_, ?_⟩
    · have hae : ∀ᵐ r ∂μ, (extendedLog r).toENNReal ≤ ((max a b : ℕ) : ℝ≥0∞) := by
        rw [ae_iff]
        rw [PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)]
        rw [Set.disjoint_left]
        intro r hr hbad
        apply hbad
        have hb := supp_bound (n + 1) a b r hr
        simp only [extendedLog]
        split_ifs with h
        · simp
        · have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero h
          rw [EReal.real_coe_toENNReal]
          calc ENNReal.ofReal (Real.log r) ≤ ENNReal.ofReal (r : ℝ) := by
                apply ENNReal.ofReal_le_ofReal
                linarith [Real.log_le_sub_one_of_pos hr0]
            _ = (r : ℝ≥0∞) := ENNReal.ofReal_natCast r
            _ ≤ ((max a b : ℕ) : ℝ≥0∞) := by exact_mod_cast hb
      calc pos ≤ ∫⁻ _, ((max a b : ℕ) : ℝ≥0∞) ∂μ := lintegral_mono_ae hae
        _ = ((max a b : ℕ) : ℝ≥0∞) := by simp
        _ < ⊤ := ENNReal.natCast_lt_top _
    · rw [hneg]
      simp
