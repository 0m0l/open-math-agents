import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1

-- Step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1.H1`

Proves the two unconditional analytic ingredients of the right-anchored reduction for sub-unit
Montgomery pair correlation:
1. **Point-mass separation inequality (`count(T, q, q) + count(T, s, 1) ≤ count(T, r, 1)`)**:
   for `T > 1` and `r < q < s ≤ 1`, the single-spacing zero layers at `q` and `s` are disjoint
   subsets of the strip layer `[r, s]`, so additivity and monotonicity of `Complex.zeroCountOn`
   summed over critical-line ordinates give `count(T, q, q) + count(T, s, s) ≤ count(T, r, s)`.
   Cancelling `count(T, s, s)` against the inclusion-exclusion identity on `[r, s] ∪ [s, 1]`
   yields `count(T, q, q) + count(T, s, 1) ≤ count(T, r, 1)`.
2. **GUE kernel integral identity and Lipschitz upper bound**: immediate from adjacent-interval
   additivity and `gueIntegral_le_sub`.
-/

namespace OMA.MontgomeryRightAnchoredH1

open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

private lemma point_mass_domination (T r q s : ℝ) (hT : 1 < T)
    (hrq : r < q) (hqs : q < s) (hs1 : s ≤ 1) :
    MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T q q +
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T s 1 ≤
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T r 1 := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 < 2 * Real.pi := by positivity
  have hrq_div : 2 * Real.pi * r / Real.log T < 2 * Real.pi * q / Real.log T :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hrq hpi) hlog
  have hqs_div : 2 * Real.pi * q / Real.log T < 2 * Real.pi * s / Real.log T :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hqs hpi) hlog
  let S (a b γ₂ : ℝ) : Set ℂ :=
    {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Set.Ioc 0 T ∧
      2 * Real.pi * a / Real.log T ≤ z.im - γ₂ ∧
      z.im - γ₂ ≤ 2 * Real.pi * b / Real.log T}
  have hS_bdd : ∀ a b γ₂ : ℝ, Bornology.IsBounded (S a b γ₂) := fun a b γ₂ ↦
    (criticalStrip_isBounded T).subset (fun z hz ↦ ⟨hz.1, hz.2.1⟩)
  have hlayer : ∀ γ₂ : ℝ,
      Complex.zeroCountOn riemannZeta (S q q γ₂) + Complex.zeroCountOn riemannZeta (S s s γ₂) ≤
        Complex.zeroCountOn riemannZeta (S r s γ₂) := by
    intro γ₂
    have hinter : S q q γ₂ ∩ S s s γ₂ = ∅ := by
      ext z
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, _, hq_hi⟩, ⟨_, _, hs_lo, _⟩⟩
      linarith
    have hunion_sub : S q q γ₂ ∪ S s s γ₂ ⊆ S r s γ₂ := by
      rintro z (⟨hre, him, hlo, hhi⟩ | ⟨hre, him, hlo, hhi⟩)
      · exact ⟨hre, him, le_trans hrq_div.le hlo, le_trans hhi hqs_div.le⟩
      · exact ⟨hre, him, le_trans (lt_trans hrq_div hqs_div).le hlo, hhi⟩
    have hadd := zeroCountOn_riemannZeta_union_inter (hS_bdd q q γ₂) (hS_bdd s s γ₂)
    have hempty : Complex.zeroCountOn riemannZeta (∅ : Set ℂ) = 0 := by
      unfold Complex.zeroCountOn
      exact finsum_mem_empty
    rw [hinter, hempty, add_zero] at hadd
    rw [← hadd]
    exact zeroCountOn_riemannZeta_mono hunion_sub (hS_bdd r s γ₂)
  have hsum_le :
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T q q +
          MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T s s ≤
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T r s := by
    unfold MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount
    have hfin_q := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S q q γ₂))
    have hfin_s := finite_mul_ordinate_support T (fun γ₂ ↦ Complex.zeroCountOn riemannZeta (S s s γ₂))
    change (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          Complex.zeroCountOn riemannZeta (S q q γ₂)) +
      (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          Complex.zeroCountOn riemannZeta (S s s γ₂)) ≤
      ∑ᶠ γ₂ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
          Complex.zeroCountOn riemannZeta (S r s γ₂)
    rw [← finsum_mem_add_distrib' hfin_q hfin_s]
    have hfactor :
        (∑ᶠ γ₂ ∈ Set.Ioc 0 T,
          (MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
              Complex.zeroCountOn riemannZeta (S q q γ₂) +
            MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
              Complex.zeroCountOn riemannZeta (S s s γ₂))) =
        ∑ᶠ γ₂ ∈ Set.Ioc 0 T,
          MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ₂ *
            (Complex.zeroCountOn riemannZeta (S q q γ₂) +
              Complex.zeroCountOn riemannZeta (S s s γ₂)) :=
      finsum_mem_congr rfl (fun γ₂ _ ↦ (mul_add _ _ _).symm)
    rw [hfactor]
    exact finsum_ordinate_le (fun γ₂ _ ↦ hlayer γ₂)
  have hie := zetaPairCorrelationCount_inclusion_exclusion hT (lt_trans hrq hqs).le hs1
  omega

private lemma gue_integral_sub_and_bound (a b : ℝ) (_ha : 0 < a) (hab : a ≤ b) (_hb : b ≤ 1) :
    (∫ u in a..b, MontgomeryPairCorrelationConjecture.guePairKernel u) =
      (∫ u in a..1, MontgomeryPairCorrelationConjecture.guePairKernel u) -
        (∫ u in b..1, MontgomeryPairCorrelationConjecture.guePairKernel u) ∧
    (∫ u in a..b, MontgomeryPairCorrelationConjecture.guePairKernel u) ≤ b - a := by
  refine ⟨?_, gueIntegral_le_sub hab⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (guePairKernel_intervalIntegrable a b) (guePairKernel_intervalIntegrable b 1)
  linarith

end OMA.MontgomeryRightAnchoredH1

open OMA.MontgomeryRightAnchoredH1 in
theorem OMA.solution :
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1.H1 :=
  ⟨point_mass_domination, gue_integral_sub_and_bound⟩
