import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1 of step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# One-Parameter Right-Anchored Reduction of Sub-Unit Montgomery Pair Correlation

Reduces `OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H1`
(Montgomery's pair correlation conjecture on all two-parameter rational sub-unit intervals
`0 < q₁ < q₂ ≤ 1`) to the **one-parameter right-anchored family `[q, 1]`** (`0 < q < 1`):

* `H1`: **Unconditional Point-Mass Separation & GUE Integral Additivity** —
  1. For all `T > 1` and `r < q < s ≤ 1`, disjointness of the single-spacing layers at `q` and `s`
     inside `[r, s]` combined with inclusion-exclusion across `[r, s] ∪ [s, 1]` gives
     `count(T, q, q) + count(T, s, 1) ≤ count(T, r, 1)`.
  2. For all `0 < a ≤ b ≤ 1`, `∫_a^b K = ∫_a^1 K - ∫_b^1 K` and `∫_a^b K ≤ b - a`.
* `H2`: **One-Parameter Right-Anchored Sub-Unit Regime (`[q, 1]`, `0 < q < 1`)** — eliminates the
  second rational endpoint `q₂` completely. Inside `main`, squeezing any interior point mass
  `[q₂, q₂]` between `[r, 1]` and `[s, 1]` (`0 < r < q₂ < s < 1`) forces its normalized count to
  tend to `0`, recovering every `[q₁, q₂] ⊆ (0, 1]` by inclusion-exclusion.
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1

/-- Unconditional point-mass domination `count(T, q, q) + count(T, s, 1) ≤ count(T, r, 1)` for
`r < q < s ≤ 1`, together with right-anchored additivity and Lipschitz upper bound for the GUE
pair correlation integral on `(0, 1]`. -/
def H1 : Prop :=
  (∀ (T r q s : ℝ), 1 < T → r < q → q < s → s ≤ 1 →
    MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T q q +
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T s 1 ≤
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T r 1) ∧
  (∀ (a b : ℝ), 0 < a → a ≤ b → b ≤ 1 →
    (∫ u in a..b, MontgomeryPairCorrelationConjecture.guePairKernel u) =
      (∫ u in a..1, MontgomeryPairCorrelationConjecture.guePairKernel u) -
        (∫ u in b..1, MontgomeryPairCorrelationConjecture.guePairKernel u) ∧
    (∫ u in a..b, MontgomeryPairCorrelationConjecture.guePairKernel u) ≤ b - a)

/-- One-parameter right-anchored sub-unit regime (`[q, 1]`, `0 < q < 1`, `q : ℚ`) of Montgomery's
Pair Correlation Conjecture under `RiemannHypothesis`. -/
def H2 : Prop :=
  RiemannHypothesis →
    ∀ q : ℚ, 0 < q → q < 1 →
      Filter.Tendsto
        (fun T : ℝ ↦
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q : ℝ) 1 : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T))
        Filter.atTop
        (nhds (∫ u in (q : ℝ)..(1 : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u))

theorem main :
    H1 → H2 →
      OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H1 := by
  intro h1 h2 hRH q₁ q₂ hq₁_pos hq₁₂ hq₂_le1
  obtain ⟨hdom, hker⟩ := h1
  rcases eq_or_lt_of_le hq₂_le1 with rfl | hq₂_lt1
  · simpa only [Rat.cast_one] using h2 hRH q₁ hq₁_pos hq₁₂
  · have hq₁_posR : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    have hq₁₂_R : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₁₂
    have hq₂_posR : (0 : ℝ) < (q₂ : ℝ) := lt_trans hq₁_posR hq₁₂_R
    have hq₂_lt1R : (q₂ : ℝ) < 1 := by exact_mod_cast hq₂_lt1
    have hpt :
        Filter.Tendsto
          (fun T : ℝ ↦
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) (q₂ : ℝ) : ℝ) /
              ((T / (2 * Real.pi)) * Real.log T))
          Filter.atTop
          (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlo_lt : max ((q₂ : ℝ) / 2) ((q₂ : ℝ) - ε / 4) < (q₂ : ℝ) :=
        max_lt (by linarith) (by linarith)
      have hhi_gt : (q₂ : ℝ) < min (((q₂ : ℝ) + 1) / 2) ((q₂ : ℝ) + ε / 4) :=
        lt_min (by linarith) (by linarith)
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hlo_lt
      obtain ⟨s, hs_gt, hs_lt⟩ := exists_rat_btwn hhi_gt
      have hr_posR : (0 : ℝ) < (r : ℝ) :=
        lt_trans (by linarith : (0 : ℝ) < (q₂ : ℝ) / 2) (lt_of_le_of_lt (le_max_left _ _) hr_gt)
      have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr_posR
      have hr_lt1 : r < 1 := by exact_mod_cast lt_trans hr_lt hq₂_lt1R
      have hs_pos : (0 : ℚ) < s := by exact_mod_cast lt_trans hq₂_posR hs_gt
      have hs_lt1R : (s : ℝ) < 1 :=
        lt_trans (lt_of_lt_of_le hs_lt (min_le_left _ _)) (by linarith)
      have hs_lt1 : s < 1 := by exact_mod_cast hs_lt1R
      have hr_close : (q₂ : ℝ) - ε / 4 < (r : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hr_gt
      have hs_close : (s : ℝ) < (q₂ : ℝ) + ε / 4 :=
        lt_of_lt_of_le hs_lt (min_le_right _ _)
      have hdiff := (h2 hRH r hr_pos hr_lt1).sub (h2 hRH s hs_pos hs_lt1)
      rw [Metric.tendsto_nhds] at hdiff
      have hev_diff := hdiff (ε / 2) (by positivity)
      have hev_T : ∀ᶠ T : ℝ in Filter.atTop, (2 : ℝ) ≤ T := Filter.Ici_mem_atTop 2
      refine (hev_diff.and hev_T).mono (fun T ⟨hdist, hT2⟩ ↦ ?_)
      have hT1 : 1 < T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos hT1
      have hden_pos : 0 < (T / (2 * Real.pi)) * Real.log T := by
        have hpi : 0 < 2 * Real.pi := by positivity
        positivity
      have hle_nat := hdom T (r : ℝ) (q₂ : ℝ) (s : ℝ) hT1 hr_lt hs_gt hs_lt1R.le
      have hle_real :
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) (q₂ : ℝ) : ℝ) +
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (s : ℝ) 1 : ℝ) ≤
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (r : ℝ) 1 : ℝ) := by
        exact_mod_cast hle_nat
      have hrat_nonneg :
          0 ≤ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) (q₂ : ℝ) : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T) :=
        div_nonneg (Nat.cast_nonneg _) hden_pos.le
      have hrat_le :
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) (q₂ : ℝ) : ℝ) /
              ((T / (2 * Real.pi)) * Real.log T) ≤
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (r : ℝ) 1 : ℝ) /
                ((T / (2 * Real.pi)) * Real.log T) -
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (s : ℝ) 1 : ℝ) /
                ((T / (2 * Real.pi)) * Real.log T) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      obtain ⟨hker_eq, hker_le⟩ :=
        hker (r : ℝ) (s : ℝ) hr_posR (le_of_lt (lt_trans hr_lt hs_gt)) hs_lt1R.le
      rw [Real.dist_eq] at hdist ⊢
      have hub := (abs_lt.mp hdist).2
      rw [sub_zero, abs_of_nonneg hrat_nonneg]
      linarith
    have ht1 := h2 hRH q₁ hq₁_pos (lt_trans hq₁₂ hq₂_lt1)
    have ht2 := h2 hRH q₂ (lt_trans hq₁_pos hq₁₂) hq₂_lt1
    have ht_comb := (ht1.sub ht2).add hpt
    have hlim_eq :
        (∫ u in (q₁ : ℝ)..(1 : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) -
            (∫ u in (q₂ : ℝ)..(1 : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) + 0 =
          ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
      rw [add_zero, (hker (q₁ : ℝ) (q₂ : ℝ) hq₁_posR hq₁₂_R.le hq₂_lt1R.le).1]
    rw [hlim_eq] at ht_comb
    refine ht_comb.congr' ?_
    refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop (2 : ℝ)) (fun T hT2 ↦ ?_)
    have hT1 : 1 < T := lt_of_lt_of_le one_lt_two (Set.mem_Ici.mp hT2)
    have hie :=
      OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.zetaPairCorrelationCount_inclusion_exclusion
        hT1 hq₁₂_R.le hq₂_lt1R.le
    have hie_real :
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) 1 : ℝ) +
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) (q₂ : ℝ) : ℝ) =
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) +
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) 1 : ℝ) := by
      exact_mod_cast hie
    have hnum :
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) =
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) 1 : ℝ) -
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) 1 : ℝ) +
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₂ : ℝ) (q₂ : ℝ) : ℝ) := by
      linarith
    rw [hnum]
    ring

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1
