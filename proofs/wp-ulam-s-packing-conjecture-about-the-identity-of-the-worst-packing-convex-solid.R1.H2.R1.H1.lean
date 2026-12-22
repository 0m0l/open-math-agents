import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1

-- Step wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid.R1.H2.R1.H1: hypothesis H1 of reduction wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid.R1.H2.R1
-- Credit: @ordinarybob

open MeasureTheory
open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

private lemma upperDensity_le_one (A : Set E) : upperDensity A ≤ 1 := by
  unfold upperDensity
  apply Filter.limsup_le_of_le
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun R =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · exact Filter.Eventually.of_forall fun R =>
      div_le_one_of_le₀
        (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right))
        ENNReal.toReal_nonneg

private lemma upperDensity_univ : upperDensity (Set.univ : Set E) = 1 := by
  unfold upperDensity
  have hev : (fun R : ℝ => (volume ((Set.univ : Set E) ∩ Metric.ball 0 R)).toReal /
      (volume (Metric.ball (0 : E) R)).toReal) =ᶠ[Filter.atTop] fun _ => (1 : ℝ) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    have hpos : 0 < (volume (Metric.ball (0 : E) R)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) hR0).ne' measure_ball_lt_top.ne
    rw [Set.univ_inter, div_self hpos.ne']
  rw [Filter.limsup_congr hev, Filter.limsup_const]

theorem OMA.solution :
    OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1.H1 := by
  intro K _ _ _ _ ⟨φ, hpack, huniv⟩
  have hball : packingDensity (Metric.closedBall (0 : E) 1) ≤ 1 := by
    unfold packingDensity
    apply Real.sSup_le _ zero_le_one
    rintro d ⟨ψ, _, rfl⟩
    exact upperDensity_le_one _
  have hK : 1 ≤ packingDensity K := by
    unfold packingDensity
    have hbdd : BddAbove {d | ∃ ψ : ℕ → E ≃ᵢ E, IsPacking K ψ ∧ d = upperDensity (⋃ i, ψ i '' K)} := by
      refine ⟨1, ?_⟩
      rintro d ⟨ψ, _, rfl⟩
      exact upperDensity_le_one _
    refine le_csSup hbdd ⟨φ, hpack, ?_⟩
    rw [huniv, upperDensity_univ]
  exact hball.trans hK
