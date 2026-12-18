import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1

-- Reduction Erdos102.erdos_102.variants.five.R1.H1.R1.H1.R1
-- Credit: @EN1AK
-- The sharp pair-counting bound removes densities at least 1/12. Only the
-- genuinely difficult small-density incidence statement remains in H1.

open EuclideanGeometry Filter

namespace OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1

/-- The dense-core statement in the nonvacuous density range. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 12 → ∀ᶠ m : ℕ in atTop,
    ∀ Q : Finset ℝ², Q.card = m →
      c * (m : ℝ) ^ 2 ≤ Erdos102.richLineCount Q →
      (∀ q ∈ Q, c * (m : ℝ) ≤
        ({L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧
          3 < Erdos102.pointsOn Q L}.ncard : ℝ)) →
      ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ 5 ≤ Erdos102.pointsOn Q L

/-- Sharp pair counting when every line contains at most four points. Each rich
line consumes six pairs, and distinct lines cannot consume the same pair. -/
def H2 : Prop :=
  ∀ P : Finset ℝ²,
    (∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn P L < 5) →
    0 < P.card → 12 * Erdos102.richLineCount P < P.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.H1 := by
  intro h1 h2 c hc
  by_cases hc12 : c < 1 / 12
  · exact h1 c hc hc12
  filter_upwards [eventually_ge_atTop 1] with m hm Q hcard hrich _hdeg
  by_contra! h
  subst m
  have hb := h2 Q h hm
  have hbR : (12 : ℝ) * (Erdos102.richLineCount Q : ℝ) < (Q.card : ℝ) ^ 2 := by
    exact_mod_cast hb
  have hc' : (1 / 12 : ℝ) ≤ c := le_of_not_gt hc12
  have hmul := mul_le_mul_of_nonneg_right hc' (sq_nonneg (Q.card : ℝ))
  nlinarith

end OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1
