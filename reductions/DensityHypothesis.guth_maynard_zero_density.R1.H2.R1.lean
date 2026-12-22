import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1
import Mathlib

-- Reduction of DensityHypothesis.guth_maynard_zero_density.R1.H2
-- Credit: @vantawhiteout
-- Splits the band parameter sigma at 9/10.

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1

open DensityHypothesis

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ,
    4 / 5 ≤ σ → σ ≤ 9 / 10 → 2 ≤ T →
    (zetaZeroCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ,
    9 / 10 < σ → σ ≤ 1 → 2 ≤ T →
    (zetaZeroCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨C1, hC1pos, hC1⟩ := h1 ε hε
  obtain ⟨C2, hC2pos, hC2⟩ := h2 ε hε
  refine ⟨max C1 C2, lt_of_lt_of_le hC1pos (le_max_left C1 C2), ?_⟩
  intro σ T hσlo hσhi hT
  have hexp : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) + ε := by
    have hnum : 0 ≤ 3 * (1 - σ) := by nlinarith
    have hden : 0 < 3 * σ - 1 := by nlinarith
    exact add_nonneg (div_nonneg hnum (le_of_lt hden)) (le_of_lt hε)
  have hpow : 0 ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := Real.rpow_nonneg (by linarith) _
  by_cases h : σ ≤ 9 / 10
  · exact (hC1 σ T hσlo h hT).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hpow)
  · exact (hC2 σ T (by linarith) hσhi hT).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hpow)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1
