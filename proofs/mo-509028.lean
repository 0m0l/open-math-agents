import OMAStatements.S_mo_509028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509028.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Seesaw lemma for slope in short exact sequences
    intro dF dQ rF rQ hrF hrQ μF μE μQ
    have hF : (0 : ℚ) < (rF : ℚ) := by exact_mod_cast hrF
    have hQ : (0 : ℚ) < (rQ : ℚ) := by exact_mod_cast hrQ
    have hE : (0 : ℚ) < (rF : ℚ) + (rQ : ℚ) := by linarith
    dsimp only [μF, μE, μQ]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ hF hE, div_le_div_iff₀ hE hQ]
      constructor <;> intro h <;> nlinarith
    · rw [div_lt_div_iff₀ hF hE, div_lt_div_iff₀ hE hQ]
      constructor <;> intro h <;> nlinarith
    · rw [div_eq_div_iff (ne_of_gt hF) (ne_of_gt hE), div_eq_div_iff (ne_of_gt hE) (ne_of_gt hQ)]
      constructor <;> intro h <;> nlinarith
  · -- 2. Dual bundle negates slope
    intro d r _
    exact ⟨neg_div _ _, fun h0 ↦ by simp [h0]⟩
  · -- 3. Equal-slope direct sum has the same slope
    intro ι s deg rk μ₀ hne hrk hslope
    have hnum : ∑ i ∈ s, deg i = μ₀ * ∑ i ∈ s, (rk i : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ hslope i hi
    have hden_pos : 0 < ∑ i ∈ s, (rk i : ℚ) :=
      Finset.sum_pos (fun i hi ↦ by exact_mod_cast hrk i hi) hne
    rw [hnum, mul_div_cancel_right₀ _ (ne_of_gt hden_pos)]
  · -- 4. Destabilizing subsheaf of slope-0 bundle forces negative quotient slope
    intro dF dQ rF rQ hrF hrQ hsum hpos
    have hF : (0 : ℚ) < (rF : ℚ) := by exact_mod_cast hrF
    have hQ : (0 : ℚ) < (rQ : ℚ) := by exact_mod_cast hrQ
    have hdF : 0 < dF := (div_pos_iff_of_pos_right hF).mp hpos
    have hdQ : dQ < 0 := by linarith
    exact ⟨hdQ, div_neg_of_neg_of_pos hdQ hQ⟩
