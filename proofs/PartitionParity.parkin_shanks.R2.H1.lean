import OMAReductions.R_PartitionParity_parkin_shanks_R2
import Mathlib

namespace PartitionParityR2H1

open Filter

private lemma hasDensity_half_of_int_core (S : Set ℕ)
    (hcore : ∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * (((S ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)) :
    S.HasDensity (1 / 2) := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hcore k
  refine ⟨max N 1, fun b hb => ?_⟩
  have hbN : N ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
    have hset : (Set.univ : Set ℕ) ∩ Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext n; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  unfold Set.partialDensity
  rw [Set.inter_univ, hden]
  set c : ℕ := (S ∩ Set.Iio b).ncard
  have hint := hN b hbN
  have hreal : ((k : ℝ) + 1) * |2 * (c : ℝ) - (b : ℝ)| < 2 * (b : ℝ) := by
    have h1 : ((((k : ℤ) + 1) * |2 * (c : ℤ) - 1 * (b : ℤ)| : ℤ) : ℝ) < ((2 * (b : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hint
    push_cast at h1
    simpa [one_mul] using h1
  rw [Real.dist_eq]
  have heq : (c : ℝ) / (b : ℝ) - 1 / 2 = (2 * (c : ℝ) - (b : ℝ)) / (2 * (b : ℝ)) := by
    field_simp [hb_pos.ne']
  rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (b : ℝ))]
  have hdiv_lt : |2 * (c : ℝ) - (b : ℝ)| / (2 * (b : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (b : ℝ)) hk1_pos]
    linarith
  linarith

private theorem solve_H1 : OMA.R_PartitionParity_parkin_shanks_R2.H1 := by
  rintro ⟨heven, hodd⟩
  exact ⟨hasDensity_half_of_int_core _ heven, hasDensity_half_of_int_core _ hodd⟩

end PartitionParityR2H1

theorem OMA.solution : OMA.R_PartitionParity_parkin_shanks_R2.H1 :=
  PartitionParityR2H1.solve_H1
