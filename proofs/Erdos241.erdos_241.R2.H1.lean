import OMAReductions.R_Erdos241_erdos_241_R2
import Mathlib

namespace Erdos241R2H1

open Filter Asymptotics

private theorem solve_H1 : OMA.R_Erdos241_erdos_241_R2.H1 := by
  intro hcore
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun N => if N = 0 then 1 else (Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := hcore k
    refine ⟨max M 1, fun N hN => ?_⟩
    have hNM : M ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_ne : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNr_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hcube : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
      norm_num
    obtain ⟨hlo, hhi⟩ := hM N hNM
    have hloR : ((k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤
        (((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ)) ^ 3 := by
      rw [mul_pow, mul_pow, hcube]
      have h1 : ((k ^ 3 * N : ℕ) : ℝ) ≤ (((k + 1) ^ 3 * Erdos241.f N 3 ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hlo
      push_cast at h1
      exact h1
    have hhiR : (((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ)) ^ 3 ≤
        (((k : ℝ) + 2) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, mul_pow, hcube]
      have h1 : (((k + 1) ^ 3 * Erdos241.f N 3 ^ 3 : ℕ) : ℝ) ≤ (((k + 2) ^ 3 * N : ℕ) : ℝ) := by
        exact_mod_cast hhi
      push_cast at h1
      exact h1
    have hlo1 : (k : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ ((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hloR
    have hhi1 : ((k : ℝ) + 1) * (Erdos241.f N 3 : ℝ) ≤ ((k : ℝ) + 2) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
      le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hhiR
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [if_neg hN_ne, Real.dist_eq, abs_lt]
    have hdiv_lo : (k : ℝ) / ((k : ℝ) + 1) ≤ (Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [div_le_div_iff₀ hk1_pos hNr_pos]
      linarith
    have hdiv_hi : (Erdos241.f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hNr_pos hk1_pos]
      linarith
    have hsub1 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      field_simp [hk1_pos.ne']
      ring
    have hsub2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']
      ring
    constructor <;> linarith
  · rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hN_ne : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNr_ne : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    simp only [Pi.mul_apply, if_neg hN_ne, div_mul_cancel₀ _ hNr_ne]

end Erdos241R2H1

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2.H1 :=
  Erdos241R2H1.solve_H1
