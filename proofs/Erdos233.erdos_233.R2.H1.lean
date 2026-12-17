import OMAReductions.R_Erdos233_erdos_233_R2
import Mathlib

namespace Erdos233R2H1

open Filter Real

private theorem solve_H1 : OMA.R_Erdos233_erdos_233_R2.H1 := by
  rintro ⟨C, N₀, hC⟩
  apply Asymptotics.IsBigO.of_bound (4 * (C : ℝ))
  rw [eventually_atTop]
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hsq : ((Nat.log 2 N : ℝ)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hbound : ∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2 ≤
      (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℝ)) ^ 2 := by
    have h1 : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        ((C * N * (Nat.log 2 N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hC N hN0
    push_cast at h1
    exact h1
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg hN_pos.le (sq_nonneg _))]
  have hCN : 0 ≤ (C : ℝ) * (N : ℝ) := by positivity
  calc ∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2
      ≤ (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℝ)) ^ 2 := hbound
    _ ≤ (C : ℝ) * (N : ℝ) * (4 * (Real.log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hsq hCN
    _ = 4 * (C : ℝ) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring

end Erdos233R2H1

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R2.H1 :=
  Erdos233R2H1.solve_H1
