import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1
import Mathlib

/-!
# Erdos367.erdos_367.parts.i.R1.H2.R1.H1

With `P n = ∏ m ∈ Ico n (n + k), B 2 m` take `e n = max 0 (log P / log n - 2)`. Then
`P ≤ n ^ (2 + e n)` for `n ≥ 2`, and `P ^ r ≤ n ^ (2 r + 1)` gives `0 ≤ e n ≤ 1 / r` eventually,
so `e → 0`.
-/

open Asymptotics Filter Topology

namespace OMAe367H1

def P (k n : ℕ) : ℕ := ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m

end OMAe367H1

open OMAe367H1 in
theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  refine ⟨fun n => max 0 (Real.log (P k n : ℝ) / Real.log n - 2), ?_, ?_⟩
  · show (fun n => max 0 (Real.log (P k n : ℝ) / Real.log n - 2)) =o[atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / δ)
    have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
    have hr1 : 1 ≤ r := by
      have : 0 < r := by exact_mod_cast hr0
      omega
    obtain ⟨N, hN⟩ := h k hk r hr1
    refine ⟨max N 2, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hNn : N ≤ n := le_of_max_le_left hn
    have hpow : P k n ^ r ≤ n ^ (2 * r + 1) := hN n hNn
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have key : (r : ℝ) * Real.log (P k n) ≤ (2 * r + 1) * Real.log n := by
      rcases Nat.eq_zero_or_pos (P k n) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
      · have hc : ((P k n : ℝ)) ^ r ≤ (n : ℝ) ^ (2 * r + 1) := by exact_mod_cast hpow
        have hpos : (0 : ℝ) < (P k n : ℝ) ^ r := by
          have : (0 : ℝ) < P k n := by exact_mod_cast h0
          positivity
        have := Real.log_le_log hpos hc
        rw [Real.log_pow, Real.log_pow] at this
        push_cast at this
        linarith
    have hdiv : Real.log (P k n) / Real.log n ≤ 2 + 1 / r := by
      rw [div_le_iff₀ hlogn]
      have e1 : (2 + 1 / (r : ℝ)) * Real.log n = ((2 * r + 1) * Real.log n) / r := by
        field_simp
      rw [e1, le_div_iff₀ hr0]
      linarith
    have h1r : 1 / (r : ℝ) < δ := by
      rw [div_lt_iff₀ hr0]
      rw [div_lt_iff₀ hδ] at hr
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_lt hδ (by linarith)
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    show ((P k n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + max 0 (Real.log (P k n : ℝ) / Real.log n - 2))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rcases Nat.eq_zero_or_pos (P k n) with h0 | h0
    · rw [h0, Nat.cast_zero]
      exact Real.rpow_nonneg hn0.le _
    · have hPpos : (0 : ℝ) < P k n := by exact_mod_cast h0
      rw [Real.rpow_def_of_pos hn0]
      have hm : Real.log (P k n : ℝ) / Real.log n - 2
          ≤ max 0 (Real.log (P k n : ℝ) / Real.log n - 2) := le_max_right _ _
      have hle : Real.log (P k n : ℝ)
          ≤ (2 + max 0 (Real.log (P k n : ℝ) / Real.log n - 2)) * Real.log n := by
        rw [← div_le_iff₀ hlogn]
        linarith
      calc (P k n : ℝ) = Real.exp (Real.log (P k n)) := (Real.exp_log hPpos).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by rw [mul_comm]; exact hle)
