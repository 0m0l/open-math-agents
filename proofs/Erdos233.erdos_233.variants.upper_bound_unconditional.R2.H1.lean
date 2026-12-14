import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2
import Mathlib

/-!
# Bridge from `⌊log₂ N⌋⁴` to `log⁴ N`

Since `2^{⌊log₂ N⌋} ≤ N` and `log 2 > 1/2`, we get `⌊log₂ N⌋ ≤ 2 log N`, so the bound
holds with constant `16 C`.
-/

open Filter Real in
theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  intro ⟨C, N₀, h⟩
  apply Asymptotics.IsBigO.of_bound (16 * (C : ℝ))
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1 := h N hN0
  have hR : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) * N * (Nat.log 2 N : ℝ) ^ 4 := by
    exact_mod_cast h1
  push_cast at hR
  have hpow : (2:ℝ) ^ (Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hl : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have hk0 : (0:ℝ) ≤ (Nat.log 2 N : ℝ) := by positivity
  have hk : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by nlinarith
  have hk4 : (Nat.log 2 N : ℝ) ^ 4 ≤ (2 * Real.log N) ^ 4 := pow_le_pow_left₀ hk0 hk 4
  have hC : (0:ℝ) ≤ C := by positivity
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (C : ℝ) * N * (2 * Real.log N) ^ 4 := by
        refine le_trans hR ?_
        gcongr
    _ = _ := by ring
