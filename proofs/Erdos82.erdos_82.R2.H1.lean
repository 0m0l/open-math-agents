import OMAReductions.R_Erdos82_erdos_82_R2
import Mathlib

/-!
# Proof of `Erdos82.erdos_82.R2.H1`

Bridge: `n < 2^(⌊log₂ n⌋ + 1)` gives `log n < (⌊log₂ n⌋ + 1) log 2 ≤ ⌊log₂ n⌋ + 1`, so
`M (⌊log₂ n⌋ + 1) ≤ F(n)` yields `F(n) / log n ≥ M` for `n ≥ 2`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2.H1 := fun h => tendsto_atTop.2 fun b => by
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have h0 : 0 < Real.log n := Real.log_pos (by norm_cast; omega)
  have h1 : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by norm_cast; omega) (mod_cast Nat.lt_pow_succ_log_self one_lt_two n)
  have h2 : (⌈b⌉₊ : ℝ) * (Nat.log 2 n + 1 : ℕ) ≤ Erdos82.F n := mod_cast hN n (by omega)
  have h3 : Real.log n ≤ (Nat.log 2 n + 1 : ℕ) := by
    nlinarith [Real.log_two_lt_d9, (Nat.log 2 n + 1).cast_nonneg (α := ℝ)]
  rw [le_div_iff₀ h0]
  nlinarith [Nat.le_ceil b, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) ⌈b⌉₊)]
