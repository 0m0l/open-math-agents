import OMAReductions.R_Green9_green_9_ii_R1
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter Asymptotics
open scoped Topology

private theorem bridge (f : ℕ → ℕ) :
    (∃ k C N₀ : ℕ, 0 < k ∧ ∀ N : ℕ, N₀ ≤ N →
      f N ^ k * Nat.log 2 N ≤ C ^ k * N ^ k) →
    ∃ c > (0 : ℝ), (fun N : ℕ => (f N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * (Real.log N) ^ (-c)) := by
  rintro ⟨k, C, N₀, hk, h⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹, inv_pos.mpr hk', ?_⟩
  apply isBigO_iff.mpr
  refine ⟨2 * (C : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2 : 0 < Nat.log 2 N := Nat.log_pos (by decide) hN2
  have hlogle : Real.log (N : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) := by
    have hlt : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hlt
      _ = (Nat.log 2 N + 1 : ℕ) * Real.log 2 := Real.log_pow _ _
      _ ≤ 2 * (Nat.log 2 N : ℝ) := by
        have h2 : Real.log (2 : ℝ) ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hl : (1 : ℝ) ≤ Nat.log 2 N := by exact_mod_cast hlog2
        push_cast
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith
  have hp : (f N : ℝ) ^ k * (Nat.log 2 N : ℝ) ≤ (C : ℝ) ^ k * (N : ℝ) ^ k := by
    exact_mod_cast h N hN₀
  have hp' : (f N : ℝ) ^ k * Real.log (N : ℝ) ≤ (2 * (C : ℝ) * N) ^ k := by
    calc
      _ ≤ (f N : ℝ) ^ k * (2 * (Nat.log 2 N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogle (by positivity)
      _ ≤ 2 * ((C : ℝ) ^ k * (N : ℝ) ^ k) := by nlinarith [hp]
      _ ≤ (2 * (C : ℝ) * N) ^ k := by
        rw [mul_pow, mul_pow]
        have htwo : (2 : ℝ) ≤ 2 ^ k := by
          exact_mod_cast (Nat.le_pow (by omega : 0 < k) : 2 ≤ 2 ^ k)
        have hh := mul_le_mul_of_nonneg_right htwo
          (mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ C by positivity) k)
            (pow_nonneg (show (0 : ℝ) ≤ N by positivity) k))
        nlinarith only [hh]
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (f N : ℝ) ^ k * Real.log N)
    hp' (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) hlog.le,
      Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ f N) (by omega : k ≠ 0),
      Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 2 * C * N) (by omega : k ≠ 0)] at hr
  have hd : 0 < Real.log (N : ℝ) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hlog _
  rw [Real.rpow_neg hlog.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ f N),
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * ((Real.log N) ^ (k : ℝ)⁻¹)⁻¹)]
  calc
    (f N : ℝ) ≤ (2 * (C : ℝ) * N) / (Real.log N) ^ (k : ℝ)⁻¹ := (le_div_iff₀ hd).2 hr
    _ = 2 * (C : ℝ) * ((N : ℝ) * ((Real.log N) ^ (k : ℝ)⁻¹)⁻¹) := by ring


theorem OMA.solution : OMA.R_Green9_green_9_ii_R1.H1 := by
  exact bridge (Green9.r 5)
