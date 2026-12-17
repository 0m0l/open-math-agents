import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2
import Mathlib

namespace Erdos626OddR2H1

open Filter
open scoped Topology

private theorem solve_H1 : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H1 := by
  intro hcore m hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : 0 < k := by
    have h1 : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hinv_lt : (1 : ℝ) / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_real]
    have h1 := (div_lt_iff₀ hε).mp hk
    linarith
  obtain ⟨N, hN⟩ := hcore m hm k hk_pos
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hlo, hhi⟩ := hN n hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hh_pos_nat : 0 < Erdos626.h m n := by
    by_contra h0
    have heq : Erdos626.h m n = 0 := by omega
    rw [heq, zero_pow (by positivity : k * (m + 1) ≠ 0), zero_mul] at hlo
    have : 0 < n ^ (2 * k) := pow_pos (by omega) _
    omega
  have hh_pos : (0 : ℝ) < (Erdos626.h m n : ℝ) := Nat.cast_pos.mpr hh_pos_nat
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) * ((m : ℝ) + 1) := mul_pos hk_real hm1_pos
  have hloR : (n : ℝ) ^ (2 * k) ≤ (Erdos626.h m n : ℝ) ^ (k * (m + 1)) * (n : ℝ) ^ (m + 1) := by
    exact_mod_cast hlo
  have hhiR : (Erdos626.h m n : ℝ) ^ (k * (m + 1)) ≤ (n : ℝ) ^ (2 * k + (m + 1)) := by
    exact_mod_cast hhi
  have hlog_lo := Real.log_le_log (pow_pos hn_pos _) hloR
  rw [Real.log_mul (pow_pos hh_pos _).ne' (pow_pos hn_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lo
  have hlog_hi := Real.log_le_log (pow_pos hh_pos _) hhiR
  rw [Real.log_pow, Real.log_pow] at hlog_hi
  push_cast at hlog_lo hlog_hi
  have hden_pos : 0 < (k : ℝ) * ((m : ℝ) + 1) * Real.log (n : ℝ) := mul_pos hkm1_pos hlogn_pos
  have hlower : 2 / ((m : ℝ) + 1) - 1 / (k : ℝ) ≤ Real.log (Erdos626.h m n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have h1 : (2 / ((m : ℝ) + 1) - 1 / (k : ℝ)) * Real.log (n : ℝ) * ((k : ℝ) * ((m : ℝ) + 1)) ≤
        Real.log (Erdos626.h m n : ℝ) * ((k : ℝ) * ((m : ℝ) + 1)) := by
      have hid : (2 / ((m : ℝ) + 1) - 1 / (k : ℝ)) * Real.log (n : ℝ) * ((k : ℝ) * ((m : ℝ) + 1)) =
          2 * (k : ℝ) * Real.log (n : ℝ) - ((m : ℝ) + 1) * Real.log (n : ℝ) := by
        field_simp [hm1_pos.ne', hk_real.ne']
      rw [hid]; linarith
    exact le_of_mul_le_mul_right h1 hkm1_pos
  have hupper : Real.log (Erdos626.h m n : ℝ) / Real.log (n : ℝ) ≤ 2 / ((m : ℝ) + 1) + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hlogn_pos]
    have h1 : Real.log (Erdos626.h m n : ℝ) * ((k : ℝ) * ((m : ℝ) + 1)) ≤
        (2 / ((m : ℝ) + 1) + 1 / (k : ℝ)) * Real.log (n : ℝ) * ((k : ℝ) * ((m : ℝ) + 1)) := by
      have hid : (2 / ((m : ℝ) + 1) + 1 / (k : ℝ)) * Real.log (n : ℝ) * ((k : ℝ) * ((m : ℝ) + 1)) =
          (2 * (k : ℝ) + ((m : ℝ) + 1)) * Real.log (n : ℝ) := by
        field_simp [hm1_pos.ne', hk_real.ne']
      rw [hid]; linarith
    exact le_of_mul_le_mul_right h1 hkm1_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Erdos626OddR2H1

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H1 :=
  Erdos626OddR2H1.solve_H1
