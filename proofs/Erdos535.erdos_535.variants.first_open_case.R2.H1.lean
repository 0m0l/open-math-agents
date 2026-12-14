import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R2
import Mathlib

open Filter Real

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_first_open_case_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨2 * (C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 16] with N hN h16
  have hK2 : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hL1 : 1 ≤ Nat.log 2 (Nat.log 2 N) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hNK : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hKL : Nat.log 2 N < 2 ^ (Nat.log 2 (Nat.log 2 N) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  generalize Nat.log 2 (Nat.log 2 N) = L at hL1 hKL hN ⊢
  generalize Nat.log 2 N = K at hK2 hNK hKL
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hlpos : 0 < Real.log (Real.log N) := Real.log_pos hlogN
  have hl2 := Real.log_two_lt_d9
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log (Real.log N) ≤ 2 * L := by
    have h1 : Real.log N ≤ (K + 1) * Real.log 2 := by
      have h0 : (N : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast hNK.le
      have := Real.log_le_log (by positivity) h0
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have h2 : Real.log (Real.log N) ≤ Real.log (K + 1) := by
      calc Real.log (Real.log N) ≤ Real.log ((K + 1) * Real.log 2) :=
            Real.log_le_log (by linarith) h1
        _ = Real.log (K + 1) + Real.log (Real.log 2) := Real.log_mul (by positivity) hl2p.ne'
        _ ≤ Real.log (K + 1) := by
            have : Real.log (Real.log 2) < 0 := Real.log_neg hl2p (by linarith)
            linarith
    have h3 : Real.log ((K : ℝ) + 1) ≤ (L + 1) * Real.log 2 := by
      have h0 : ((K : ℝ) + 1) ≤ 2 ^ (L + 1) := by exact_mod_cast Nat.succ_le_of_lt hKL
      have := Real.log_le_log (by positivity) h0
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    nlinarith
  have hf : (Erdos535.f 3 N : ℝ) ≤ (N : ℝ) ^ ((C : ℝ) / L) := by
    have h1 : ((Erdos535.f 3 N : ℝ)) ^ L ≤ (N : ℝ) ^ C := by exact_mod_cast hN
    have hLne : L ≠ 0 := by omega
    calc (Erdos535.f 3 N : ℝ) = (((Erdos535.f 3 N : ℝ)) ^ L) ^ ((L : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hLne).symm
      _ ≤ ((N : ℝ) ^ C) ^ ((L : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (N : ℝ) ^ ((C : ℝ) / L) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  refine hf.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [div_le_div_iff₀ hL0 hlpos]
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith
