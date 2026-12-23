import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- KNOWN elementary estimates. Allocate a quarter of T/L to each loss.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1.H3 := by
  intro k L hL
  let B := 4 * (k + 1) * L
  have hb : 2 * k + 2 ≤ B :=
    le_trans (by omega : 2 * k + 2 ≤ 4 * (k + 1)) (Nat.le_mul_of_pos_right _ hL)
  refine ⟨B, hb, fun M => ?_⟩
  have hpos : (0 : ℚ) < 48 * (k + 1 : ℚ) * L := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos)
    (by norm_num : (2 / 3 : ℚ) < 1)
  refine ⟨n + 1, by omega, M * B ^ 2 + B, fun T hT => ?_⟩
  have hs : Nat.sqrt (M * T) * B ≤ T := by
    apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
    rw [mul_pow]
    calc
      _ ≤ M * T * B ^ 2 := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ = M * B ^ 2 * T := by ring
      _ ≤ T ^ 2 := by rw [sq T]; exact Nat.mul_le_mul_right T (by omega)
  have hd : T / B * B ≤ T := Nat.div_mul_le_self _ _
  have hsum : (T / B + Nat.sqrt (M * T) + 1) * B ≤ 3 * T := by
    rw [add_mul, add_mul, one_mul]
    omega
  have hcast : ((T / B + Nat.sqrt (M * T) + 1 : ℕ) : ℚ) *
      (4 * (k + 1 : ℚ) * L) ≤ 3 * T := by exact_mod_cast hsum
  have hp : (2 / 3 : ℚ) ^ (n + 1) < 1 / (48 * (k + 1 : ℚ) * L) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
  have hg := mul_lt_mul_of_pos_right ((lt_div_iff₀ hpos).mp hp)
    (show (0 : ℚ) < T by exact_mod_cast (show 0 < T by omega))
  apply (lt_div_iff₀ (by positivity : (0 : ℚ) < L)).mpr
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast ⊢
  linarith only [hcast, hg]
