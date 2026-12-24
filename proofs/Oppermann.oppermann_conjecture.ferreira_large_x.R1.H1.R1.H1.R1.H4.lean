import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction
-- Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H1.R1.
-- For 2^r <= x < 2^(r+1): y = x + sqrt x <= 2x < 2^(r+2), so Nat.log 2 y <= r + 1 and
-- log y < (r + 2) log 2. Hence the product is < (r + 1)(r + 2) log 2 <= (r + 5) r log 2 since r >= 1.

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1.H4 := by
  intro r x hr hx1 hx2
  have hs : x.sqrt ≤ x := Nat.sqrt_le_self x
  have h2r : 0 < 2 ^ r := by positivity
  have hpow : (2 : ℕ) ^ (r + 2) = 2 ^ (r + 1) * 2 := by ring
  have hlt : x + x.sqrt < 2 ^ (r + 2) := by omega
  have hpos : 1 ≤ x + x.sqrt := by omega
  have hlog : Nat.log 2 (x + x.sqrt) ≤ r + 1 := by
    by_contra h
    have h' : r + 2 ≤ Nat.log 2 (x + x.sqrt) := by omega
    have h1 : 2 ^ (r + 2) ≤ 2 ^ Nat.log 2 (x + x.sqrt) := Nat.pow_le_pow_right (by norm_num) h'
    have h2 : 2 ^ Nat.log 2 (x + x.sqrt) ≤ x + x.sqrt := Nat.pow_log_le_self 2 (by omega)
    omega
  have hyr : (((x + x.sqrt : ℕ) : ℝ)) < (2 : ℝ) ^ (r + 2) := by exact_mod_cast hlt
  have hy0 : (0 : ℝ) < ((x + x.sqrt : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((x + x.sqrt : ℕ) : ℝ) := by exact_mod_cast hpos
    linarith
  have hy1 : (1 : ℝ) ≤ ((x + x.sqrt : ℕ) : ℝ) := by exact_mod_cast hpos
  have hB : Real.log ((x + x.sqrt : ℕ) : ℝ) < ((r : ℝ) + 2) * Real.log 2 := by
    calc Real.log ((x + x.sqrt : ℕ) : ℝ) < Real.log ((2 : ℝ) ^ (r + 2)) :=
          Real.log_lt_log hy0 hyr
      _ = ((r : ℝ) + 2) * Real.log 2 := by
          rw [Real.log_pow]
          first
            | (push_cast; ring)
            | push_cast
            | norm_num
  have hB0 : 0 ≤ Real.log ((x + x.sqrt : ℕ) : ℝ) := Real.log_nonneg hy1
  have hA : (Nat.log 2 (x + x.sqrt) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hcast : ((r + 5 : ℕ) : ℝ) = (r : ℝ) + 5 := by
    first
      | (push_cast; ring)
      | push_cast
      | norm_num
  rw [hcast]
  have hkey : 0 ≤ ((r : ℝ) - 1) * Real.log 2 := mul_nonneg (by linarith) hl2.le
  calc (Nat.log 2 (x + x.sqrt) : ℝ) * Real.log ((x + x.sqrt : ℕ) : ℝ)
      ≤ ((r : ℝ) + 1) * Real.log ((x + x.sqrt : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hA hB0
    _ < ((r : ℝ) + 1) * (((r : ℝ) + 2) * Real.log 2) := mul_lt_mul_of_pos_left hB (by linarith)
    _ ≤ ((r : ℝ) + 5) * (r : ℝ) * Real.log 2 := by nlinarith
