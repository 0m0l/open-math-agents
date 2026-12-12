import OMAReductions.R_Erdos247_erdos_247_R1_H3_R1

open Finset

theorem OMA.solution : OMA.R_Erdos247_erdos_247_R1_H3_R1.H2 := by
  intro n K N
  have single (m : ℕ) :
      ∑ j ∈ range N, Int.fract ((2 : ℝ) ^ j * (1 / 2 ^ m)) ≤ 1 := by
    calc
      _ = ∑ j ∈ range (min N m), Int.fract ((2 : ℝ) ^ j * (1 / 2 ^ m)) := by
        symm
        apply sum_subset (range_mono (min_le_left N m))
        intro j hj h
        simp only [mem_range] at hj h
        have hm : m ≤ j := by omega
        rw [one_div, ← pow_sub₀ (2 : ℝ) (by norm_num) hm]
        simpa using (Int.fract_natCast (R := ℝ) (2 ^ (j - m)))
      _ ≤ ∑ j ∈ range (min N m), (2 : ℝ) ^ j * (1 / 2 ^ m) := by
        apply sum_le_sum
        intro j _
        exact sub_le_self _ (Int.cast_nonneg (Int.floor_nonneg.mpr (by positivity)))
      _ ≤ 1 := by
        rw [← sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1),
          ← mul_div_assoc, div_le_iff₀ (by positivity)]
        norm_num
        apply le_add_of_le_of_nonneg _ zero_le_one
        exact
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (min_le_right N m))
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [sum_range_succ (n := K), mul_add]
    refine (sum_le_sum (fun j _ => Int.fract_add_le _ _)).trans ?_
    rw [sum_add_distrib, Nat.cast_succ]
    exact add_le_add ih (single (n K))
