import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R2

/-
Odd harmonic sums at twice a square.
For @mattdax's reduction #317994 of @sebastianbachmaier's #5611.

Write H(m) for the sum of the first m odd reciprocals. As m increases
by one, the long sum H(2(m+1)²) gains at most 4m+6 copies of the first
new term. These cost less than the gain in 2H(m). Thus it suffices to
check the desired half-unit gap once, at m = 7.
-/

open Finset

namespace OddBlockBound

def H (m : ℕ) : ℚ := ∑ k ∈ range m, (1 : ℚ) / (2*k+1)

def endpoint (m : ℕ) : ℕ := 2*(m+1)^2

def total : ℕ → ℚ
  | 0 => 0
  | k+1 => total k + 1 / (2*(k : ℚ)+1)

lemma total_eq (m : ℕ) : H m = total m := by
  induction m with
  | zero => simp [H, total]
  | succ m ih => rw [H, sum_range_succ, ← H, ih, total]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma start : H (endpoint 7) + 1/2 ≤ 2 * H 7 := by
  rw [total_eq, total_eq]
  decide +kernel

lemma block (m d : ℕ) : H (m+d) ≤ H m + d * (1 / (2*(m : ℚ)+1)) := by
  unfold H
  rw [sum_range_add]
  apply add_le_add_right
  calc
    _ ≤ ∑ _k ∈ range d, (1 : ℚ) / (2*(m : ℚ)+1) := by
      apply sum_le_sum
      intro k _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma gap (m : ℕ) (hm : 7 ≤ m) : H (endpoint m) + 1/2 ≤ 2 * H m := by
  induction m, hm using Nat.le_induction with
  | base => exact start
  | succ m _ ih =>
    have growth : endpoint (m+1) = endpoint m + (4*m+6) := by
      unfold endpoint
      ring
    have cost : ((4*m+6 : ℕ) : ℚ) * (1 / (2*(endpoint m : ℚ)+1)) ≤
        2 * (1 / (2*(m : ℚ)+1)) := by
      unfold endpoint
      push_cast
      field_simp
      nlinarith
    have step : H (m+1) = H m + 1 / (2*(m : ℚ)+1) := by
      simp only [H, sum_range_succ]
    rw [growth, step]
    linarith only [ih, block (endpoint m) (4*m+6), cost]

end OddBlockBound

open OddBlockBound

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R2.H1 := by
  intro n hn
  let m := Nat.sqrt (n/2)
  have hm : 7 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hsmall : m^2 ≤ n/2 := Nat.sqrt_le' _
  have hlarge : n/2 < (m+1)^2 := Nat.lt_succ_sqrt' _
  have hnend : n ≤ endpoint m := by unfold endpoint; omega
  have hsum : H n ≤ H (endpoint m) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hnend)
    intros
    positivity
  have hgap : (1 : ℚ)/4 ≤ H m - (1/2) * H n := by
    linarith only [gap m hm, hsum]
  have hsq : 4 * (m : ℚ)^2 ≤ ((2*n+1 : ℕ) : ℚ) := by
    exact_mod_cast (show 4 * m^2 ≤ 2*n+1 by omega)
  change (m : ℚ)^2 ≤ ((2*n+1 : ℕ) : ℚ) * (H m - (1/2) * H n)
  apply le_trans _ (mul_le_mul_of_nonneg_left hgap (by positivity))
  linarith only [hsq]
