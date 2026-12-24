import OMAReductions.R_arxiv_2110_10294_R1
import Mathlib

open Real Finset

private def cents : ℕ → ℕ
  | 0 => 0
  | n+1 => cents n + (1000000000 / (n+1) + 1)

private theorem roundUp (n : ℕ) :
    (harmonic n : ℝ) * 1000000000 ≤ cents n := by
  induction n with
  | zero => simp [cents]
  | succ n ih =>
    rw [cents,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,add_mul,Nat.cast_add (cents n)]
    refine add_le_add ih ?_
    have h := Nat.mod_add_div 1000000000 (n+1)
    have hn := Nat.mod_lt 1000000000 (Nat.succ_pos n)
    have hu : 1000000000 ≤ (n+1) * (1000000000/(n+1)+1) := by
      rw [mul_add,mul_one,add_comm]
      exact h.ge.trans (Nat.add_le_add_right hn.le _)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem roundTest : cents 628 = 7020552123 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem harmonicBound (n : ℕ) (hn : 628 ≤ n) :
    (harmonic n : ℝ) ≤ 7.020553 + log ((n:ℝ)/628) := by
  have hh := roundUp 628
  rw [roundTest] at hh
  have hz : n ≠ 0 := by omega
  have ht := Real.strictAnti_eulerMascheroniSeq'.antitone hn
  simp only [Real.eulerMascheroniSeq', if_neg hz, if_neg (by decide : (628:ℕ) ≠ 0)] at ht
  rw [log_div (by positivity) (by norm_num)]
  rw [show ((628:ℕ):ℝ) = 628 by norm_num] at ht
  rw [show ((7020552123:ℕ):ℝ) = 7020552123 by norm_num] at hh
  linarith

private theorem tangent (u t L : ℝ) (hu : 0 ≤ u) (ht : 0 < t) :
    u * (2*L-t) ≤ u / t * L^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  nlinarith only [mul_nonneg hu (sq_nonneg (L-t))]

private theorem weighted {x H A B L : ℝ} (hx : 628 ≤ x) (hL : 0 < L)
    (hp : 0 < A) (hq : 0 < B) (ha : A = H + (x+1)⁻¹) (hb : H = B + x⁻¹)
    (hh : H ≤ L - 0.000007) :
    2*x/L ≤ (x+1)/A + (x-1)/B := by
  have hx0 : 0 < x := by linarith
  have hi : x⁻¹ ≤ 0.000014*x := by
    rw [inv_le_iff_one_le_mul₀ hx0]
    nlinarith
  have e : (x+1)*A + (x-1)*B = 2*x*H + x⁻¹ := by
    rw [ha,hb, mul_add, mul_inv_cancel₀ (by positivity : x+1 ≠ 0)]
    linear_combination -1 * mul_inv_cancel₀ hx0.ne'
  have hw : (x+1)*A + (x-1)*B ≤ 2*x*L := by
    linarith only [e,hi,mul_le_mul_of_nonneg_left hh hx0.le]
  apply (div_le_iff₀ hL).mpr
  apply (mul_le_mul_iff_left₀ hL).mp
  linarith only [hw,tangent (x+1) A L (by linarith) hp, tangent (x-1) B L (by linarith) hq]

theorem OMA.solution : OMA.R_arxiv_2110_10294_R1.H2 := by
  intro n hn
  have hx : (628:ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.log_nonneg (show 1 ≤ (n:ℝ)/628 by linarith)
  apply weighted (H := (harmonic n:ℝ)) hx (by positivity)
  · exact_mod_cast harmonic_pos (show n+1 ≠ 0 by omega)
  · exact_mod_cast harmonic_pos (show n-1 ≠ 0 by omega)
  · rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
  · have eq := harmonic_succ (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at eq
    rw [eq,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
  · linarith [harmonicBound n hn]
