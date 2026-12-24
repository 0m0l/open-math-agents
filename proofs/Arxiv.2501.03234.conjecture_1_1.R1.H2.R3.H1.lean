import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The harmonic gap for the cut ⌊√n⌋/2 + 1

Write A(m) for the sum of 1/(2k+1) over k < m. From 1 - 1/y ≤ log y ≤ y - 1,

    (log(2k+3) - log(2k+1))/2  ≤  1/(2k+1)  ≤  (log(2k+1) - log(2k-1))/2,

so, telescoping from the eighth term on, with A(8) = 91072/45045,

    A(8) + (log(2L+1) - log 17)/2 ≤ A(L)   and   A(n) ≤ A(8) + (log(2n-1) - log 15)/2.

For L = ⌊√n⌋/2 + 1 one has 2n - 1 ≤ 2(2L+1)², hence
2A(L) - A(n) ≥ A(8) - (log 17 + (log 2)/2 - (log 15)/2) > 0.186, the logarithms being bounded
through 289/240 = 17²/(2⁴·15) and log 2 < 0.6931471808. Finally L(L+1) ≤ 0.186 (2n+1)
for n ≥ 50000.
-/
open Finset

namespace OddHarmonicGap

lemma step_upper (k : ℕ) (hk : 1 ≤ k) :
    (1:ℝ)/(2*k+1) ≤ (Real.log (2*k+1) - Real.log (2*k-1)) / 2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0:ℝ) < 2*k-1 := by linarith
  have h2 : (0:ℝ) < 2*k+1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne', inv_div] at h
  have e : 1 - (2*(k:ℝ)-1)/(2*k+1) = 2 * (1/(2*k+1)) := by
    field_simp
    ring
  rw [e] at h
  linarith

lemma step_lower (k : ℕ) :
    (Real.log (2*k+3) - Real.log (2*k+1)) / 2 ≤ (1:ℝ)/(2*k+1) := by
  have h1 : (0:ℝ) < 2*k+1 := by positivity
  have h2 : (0:ℝ) < 2*k+3 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h
  have e : (2*(k:ℝ)+3)/(2*k+1) - 1 = 2 * (1/(2*k+1)) := by
    field_simp
    ring
  rw [e] at h
  linarith

lemma upper (n : ℕ) (hn : 8 ≤ n) :
    ∑ k ∈ range n, (1:ℝ)/(2*k+1) ≤ 91072/45045 + (Real.log (2*n-1) - Real.log 15)/2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have h := step_upper n (by omega)
    have e : 2*((n+1 : ℕ):ℝ) - 1 = 2*(n:ℝ)+1 := by push_cast; ring
    rw [e]
    linarith

lemma lower (L : ℕ) (hL : 8 ≤ L) :
    91072/45045 + (Real.log (2*L+1) - Real.log 17)/2 ≤ ∑ k ∈ range L, (1:ℝ)/(2*k+1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ L hL ih =>
    rw [Finset.sum_range_succ]
    have h := step_lower L
    have e : 2*((L+1 : ℕ):ℝ) + 1 = 2*(L:ℝ)+3 := by push_cast; ring
    rw [e]
    linarith

lemma num_bound : Real.log 17 + Real.log 2 / 2 - Real.log 15 / 2 ≤ 1.835 := by
  have h289 : Real.log 289 = 2 * Real.log 17 := by
    rw [show (289:ℝ) = 17^2 by norm_num, Real.log_pow]
    norm_num
  have h240 : Real.log 240 = 4 * Real.log 2 + Real.log 15 := by
    rw [show (240:ℝ) = 2^4 * 15 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hd : Real.log (289/240) = Real.log 289 - Real.log 240 :=
    Real.log_div (by norm_num) (by norm_num)
  have hs := Real.log_le_sub_one_of_pos (show (0:ℝ) < 289/240 by norm_num)
  have h2 := Real.log_two_lt_d9
  linarith

end OddHarmonicGap

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3.H1 := by
  intro n hn
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.sqrt n / 2 + 1 := ⟨_, rfl⟩
  have e1 : Nat.sqrt n / 2 + 2 = L + 1 := by omega
  rw [e1, ← hL]
  have hs1 : s * s ≤ n := by rw [hs]; exact Nat.sqrt_le n
  have hs2 : n < (s+1) * (s+1) := by rw [hs]; exact Nat.lt_succ_sqrt n
  have hs223 : 223 ≤ s := by
    by_contra h
    have h' : s + 1 ≤ 223 := by omega
    have h'' : (s+1)*(s+1) ≤ 223*223 := Nat.mul_le_mul h' h'
    omega
  have hL2 : s + 1 ≤ 2 * L := by omega
  have hL3 : 2 * L ≤ s + 2 := by omega
  have hup := OddHarmonicGap.upper n (by omega)
  have hlo := OddHarmonicGap.lower L (by omega)
  have hLr : (s:ℝ) + 1 ≤ 2 * (L:ℝ) := by exact_mod_cast hL2
  have hLr' : 2 * (L:ℝ) ≤ (s:ℝ) + 2 := by exact_mod_cast hL3
  have hsr : (s:ℝ) * s ≤ n := by exact_mod_cast hs1
  have hsr2 : (n:ℝ) < ((s:ℝ)+1) * ((s:ℝ)+1) := by exact_mod_cast hs2
  have hs223r : (223:ℝ) ≤ s := by exact_mod_cast hs223
  have hnr : (50000:ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hpos : (0:ℝ) < 2 * n - 1 := by linarith
  have hsq : ((s:ℝ)+2) * ((s:ℝ)+2) ≤ (2 * (L:ℝ) + 1) * (2 * (L:ℝ) + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hle : (2:ℝ) * n - 1 ≤ 2 * (2 * (L:ℝ) + 1)^2 := by nlinarith
  have hK : Real.log (2 * n - 1) ≤ Real.log 2 + 2 * Real.log (2 * L + 1) := by
    have h := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    norm_num at h
    linarith
  have hN := OddHarmonicGap.num_bound
  have hgap : (0.186:ℝ) ≤ 2 * ∑ k ∈ range L, (1:ℝ)/(2*k+1) - ∑ k ∈ range n, (1:ℝ)/(2*k+1) := by
    linarith
  have hsq2 : (2 * (L:ℝ)) * (2 * (L:ℝ)) ≤ ((s:ℝ)+2) * ((s:ℝ)+2) :=
    mul_le_mul hLr' hLr' (by linarith) (by linarith)
  have hss : (223:ℝ) * s ≤ (s:ℝ) * s := mul_le_mul_of_nonneg_right hs223r hs0
  have h1 : (L:ℝ) * ((L:ℝ)+1) ≤ 0.186 * (2 * (n:ℝ) + 1) := by nlinarith
  have hreal : (L:ℝ) * ((L:ℝ) + 1) ≤ (2 * (n:ℝ) + 1) *
      (2 * ∑ k ∈ range L, (1:ℝ)/(2*k+1) - ∑ k ∈ range n, (1:ℝ)/(2*k+1)) := by
    have h2 : (0.186:ℝ) * (2 * (n:ℝ) + 1) ≤ (2 * (n:ℝ) + 1) *
        (2 * ∑ k ∈ range L, (1:ℝ)/(2*k+1) - ∑ k ∈ range n, (1:ℝ)/(2*k+1)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hgap (by positivity)
    linarith
  refine (Rat.cast_le (K := ℝ)).mp ?_
  push_cast
  exact hreal
