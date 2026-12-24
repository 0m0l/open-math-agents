import OMAReductions.R_oeis_a377027_R1_H1_R1
import Mathlib

-- Step oeis-a377027.R1.H1.R1.H1: Chebyshev bounds theta_ge and theta_le_log4_mul_x from Mathlib.

open Finset Real

namespace OMA.S101A377027

theorem theta_diff (K M : ℕ) (hKM : K ≤ M) :
    Chebyshev.theta (M : ℝ) - Chebyshev.theta (K : ℝ) ≤
      (#{p ∈ Ioc K M | Nat.Prime p} : ℝ) * Real.log M := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hKM, add_sub_cancel_left,
    ← Finset.sum_filter]
  have : ∀ p ∈ {p ∈ Ioc K M | Nat.Prime p}, Real.log p ≤ Real.log M := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
  calc _ ≤ ∑ _p ∈ {p ∈ Ioc K M | Nat.Prime p}, Real.log M := Finset.sum_le_sum this
    _ = _ := by simp

theorem log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ √x / 50 + 10 := by
  have h1 : Real.log (√x / 100) ≤ √x / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h1
  have : Real.log 100 < 5 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 / 64 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    have h4 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem main : ∃ n₀ : ℕ, ∀ N ≥ n₀,
    N ≤ 16 * (Nat.log 2 N + 1) * #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p} := by
  refine ⟨10 ^ 6, fun N hN => ?_⟩
  set c := #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p}
  set L := Nat.log 2 N
  have hNr : (10:ℝ) ^ 6 ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  -- log N ≤ (L+1) log 2
  have hlogN : Real.log N ≤ (L + 1) * Real.log 2 := by
    have : (N:ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
    have := Real.log_lt_log hN0 this
    rw [Real.log_pow] at this; push_cast at this; linarith
  set M := N / 2
  set K := N / 9
  have hKM : K ≤ M := Nat.div_le_div_left (by norm_num) (by norm_num)
  have hdiff : Chebyshev.theta (M:ℝ) - Chebyshev.theta (K:ℝ) ≤ (c:ℝ) * Real.log M :=
    theta_diff K M hKM
  have hM1 : (N:ℝ) / 2 - 1 ≤ M := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2)
    have h2 : N < 2 * (N / 2) + 2 := by omega
    have : (N:ℝ) < 2 * (M:ℝ) + 2 := by exact_mod_cast h2
    linarith
  have hM2 : (M:ℝ) ≤ N / 2 := Nat.cast_div_le
  have hK2 : (K:ℝ) ≤ N / 9 := Nat.cast_div_le
  have hMpos : (0:ℝ) < M := by linarith
  have hlow := Chebyshev.theta_ge M
  have hup := Chebyshev.theta_le_log4_mul_x (x := (K:ℝ)) (Nat.cast_nonneg K)
  have hlogM : Real.log M ≤ Real.log N := Real.log_le_log hMpos (by linarith)
  have hlogM1 : Real.log ((M:ℝ) + 1) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  have hsM : √(M:ℝ) ≤ √(N:ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hlN := log_le_sqrt N hN0
  have hsN : √(N:ℝ) * √(N:ℝ) = N := Real.mul_self_sqrt hN0.le
  have hsN1 : 1000 ≤ √(N:ℝ) := by
    rw [show (1000:ℝ) = √(10^6) by rw [show (10:ℝ)^6 = 1000^2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt hNr
  have hlog2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogMnn : 0 ≤ Real.log M := Real.log_nonneg (by
    have : (1:ℝ) ≤ M := by linarith
    exact this)
  -- E := 2 √M log M ≤ 2 √N log N ≤ 2 √N (√N/50 + 10)
  have hE : 2 * √(M:ℝ) * Real.log M ≤ 2 * √(N:ℝ) * (√(N:ℝ) / 50 + 10) := by
    have := mul_le_mul hsM (hlogM.trans hlN) hlogMnn (Real.sqrt_nonneg _)
    nlinarith
  have hc : (c:ℝ) * Real.log N ≥ (5/18) * N * Real.log 2 - 3 * √(N:ℝ) * (√(N:ℝ) / 50 + 10) := by
    have : (c:ℝ) * Real.log M ≤ c * Real.log N :=
      mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg _)
    have a1 : ((N:ℝ) / 2 - 1) * Real.log 2 ≤ M * Real.log 2 :=
      mul_le_mul_of_nonneg_right hM1 (by linarith)
    have a2 : (K:ℝ) * Real.log 2 ≤ N / 9 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hK2 (by linarith)
    have a3 : Real.log N ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) := by
      have : 1 * (√(N:ℝ) / 50 + 10) ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have a4 : Real.log 2 ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) - Real.log N := by
      have := Real.log_two_lt_d9
      have : 1000 * (√(N:ℝ) / 50 + 10) ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) :=
        mul_le_mul_of_nonneg_right hsN1 (by positivity)
      have : 0 ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) - Real.log N := by linarith
      nlinarith
    rw [hl4] at hup
    nlinarith
  have hcL : (c:ℝ) * ((L + 1) * Real.log 2) ≥ (5/18) * N * Real.log 2 - 3 * √(N:ℝ) * (√(N:ℝ) / 50 + 10) :=
    le_trans hc.le (mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _))
  have key : (N:ℝ) ≤ 16 * (L + 1) * c := by
    nlinarith
  exact_mod_cast key

end OMA.S101A377027

theorem OMA.solution : OMA.R_oeis_a377027_R1_H1_R1.H1 := OMA.S101A377027.main
