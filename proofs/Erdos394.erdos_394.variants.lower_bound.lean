import FormalConjectures.ErdosProblems.«394»
import Mathlib.NumberTheory.Chebyshev

open Finset Filter Asymptotics Nat Chebyshev

theorem OMA.solution : type_of% @Erdos394.erdos_394.variants.lower_bound := by
  have ht2 {p : ℕ} (hp : p.Prime) : Erdos394.t 2 p = p - 1 := by
    have := hp.one_lt
    refine Erdos394.t_eq_of (by omega) ?_ fun m hm hm0 => ?_ <;>
      simp only [prod_range_succ, prod_range_zero, one_mul, add_zero]
    · rw [Nat.sub_add_cancel this.le]; exact dvd_mul_left _ _
    · have := mem_range.mp hm
      exact hp.not_dvd_mul (not_dvd_of_pos_of_lt hm0 (by omega)) (not_dvd_of_pos_of_lt (by omega) (by omega))
  refine IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop (2 ^ 20)] with n hn
  let x : ℝ := (n : ℝ)
  have hx : (2 ^ 20 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  let L := Real.log x
  have hL : 0 < L := Real.log_pos (by linarith)
  set s := Real.sqrt (Real.sqrt x)
  have hss : s ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsn : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs32 : 32 ≤ s := by
    have : (32 : ℝ) ^ 2 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x, hsn]
    nlinarith [hss, Real.sqrt_nonneg (Real.sqrt x)]
  have hle : L ≤ 4 * s := by
    have : L = 4 * Real.log s := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)]; ring
    linarith [Real.log_le_sub_one_of_pos (show 0 < s by positivity)]
  have hln2 : Real.log (x + 2) ≤ 4 * s + 1 := by
    have := Real.log_le_log (by linarith) (show x + 2 ≤ 2 * x by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at this
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hgap : x / 4 ≤ theta x - theta (x / 16) := by
    have := theta_ge' (x := x) (by linarith)
    have := theta_le_log4_mul_x (x := x / 16) (by positivity)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    have := Real.log_two_gt_d9
    have : 2 * Real.sqrt x * L ≤ 8 * Real.sqrt x * s := by nlinarith [Real.sqrt_nonneg x]
    have : 8 * Real.sqrt x * s ≤ x / 4 := by nlinarith [hss, hsn, hs32]
    nlinarith [hss, hsn, hs32]
  set P := primesLE n \ primesLE (n / 16)
  have hsub : primesLE (n / 16) ⊆ primesLE n := fun p hp => by
    rw [mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
  have hlogeq : ∑ p ∈ P, Real.log (p : ℝ) = theta x - theta (x / 16) := by
    have hf : ⌊x / 16⌋₊ = n / 16 := Nat.floor_div_eq_div n 16
    have h1 : ∑ p ∈ primesLE (n / 16), Real.log (p : ℝ) = theta (x / 16) := by
      simpa [hf] using (theta_eq_sum_primesLE (x / 16)).symm
    have h2 : ∑ p ∈ P, Real.log (p : ℝ) + ∑ p ∈ primesLE (n / 16), Real.log (p : ℝ) =
        ∑ p ∈ primesLE n, Real.log (p : ℝ) := Finset.sum_sdiff hsub
    rw [h1, ← theta_eq_sum_primesLE_log n] at h2; linarith
  have hsum : x ^ 2 / (128 * L) ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := by
    calc x ^ 2 / (128 * L) = x / (32 * L) * (x / 4) := by ring
      _ ≤ x / (32 * L) * ∑ p ∈ P, Real.log (p : ℝ) := by
          rw [hlogeq]; exact mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = ∑ p ∈ P, x / (32 * L) * Real.log (p : ℝ) := mul_sum ..
      _ ≤ ∑ p ∈ P, (Erdos394.t 2 p : ℝ) := sum_le_sum fun p hp => by
          rw [Finset.mem_sdiff, mem_primesLE, mem_primesLE] at hp
          obtain ⟨⟨hpn, hpr⟩, hnot⟩ := hp
          have hgt : n < p * 16 := by
            by_contra h; exact hnot ⟨(Nat.le_div_iff_mul_le (by norm_num)).2 (by omega), hpr⟩
          rw [ht2 hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
          have : x ≤ p * 16 := by dsimp [x]; exact_mod_cast hgt.le
          have hlp : Real.log (p : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hpr.pos) (by dsimp [x]; exact_mod_cast hpn)
          have h1 := mul_le_mul_of_nonneg_left hlp (show 0 ≤ x / (32 * L) by positivity)
          have h2 : x / (32 * L) * L = x / 32 := by field_simp
          linarith
      _ ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := sum_le_sum_of_subset_of_nonneg
          (fun p hp => by rw [Finset.mem_sdiff, mem_primesLE] at hp; exact mem_Icc.2 ⟨hp.1.2.pos, hp.1.1⟩)
          fun _ _ _ => Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  have : x ^ 2 / L = 128 * (x ^ 2 / (128 * L)) := by field_simp
  change x ^ 2 / L ≤ 128 * ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ)
  linarith
