import FormalConjectures.ErdosProblems.«394»
import Mathlib.NumberTheory.Chebyshev

open Finset Filter Asymptotics Nat Chebyshev

theorem OMA.solution : type_of% @Erdos394.erdos_394.variants.lower_bound := by
  have T {p : ℕ} (hp : p.Prime) : Erdos394.t 2 p = p - 1 := by
    have := hp.one_lt
    refine Erdos394.t_eq_of (by omega) ?_ fun m hm hm0 => ?_ <;>
      simp only [prod_range_succ, prod_range_zero, one_mul, add_zero]
    · rw [Nat.sub_add_cancel this.le]; exact dvd_mul_left _ _
    · have := mem_range.1 hm
      exact hp.not_dvd_mul (not_dvd_of_pos_of_lt hm0 (by omega)) (not_dvd_of_pos_of_lt (by omega) (by omega))
  refine IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop (2 ^ 20)] with n hn
  rify at hn
  have L : 0 < Real.log n := Real.log_pos (by linarith)
  have a := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
  have b := Real.sq_sqrt (n.cast_nonneg : (0 : ℝ) ≤ n)
  have c := Real.sqrt_nonneg (n : ℝ)
  have d := Real.sqrt_nonneg √(n : ℝ)
  have : 32 ^ 2 ≤ √(n : ℝ) := by nlinarith
  have : 32 ≤ √√(n : ℝ) := by nlinarith
  have l : Real.log n ≤ 4 * √√(n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < √√(n : ℝ) by positivity)
    rw [Real.log_sqrt c, Real.log_sqrt n.cast_nonneg] at this
    linarith
  have G : n / 4 ≤ theta n - theta (n / 16) := by
    have := theta_ge' (x := n) (by linarith)
    have := theta_le_log4_mul_x (x := n / 16) (by positivity)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [← Real.log_rpow two_pos]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_two_lt_d9
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    have := Real.log_le_log (by linarith) (show (n : ℝ) + 2 ≤ 2 * n by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at this
    have : 2 * √n * Real.log n ≤ 8 * √n * √√(n : ℝ) := by nlinarith
    have : 8 * √n * √√(n : ℝ) ≤ n / 4 := by nlinarith
    nlinarith
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE, Nat.floor_div_ofNat, Nat.floor_natCast,
    ← sum_sdiff fun p hp => mem_primesLE.2 ⟨(mem_primesLE.1 hp).1.trans (n.div_le_self 16), (mem_primesLE.1 hp).2⟩,
    add_sub_cancel_right] at G
  replace G := mul_le_mul_of_nonneg_left G (show 0 ≤ n / (32 * Real.log n) by positivity)
  rw [mul_sum] at G
  replace G := G.trans <| (sum_le_sum (g := fun p => (Erdos394.t 2 p : ℝ)) fun p hp => ?_).trans <|
    sum_le_sum_of_subset_of_nonneg (t := Icc 1 n)
      (fun p hp => by rw [Finset.mem_sdiff, mem_primesLE] at hp; exact mem_Icc.2 ⟨hp.1.2.pos, hp.1.1⟩)
      fun _ _ _ => Nat.cast_nonneg _
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (n : ℝ) ^ 2 / Real.log n = 128 * (n / (32 * Real.log n) * (n / 4)) by ring]
    change _ ≤ 128 * ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ)
    linarith
  · rw [Finset.mem_sdiff, mem_primesLE, mem_primesLE] at hp
    obtain ⟨⟨h, q⟩, g⟩ := hp
    have : n ≤ p * 16 := by
      by_contra! h; exact g ⟨by omega, q⟩
    rw [T q, Nat.cast_pred q.pos]
    rify at this h
    have := q.one_lt
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) (show 0 ≤ n / (32 * Real.log n) by positivity)
    have : n / (32 * Real.log n) * Real.log n = n / 32 := by field_simp
    linarith
