import OMAStatements.S_mo_362866
import Mathlib

open OMA.S_mo_362866 Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq1 hq0
  have hp : 0 < q + 1 := by linarith
  let m := Nat.ceil (3 / (-q))
  have hm3 : (3 : ℝ) ≤ m * (-q) := (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
  let B : ℝ := (3 ^ m + m.factorial) / (q + 1) ^ m
  refine ⟨max 2 (Nat.ceil B + 1), lt_of_lt_of_le (by norm_num) (le_max_left 2 _), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 _) hn
  have hnR : (0 : ℝ) < n := by positivity
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hmul : 3 ^ m + (m.factorial : ℝ) < (q + 1) ^ m * n := by
    have h1 : (Nat.ceil B : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right 2 _) hn
    have hB : B < n := by linarith [Nat.le_ceil B]
    rwa [div_lt_iff₀ (pow_pos hp m), mul_comm] at hB
  set t : ℝ := (q + 1) * (n : ℝ) ^ (-q); set X : ℝ := (n : ℝ) / lehmer q n
  have ht : 0 < t := mul_pos hp (rpow_pos_of_pos hnR _)
  have htX : t ≤ X := by
    have hm1 : 0 < moment q n := sum_pos (fun j _ => rpow_pos_of_pos (by positivity) q)
      ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hm2 : 1 ≤ moment (q - 1) n := by
      unfold moment
      have h0 : (0 : ℕ) ∈ Ico 0 n := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using single_le_sum (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (q - 1))
        (fun j _ => rpow_nonneg (Nat.cast_nonneg _) _) h0
    have hml : moment q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) := by
      rw [le_div_iff₀ hp, mul_comm]; unfold moment; rw [Nat.Ico_zero_eq_range, mul_sum]
      calc ∑ k ∈ range n, (q + 1) * ((k + 1 : ℕ) : ℝ) ^ q
          ≤ ∑ k ∈ range n, (((k + 1 : ℕ) : ℝ) ^ (q + 1) - (k : ℝ) ^ (q + 1)) :=
            sum_le_sum fun k _ => by
              cases k with
              | zero => simp [zero_rpow hp.ne']; linarith
              | succ j =>
                set a : ℝ := ((j + 1 : ℕ) : ℝ)
                obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (q + 1))
                  (fun x => (q + 1) * x ^ q) (by linarith : a < a + 1)
                  (fun x hx => (continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1, show 0 < a by positivity]))).continuousWithinAt)
                  (fun x hx => by simpa [add_sub_cancel_right] using
                    hasDerivAt_rpow_const (p := q + 1) (x := x) (Or.inl (by linarith [hx.1, show 0 < a by positivity])))
                rw [show (((j + 1 + 1 : ℕ) : ℝ)) = a + 1 by simp [a],
                  show (a + 1) ^ (q + 1) - a ^ (q + 1) = (q + 1) * c ^ q by rw [show a + 1 - a = 1 by ring, div_one] at hs; exact hs.symm]
                exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith [hc.1, show 0 < a by positivity]) hc.2.le hq0.le) hp.le
        _ = (n : ℝ) ^ (q + 1) := by simpa [zero_rpow hp.ne'] using sum_range_sub (fun j : ℕ => (j : ℝ) ^ (q + 1)) n
    have hleh : lehmer q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) :=
      (div_le_div_of_nonneg_left hm1.le zero_lt_one hm2).trans (by simpa using hml)
    calc t = (n : ℝ) / ((n : ℝ) ^ (q + 1) / (q + 1)) := by
          dsimp only [t]; rw [div_div_eq_mul_div, mul_comm (n : ℝ), mul_div_assoc]; congr 1
          rw [eq_div_iff (rpow_pos_of_pos hnR _).ne', ← rpow_add hnR]; simp
      _ ≤ X := div_le_div_of_nonneg_left hnR.le (div_pos hm1 (by linarith)) hleh
  have htm : (q + 1) ^ m * (n : ℝ) ^ 3 ≤ t ^ m := by
    have hpow : t ^ m = (q + 1) ^ m * (n : ℝ) ^ ((m : ℝ) * (-q)) := by
      dsimp only [t]; rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ (-q)), ← rpow_mul hnR.le, mul_comm (-q)]
    rw [hpow, ← rpow_natCast (n : ℝ) 3]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1n hm3) (pow_nonneg hp.le m)
  have hfp : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hlog : 1 ≤ log X := by
    have h3m : (3 : ℝ) ^ m < t ^ m := by
      have hnn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
      nlinarith [mul_le_mul_of_nonneg_left hnn (pow_nonneg hp.le m)]
    have h3t : (3 : ℝ) < t := by by_contra h; push Not at h; linarith [pow_le_pow_left₀ ht.le h m]
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hsig : (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have hc : (n.divisors.card : ℝ) ≤ n := by
      exact_mod_cast (card_le_card fun d hd => mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega),
         Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩).trans (by simp)
    calc ∑ d ∈ n.divisors, (d : ℝ) ≤ ∑ _d ∈ n.divisors, (n : ℝ) := sum_le_sum fun d hd => by
          exact_mod_cast Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
      _ = (n.divisors.card : ℝ) * n := by simp
      _ ≤ (n : ℝ) ^ 2 := by nlinarith
  have hexp : (n : ℝ) ^ 2 < exp X := by
    have h1 : (n : ℝ) ^ 2 < (q + 1) ^ m * (n : ℝ) ^ 3 / m.factorial := by
      rw [lt_div_iff₀ hfp]; nlinarith [show (0 : ℝ) < (n : ℝ) ^ 2 by positivity, show (0 : ℝ) < 3 ^ m by positivity]
    exact h1.trans_le ((div_le_div_of_nonneg_right htm hfp.le).trans
      ((pow_div_factorial_le_exp t ht.le m).trans (exp_le_exp.mpr htX)))
  calc ∑ d ∈ n.divisors, (d : ℝ) ≤ (n : ℝ) ^ 2 := hsig
    _ < exp X := hexp
    _ ≤ exp X * log X := by nlinarith [exp_pos X]
