import OMAReductions.R_Erdos18_erdos_18b_R1
import Mathlib
theorem OMA.solution : OMA.R_Erdos18_erdos_18b_R1.H1 := by
  intro hyp ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hyp (j + 1) (by omega)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hpk : Erdos18.practicalH n.factorial ^ (j + 1) < n := by
    rw [Erdos18.practicalH, Finset.apply_sup_eq_sup_comp_of_linearOrder (· ^ (j + 1)) (fun a b h => Nat.pow_le_pow_left h _) (by simp)]
    refine (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun m hm => ?_
    obtain ⟨B, hB, hs, hc⟩ := hN n (by omega) m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sInf_le ?_) _) hc
    exact ⟨B, fun d hd => Nat.mem_divisors.2 ⟨hB d hd, n.factorial_ne_zero⟩, rfl, B, subset_rfl, hs.symm⟩
  have c := Nat.cast_nonneg (α := ℝ) (Erdos18.practicalH n.factorial)
  calc (Erdos18.practicalH n.factorial : ℝ) = ((Erdos18.practicalH n.factorial : ℝ) ^ (j + 1)) ^ (1 / ((j : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul c, show ((j + 1 : ℕ) : ℝ) * (1 / ((j : ℝ) + 1)) = 1 by push_cast; field_simp, Real.rpow_one]
    _ < (n : ℝ) ^ (1 / ((j : ℝ) + 1)) := Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hpk) (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hj.le
