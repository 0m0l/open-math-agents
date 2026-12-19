import OMAStatements.S_mo_202003
import Mathlib
open Filter Topology OMA.S_mo_202003

theorem OMA.solution : type_of% @OMA.S_mo_202003.main := by
  intro R h
  have hn (n : ℕ) : 0 ≤ weight R n := by unfold weight; split <;> positivity
  have hs (n : ℕ) : total R (n+1) = total R n + weight R n := Finset.sum_range_succ _ _
  have hp (n : ℕ) : 0 ≤ total R n := Finset.sum_nonneg (fun i _ => hn i)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.eventually_lt_const (by norm_num : (1:ℝ)<2)).and (hl.eventually_ge_atTop 4))
  have hz (n : ℕ) (hh : N ≤ n) : weight R n = 0 := by
    obtain ⟨ha,hb⟩ := hN (n+1) (by omega)
    change 4 ≤ Real.log ((n+1:ℕ):ℝ) at hb
    have hc : 0 < ((n+1:ℕ):ℝ) / Real.log ((n+1:ℕ):ℝ) := div_pos (by positivity) (by linarith)
    have hd := (lt_div_iff₀ (by linarith : 0 < Real.log ((n+1:ℕ):ℝ))).mp (show total R (n+1) < (2 * ((n+1:ℕ):ℝ)) / Real.log ((n+1:ℕ):ℝ) by rw [mul_div_assoc]; exact (div_lt_iff₀ hc).mp ha)
    rw [hs] at hd
    unfold weight at hd ⊢
    split at hd <;> rename_i hx
    · push_cast at hd hb
      have hn2 : 2 < n := hx.2.1
      have hh2 : (2:ℝ) < n := by exact_mod_cast hn2
      nlinarith [mul_nonneg (hp n) (show 0 ≤ Real.log ((n:ℝ)+1) by linarith), mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hb)]
    · simp [hx]
  have he (k : ℕ) : total R (N+k) = total R N := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, hs, ih, hz _ (by omega), add_zero]
  have h0 : Tendsto (fun B : ℕ => Real.log B / (B:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : Tendsto (fun B : ℕ => total R B / ((B:ℝ) / Real.log B)) atTop (𝓝 0) := by
    apply (show Tendsto (fun B : ℕ => total R N * (Real.log B / B)) atTop (𝓝 0) by simpa using (tendsto_const_nhds (x := total R N)).mul h0).congr'
    filter_upwards [eventually_ge_atTop N] with b hb
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [he, div_div_eq_mul_div, mul_div_assoc]
  have := tendsto_nhds_unique h h1
  norm_num at this
