import OMAReductions.R_Erdos1137_erdos_1137_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1.H1 := fun hK => Metric.tendsto_atTop.2 fun ε hε => by
  obtain ⟨K, hK1⟩ := exists_nat_gt (1 / ε)
  obtain ⟨X, hX⟩ := hK (K + 1) (by omega)
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨m, hm, hall⟩ := hX x hx
  have h3 : (range x).sup (fun n => primeGap n * primeGap (n - 1)) * (K + 1) ≤ (range x).sup primeGap ^ 2 := by
    rw [← Nat.le_div_iff_mul_le (by omega)]
    exact Finset.sup_le fun n hn => (Nat.le_div_iff_mul_le (by omega)).2 ((by linarith [hall n (mem_range.1 hn)] : _ ≤ primeGap m ^ 2).trans (Nat.pow_le_pow_left (le_sup (f := primeGap) (mem_range.2 hm)) 2))
  generalize (range x).sup (fun n => primeGap n * primeGap (n - 1)) = a at *
  generalize (range x).sup primeGap = b at *
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · simp [hb, hε]
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hK1
  have : a * ((K : ℝ) + 1) ≤ b ^ 2 := by exact_mod_cast h3
  nlinarith [mul_lt_mul_of_pos_right hK1 (by positivity : (0 : ℝ) < b ^ 2), (by positivity : (0 : ℝ) < K + 1)]
