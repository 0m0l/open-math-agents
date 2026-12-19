import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1

open Filter

-- A bound with multiplier m + 1 gives relative excess at most 1/(m + 1).
theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1.H1 := by
  intro bound a ha
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [] with k
    exact hb.trans_le (div_nonneg (Nat.cast_nonneg _) (by positivity))
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := bound a ha (m+1) (by omega)
    filter_upwards [eventually_ge_atTop K] with k hk
    have h := hK k hk
    have step : (m+1+1) * 2^k = (m+1) * 2^k + 2^k := Nat.succ_mul _ _
    rw [step] at h
    have excess : (m+1) * (a (2^k) - 2^k) ≤ 2^k := by
      rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
      exact h.trans_eq (Nat.add_comm _ _)
    have scaled : ((m : ℝ)+1) * ((a (2^k) - 2^k : ℕ) : ℝ) ≤ (2:ℝ)^k := by
      exact_mod_cast excess
    apply lt_of_le_of_lt ?_ hm
    apply (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^k) (by positivity : 0 < (m:ℝ)+1)).mpr
    simpa only [one_mul, mul_comm ((m:ℝ)+1)] using scaled
