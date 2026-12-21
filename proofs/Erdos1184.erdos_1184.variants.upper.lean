import FormalConjectures.ErdosProblems.«1184»

theorem OMA.solution : type_of% @Erdos1184.erdos_1184.variants.upper := by
  intro α k n hk hn
  set F := (Finset.Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac)
  have hp : ∀ i ∈ F, (n + i).maxPrimeFac.Prime := fun i hi =>
    Nat.prime_maxPrimeFac_of_one_lt _ (by
      rcases Finset.mem_filter.mp hi with ⟨h1, h2⟩
      rw [Finset.mem_Icc] at h1
      by_contra h
      rw [show n + i = 1 by omega, Nat.maxPrimeFac_one] at h2
      omega)
  have hasc : ∀ m, ∏ i ∈ Finset.Icc 1 m, (n + i) = (n + 1).ascFactorial m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]; ring
  have hnat : (k + 1) ^ F.card * k.factorial ≤ (n + k) ^ k := by
    have hp0 : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) :=
      Finset.prod_pos fun i hi => by simp at hi; omega
    refine le_trans (Nat.mul_le_mul_right _
      (Finset.pow_card_le_prod _ _ _ fun i hi => (Finset.mem_filter.mp hi).2)) ?_
    refine (Nat.le_of_dvd hp0
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ ?_)).trans ?_
    · exact Nat.Coprime.prod_left fun i hi => (hp i hi).coprime_iff_not_dvd.2
        fun d => absurd ((hp i hi).dvd_factorial.1 d) (not_le.2 (Finset.mem_filter.mp hi).2)
    · exact (Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.maxPrimeFac_dvd).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    · rw [hasc]; exact Nat.factorial_dvd_ascFactorial _ _
    · simpa using Finset.prod_le_pow_card (Finset.Icc 1 k) (fun i => n + i) (n + k)
        fun i hi => by simp at hi; omega
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hlog : 0 < Real.log k := Real.log_pos hk1
  have hf0 : (0 : ℝ) < k.factorial := by positivity
  have hR : ((k : ℝ) + 1) ^ F.card * k.factorial ≤ ((k : ℝ) ^ α) ^ k := by
    have h' : (((k + 1) ^ F.card * k.factorial : ℕ) : ℝ) ≤ (((n + k) ^ k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h'
    exact h'.trans (pow_le_pow_left₀ (by positivity) (by linarith) k)
  have L1 : F.card * Real.log (k + 1) + Real.log k.factorial ≤ k * (α * Real.log k) := by
    have := Real.log_le_log (by positivity) hR
    rwa [Real.log_mul (by positivity) hf0.ne', Real.log_pow, Real.log_pow, Real.log_rpow hk0] at this
  have L2 : k * Real.log k ≤ Real.log k.factorial + k := by
    have hf : (k : ℝ) ^ k ≤ k.factorial * Real.exp k := by
      have := (div_le_iff₀ hf0).1 (Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k)
      linarith
    have := Real.log_le_log (by positivity) hf
    rwa [Real.log_mul hf0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at this
  have L3 : (F.card : ℝ) * Real.log k < (α - 1) * k * Real.log k + k := by
    rcases Nat.eq_zero_or_pos F.card with h0 | h0
    · have hα : 1 ≤ α := by
        by_contra! h
        have := Real.rpow_lt_rpow_of_exponent_lt hk1 h
        rw [Real.rpow_one] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 0 ≤ (α - 1) * k * Real.log k := mul_nonneg (mul_nonneg (by linarith) hk0.le) hlog.le
      rw [h0]; simp only [Nat.cast_zero, zero_mul]; linarith
    · have hlt := Real.log_lt_log hk0 (by linarith : (k : ℝ) < k + 1)
      have := mul_lt_mul_of_pos_left hlt (by exact_mod_cast h0 : (0 : ℝ) < F.card)
      nlinarith
  change (F.card : ℝ) < k * (α - 1) + k / Real.log k
  rw [show (k : ℝ) * (α - 1) + k / Real.log k = ((α - 1) * k * Real.log k + k) / Real.log k by
    field_simp]
  exact (lt_div_iff₀ hlog).2 L3
