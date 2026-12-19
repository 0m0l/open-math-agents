import OMAReductions.R_Erdos236_erdos_236_R1

open Classical in
theorem OMA.solution : OMA.R_Erdos236_erdos_236_R1.H1 := fun hK => Asymptotics.isLittleO_iff.2 fun c hc => by
  have l2 := Real.log_pos one_lt_two
  obtain ⟨K, hK1⟩ := exists_nat_gt (1 / (c * Real.log 2))
  obtain ⟨N, hN⟩ := hK (K + 1) (by omega)
  refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  have e : Erdos236.f n ≤ ((Finset.range (Nat.log 2 n + 1)).filter fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n).card := by
    unfold Erdos236.f
    rw [Nat.log2_eq_log_two]
    refine le_of_eq_of_le ?_ (Finset.card_le_card (s := (Finset.range (Nat.log 2 n + 1)).filter fun k => (n - 2 ^ k).Prime) fun k hk => ?_)
    · simp [Finset.card_def, Multiset.range]
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1, _, hk.2, Nat.sub_add_cancel ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 (by omega)))⟩
  have L := Real.natLog_le_logb n 2
  rw [Real.logb, Nat.cast_ofNat, le_div_iff₀ l2] at L
  rw [div_lt_iff₀ (by positivity)] at hK1
  have : ((K + 1 : ℕ) : ℝ) * Erdos236.f n ≤ Nat.log 2 n := by exact_mod_cast (Nat.mul_le_mul_left _ e).trans (hN n (by omega))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ c * Real.log 2), mul_le_mul_of_nonneg_left L hc.le, mul_nonneg (mul_nonneg hc.le l2.le) (by positivity : (0 : ℝ) ≤ Erdos236.f n), mul_le_mul_of_nonneg_right hK1.le (by positivity : (0 : ℝ) ≤ Erdos236.f n)]
